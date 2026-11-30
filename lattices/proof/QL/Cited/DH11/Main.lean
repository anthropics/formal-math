/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.DH11.Alg
import QL.Data.ZModule.Vectors
import QL.Run.Short.Tower
import QL.Poly.Given.Held
import QL.Cited.LM09.Main
import QL.Data.Sizes.Rules
import QL.Algo.Lattice.Data.Size
import QL.Poly.Tactic.Reuse.Keep
import QL.Algo.Lattice.Rat.Reduce
import QL.Lattice.Euclid.Sub.Primitive

/-! # [DH11, Theorem 2]: CVP within `γ² √n` in rank `n` reduces to `SVP_γ` in ranks at most `n + 1`

The lattices of the input lie in `ℚ^d`, those of the queries in `ℚ^(d+1)`. -/

public section

namespace QL.Common.DH11

open Matrix Alg Mic08 Submodule Euclid
open LM09 (primitive)

/-! ## [DH11, Section 5]: Algorithm 1 runs in polynomial time -/

section
variable {d n k g : ℕ} {γ : ℝ} {x : RatMatrix d n × RatVector d} {V : List (RatVector d)} {C : RatMatrix d k}
  {t z : RatVector d}

/-- The instances that the recursion meets. -/
private def Met (γ : ℝ) (x : RatMatrix d n × RatVector d) (p : Bases d × RatVector d) : Prop :=
  ∃ V, Level γ x V p.1.2 p.2

private theorem Met.next {q : RatMatrix d (k + 1) × RatVector d} {v} (h : Met γ x (⟨_, q.1⟩, q.2)) (hγ : 1 ≤ γ)
    (hx : HasIndependentColumns x.1) (chosen : Chosen γ q.1 v) : Met γ x (⟨_, (below v q).1⟩, (below v q).2) :=
  h.elim fun _ level => ⟨_, level.next (zero_le_one.trans hγ) hx chosen⟩

/-- The instances on which Algorithm 1 is called. -/
private structure Called (γ : ℝ) (x : RatMatrix d n × RatVector d) (q : RatMatrix d k × RatVector d) : Prop where
  pos : 1 ≤ k
  met : Met γ x (⟨k, q.1⟩, q.2)

private theorem Called.rank_le {q : RatMatrix d k × RatVector d} (h : Called γ x q) : k ≤ n :=
  h.met.elim fun _ level => level.rank ▸ Nat.le_add_right ..

private theorem Called.basis {q : RatMatrix d k × RatVector d} (h : Called γ x q) : HasIndependentColumns q.1 :=
  h.met.elim fun _ level => level.basis

/-- The lifts and the columns have norm at most `2^(bound g B)`. -/
private def bound (g : ℕ) (B : RatMatrix d n) : ℕ := n + g + 2 * leafCount B

/-- At most `n` lattice vectors of norm at most `2^e`. -/
private def Few (B : RatMatrix d n) (e : ℕ) (X : List (RatVector d)) : Prop :=
  X.length ≤ n ∧ ∀ y ∈ X, toSpace y ∈ latticeOf B ∧ ‖toSpace y‖ ≤ 2 ^ e

variable (h : Level γ x V C t)
include h

private theorem Level.exists_few (hγ : 1 ≤ γ) (hg : γ ≤ 2 ^ g) (hx : HasIndependentColumns x.1) :
    ∃ X, Few x.1 (bound g x.1) X ∧ Projects x X V C t := by
  obtain ⟨X, hX, norm_le, -⟩ := h.exists_lifts
  refine ⟨X, ⟨hX.lifts.length_eq.trans_le (h.rank ▸ Nat.le_add_left ..), fun y hy => ?_⟩, hX⟩
  refine ⟨mem_latP_iff_qlat.2 (hX.lifts.mem y hy), le_of_sq_le_sq ?_ (by positivity)⟩
  calc ‖toSpace y‖ ^ 2 ≤ n * (γ * successiveMinimum (latticeOf x.1) n) ^ 2 := norm_le y hy
    _ ≤ 4 ^ n * (2 ^ g * 2 ^ (2 * leafCount x.1)) ^ 2 := by
      gcongr
      exacts [mod_cast (Nat.lt_pow_self (by norm_num)).le, hx.lam_le_leafCount le_rfl]
    _ = (2 ^ bound g x.1) ^ 2 := by rw [Real.four_pow_eq, bound, pow_add, pow_add, mul_assoc, ← mul_pow]

private theorem Level.norm_col_le_bound (j) : ‖toSpace (C.col j)‖ ≤ 2 ^ bound g x.1 :=
  (h.norm_col_le j).trans (by rw [← pow_add, bound]; gcongr <;> num)

end

/-- A solution of `SVP` within the factor `2^g` is short. -/
private theorem norm_le_of_sol {d n g : ℕ} {γ : ℝ} {B : RatMatrix d (n + 1)} {u : RatVector d}
    (hB : HasIndependentColumns B) (le : γ ≤ 2 ^ g) (sol : (SVPIn _ γ d).IsSolution B u) :
    ‖toSpace u‖ ≤ 2 ^ (g + 2 * leafCount B) := by
  rw [pow_add]
  exact sol.2.2.trans (mul_le_mul le (hB.lam_le_leafCount n.succ_pos) (lam_nonneg ..) (by positivity))

section Time

/-! ### Sizes -/

variable {Γ : Ctx} {d n g : Γ.ι → ℕ} {γ : Γ.ι → ℝ} {ans : ∀ i, AllowedAnswers (BothSig (d i))}

/-- [DH11, Lemma 3]: Gram-Schmidt vectors are computed in polynomial time, so they have polynomial size. -/
theorem poly_gramSchmidt {X : ∀ i, List (RatVector (d i))} {y : ∀ i, RatVector (d i)} (hX : Poly Γ X) (hy : Poly Γ y) :
    Poly Γ fun i => projAlong (listSpan ℚ (X i)) *ᵥ y i := by poly

private theorem small_bases {P : Γ.ι → ℚ → Prop} (hd : PolyU Γ d) (hn : PolyU Γ n) (h : Small Γ (fun _ => ℚ) P) :
    Small Γ (fun i => Bases (d i)) fun i C => C.1 ≤ n i ∧ ∀ a b, P i (C.2 a b) := by size

section
variable {x : ∀ i, RatMatrix (d i) (n i) × RatVector (d i)} (hn : PolyU Γ n) (hg : PBd Γ g) (hx : Poly Γ x)
  (one : ∀ i, 1 ≤ γ i) (le : ∀ i, γ i ≤ 2 ^ g i) (basis : ∀ i, HasIndependentColumns (x i).1)
include hn hg hx

private theorem pbd_bound : PBd Γ fun i => bound (g i) (x i).1 :=
  (hn.bd.add hg).add ((PBd.const 2).mul hx.fst.leafCount)

private theorem small_lift :
    Small Γ (fun i => RatVector (d i)) fun i y => toSpace y ∈ latticeOf (x i).1 ∧
      ‖toSpace y‖ ≤ 2 ^ bound (g i) (x i).1 :=
  small_latP hx.fst.leafCount (pbd_bound hn hg hx)

private theorem small_few : Small Γ (fun i => List (RatVector (d i))) fun i => Few (x i).1 (bound (g i) (x i).1) :=
  (small_lift hn hg hx).list hn.bd

include one le basis

/-- [DH11, Lemma 4], the sizes of the vectors `v_i`. -/
theorem small_chosen : Small Γ (fun i => RatVector (d i)) fun i v =>
    ∃ (V : List (RatVector (d i))) (C : Bases (d i)) (t : RatVector (d i)), Level (γ i) (x i) (v :: V) C.2 t := by
  refine (((small_few hn hg hx).prod (small_lift hn hg hx)).image (f := fun _ p => projAlong (listSpan ℚ p.1) *ᵥ p.2)
    (by poly [poly_gramSchmidt])).mono fun i v ⟨V, C, t, h⟩ => ?_
  obtain ⟨X, ⟨length_le, short⟩, hX⟩ := h.exists_few (one i) (le i) (basis i)
  obtain _ | @⟨X, _, y, _, -, -, lift, -⟩ := hX.lifts
  have few : Few (x i).1 (bound (g i) (x i).1) X := ⟨Nat.le_of_succ_le length_le, fun y hy => short y (.tail _ hy)⟩
  exact ⟨(X, y), ⟨few, short y (.head _)⟩, lift.symm⟩

private theorem small_target : Small Γ (fun i => RatVector (d i)) fun i t => ∃ C, Met (γ i) (x i) (C, t) := by
  refine ((small_few hn hg hx).image (f := fun i X => projAlong (listSpan ℚ X) *ᵥ (x i).2)
    (poly_gramSchmidt .var hx.snd.weaken)).mono fun i t ⟨C, V, h⟩ => ?_
  obtain ⟨X, few, projects⟩ := h.exists_few (one i) (le i) (basis i)
  exact ⟨X, few, projects.target_eq⟩

/-- The bases `B_i` are LLL-reduced, so their columns are short vectors of projected lattices. -/
private theorem small_entry : Small Γ (fun _ => ℚ) fun i q => ∃ p, Met (γ i) (x i) p ∧ ∃ a b, q = p.1.2 a b := by
  have projected : Poly (Γ.ext _ fun i => Few (x i).1 (bound (g i) (x i).1)) fun p =>
      projAlong (listSpan ℚ p.2.1) * (x p.1).1 := by poly
  refine ((small_few hn hg hx).bind (β := fun i => RatVector (d i))
    (small_latP projected.leafCount (pbd_bound hn hg hx).weaken)).of_leafCount_le ?_
  rintro i _ ⟨p, ⟨V, h⟩, a, b, rfl⟩
  obtain ⟨X, few, projects⟩ := h.exists_few (one i) (le i) (basis i)
  exact ⟨p.1.2.col b, ⟨X, few, projects.lat_eq.le (col_mem_latP _ b), h.norm_col_le_bound b⟩,
    leafCount_apply_le (p.1.2.col b) a⟩

/-- [DH11, Lemma 5], the sizes of the bases `B_i` and of the targets. -/
private theorem small_met : Small Γ (fun i => Bases (d i) × RatVector (d i)) fun i => Met (γ i) (x i) := by
  refine ((small_bases hx.fst.enum_of_matrix.un hn (small_entry hn hg hx one le basis)).prod
    (small_target hn hg hx one le basis)).mono fun i p ⟨V, h⟩ => ?_
  exact ⟨⟨h.rank ▸ Nat.le_add_right .., fun a b => ⟨p, ⟨V, h⟩, a, b, rfl⟩⟩, p.1, V, h⟩

/-- The queries have the sizes of the instances that the recursion meets. -/
theorem small_query :
    Small Γ (fun i => Bases (d i) × Option (RatVector (d i))) fun i => (cvp (x i)).Asked (solving (d i) (γ i)) := by
  refine ((small_bases hx.fst.enum_of_matrix.un hn (small_entry hn hg hx one le basis)).prod
    (small_target hn hg hx one le basis).option).mono ?_
  rintro i ⟨_, o⟩ asked
  obtain ⟨k, y, ⟨V, h⟩, -, rfl, target⟩ := (costs_cvp (p := 0) (τ := 0) (R := 0) (one i)
    (J := fun k y => Met (γ i) (x i) (⟨k, y.1⟩, y.2)) (fun _ _ ⟨_, h⟩ => h.basis)
    (fun _ _ _ h _ chosen => ⟨h.next (one i) (basis i) chosen, le_rfl⟩)
    (x i) ⟨[], .top (basis i)⟩).asks _ asked
  exact ⟨⟨h.rank ▸ Nat.le_add_right .., fun a b => ⟨_, ⟨V, h⟩, a, b, rfl⟩⟩, fun t ht => ⟨_, V, target t ht ▸ h⟩⟩

end

/-! ### Time -/

private derive_poly along

/-- The line through `v`, in a given dimension. -/
@[poly 1010] private theorem poly_line {v : ∀ i, RatVector (d i)} (hd : PolyFin Γ d) (hv : Poly Γ v) :
    Poly Γ fun i => span ℚ {v i} := (Poly.span_list (.const 1) hd (hv.cons .nil)).congr fun _ => by simp

private theorem polyU_rank {B : ∀ i, RatMatrix (d i) (n i + 1)} (hB : Poly Γ B)
    (basis : ∀ i, HasIndependentColumns (B i)) :
    PolyU Γ n :=
  ((PolyEnum.of_isBasis hB basis).un.un_sub (.const (UnaryNumber.mk 1))).congr fun _ => rfl

private theorem pbd_rounds {B : ∀ i, RatMatrix (d i) (n i + 1)} {v : ∀ i, RatVector (d i)} (hv : Poly Γ v)
    (hB : Poly Γ B) (basis : ∀ i, HasIndependentColumns (B i)) : PBd Γ fun i => rounds (v i) (B i) :=
  lllRounds.bd (by poly [findbasis, adapt, polyU_rank hB basis])

section
variable {x : ∀ i, RatMatrix (d i) (n i + 1) × RatVector (d i)} {inner : ∀ i, AllowedAnswers (Cvp (d i) (n i))}
  {v : ∀ i, RatVector (d i)} (h' : Short Γ (fun _ q => HasIndependentColumns q.1) inner) (hx : Poly Γ x)
  (basis : ∀ i, HasIndependentColumns (x i).1)
include hx basis

@[poly] private theorem poly_elementary (rank : PolyU Γ n) (hv : Poly Γ v)
    (mem : ∀ i, toSpace (v i) ∈ latticeOf (x i).1 ∧ v i ≠ 0) : Poly Γ fun i => primitive (x i).1 (v i) := by
  refine .resize_small (by poly [primitive])
    (small_latP hx.fst.leafCount ((PBd.const 2).mul hv.leafCount)) fun i => ⟨?_, ?_⟩
  · exact (primitive_spec (basis i) (mem i).1 (mem i).2).1.mem
  · exact (primitive_spec (basis i) (mem i).1 (mem i).2).2.trans (norm_pt_le_leafCount ..)

/-- The basis of line 9 is computed, and gets the size of an LLL-reduced basis. -/
private theorem poly_perp {H : ∀ i, RatMatrix (d i) (d i)} {C : ∀ i, RatMatrix (d i) (n i)} (rank : PolyU Γ n)
    (hH : Poly Γ H) (hC : Poly Γ C)
    (h : ∀ i, ∃ v, IsPrimVec v (x i).1 ∧ H i = projAlong (span ℚ {v}) ∧ C i = rest v (x i).1) :
    Poly Γ fun i => H i * C i := by
  have dim := hx.fst.enum_of_matrix
  have projected : Poly Γ fun i => H i * (x i).1 := by poly
  refine resize_cols dim (.fin rank) projected.leafCount (by poly) (rank.bd.add ((PBd.const 2).mul hx.fst.leafCount))
    fun i j => ?_
  obtain ⟨v, primitive, along, reduced⟩ := h i
  rw [along, reduced, ← perp]
  refine ⟨((lat_perp (basis i) primitive).trans (lat_projAlong_mul (rspan_line v) _).symm).le (col_mem_latP _ j), ?_⟩
  grw [norm_col_perp_le (basis i) primitive, lam_perp_le (basis i) primitive j.2,
    (basis i).lam_le_leafCount (Nat.succ_le_succ j.2), pow_add]

include h' in
/-- Lines 6 to 14. The basis of line 9 gets the size of a reduced basis. -/
private theorem feas_descend {z₁ : ∀ i, Option (RatVector (d i))} (rank : PolyU Γ n) (hz₁ : Poly Γ z₁) (hv : Poly Γ v)
    (mem : ∀ i, toSpace (v i) ∈ latticeOf (x i).1 ∧ v i ≠ 0) :
    Feas Γ (fun i => (ans i).add (inner i)) fun i => descend (x i) (z₁ i) (v i) := by
  have dim := hx.fst.enum_of_matrix
  have prim i := (primitive_spec (basis i) (mem i).1 (mem i).2).1
  have posDef i := (isBasis_proj_findbasis (basis i) (prim i)).posDef
  unfold descend
  keep hw := poly_elementary hx basis rank hv mem
  keep hH := by poly
  keep hA := (brisk_adaptKer (by poly) hx.fst hH).feas, fun _ => sure_adaptKer
  keep hY := by poly
  keep hU := feas_lllText (poly_colGram (.fin rank) hY) posDef, fun i => sure_lllText (posDef i)
  keep hC := by poly
  keep hC' := poly_perp hx basis rank hH hC fun i => ⟨_, prim i, rfl, rfl⟩
  keep ht := by poly
  refine .bind (h'.ask (hC'.mk ht) fun i => isBasis_perp (basis i) (prim i)).feas.inr ?_
  poly

include h' in
/-- One level. -/
private theorem feas_level (h : Short Γ (fun _ q => HasIndependentColumns q.1.2) ans)
    (sound : ∀ i q o, ans i q o → solving (d i) (γ i) q o) (hg : PBd Γ g) (le : ∀ i, γ i ≤ 2 ^ g i) :
    Feas Γ (fun i => (ans i).add (inner i)) fun i => level (x i) := by
  have rank := polyU_rank hx.fst basis
  have dim := hx.fst.enum_of_matrix
  have decode := (h.ask (x := fun i => (⟨_, (x i).1⟩, some (x i).2)) (by poly) basis).feas
  have solved {i o u} (h : ans i (⟨_, (x i).1⟩, none) o) (e : o = some u) :
      (SVPIn _ (γ i) (d i)).IsSolution (x i).1 u :=
    have ⟨_, e', sol⟩ := sound i _ _ h (basis i)
    Option.mem_unique e' e ▸ sol
  have vectors := small_latP hx.fst.leafCount (hg.add ((PBd.const 2).mul hx.fst.leafCount))
  have short := (h.ask (x := fun i => (⟨_, (x i).1⟩, none)) (by poly) basis).feas.resize (vectors.option.mono
    fun i o out u e => ⟨(solved out e).1, norm_le_of_sol (basis i) (le i) (solved out e)⟩)
  unfold level
  poly
  refine feas_descend h'.weaken⁺ hx.weaken⁺ (fun _ => basis _) rank.weaken⁺ (by poly) .var ?_
  rintro ⟨⟨_, _, answer⟩, _, isSome⟩
  exact ⟨(solved answer isSome).1, (solved answer isSome).2.1⟩

end

/-- The factor of Theorem 3 has polynomially many bits. -/
private theorem factor_le {γ : ℝ} {g k n : ℕ} (hγ : 1 ≤ γ) (γ_le : γ ≤ 2 ^ g) (le : k ≤ n) :
    γ ^ 2 * √k ≤ 2 ^ (g * 2 + n) := by
  rw [pow_add, pow_mul]
  gcongr
  exact (Real.sqrt_natCast_le k).trans (mod_cast le.trans n.lt_two_pow_self.le)

/-- Solutions of `CVP` within the factor `2^g` are short. -/
private theorem short_solutions (hg : PBd Γ g) (le : ∀ i, γ i ≤ 2 ^ g i) :
    Short Γ (fun _ q => HasIndependentColumns q.1) fun i => (CVPIn (n i) (γ i) (d i)).ans := by
  have fits : Short (O := fun i _ => RatVector (d i)) Γ (fun i (q : RatMatrix (d i) (n i) × RatVector (d i)) =>
      HasIndependentColumns q.1)
      fun i => Common.shortAns (solBd (g i)) := .of_bd (by poly)
  refine Small.mono (by exact fits) ?_
  rintro ⟨i, q, basis⟩ o answer y hy
  obtain ⟨z, hz, sol⟩ := answer basis
  exact Option.mem_unique hz hy ▸ fits_CVP (le i) q z basis sol

/-- The LLL algorithm in line 7 makes polynomially many rounds. -/
private theorem exists_rounds_le {x : ∀ i, RatMatrix (d i) (n i) × RatVector (d i)} (hg : PBd Γ g) (hx : Poly Γ x)
    (one : ∀ i, 1 ≤ γ i) (le : ∀ i, γ i ≤ 2 ^ g i) (basis : ∀ i, HasIndependentColumns (x i).1) :
    Γ.Bdd fun i R => ∀ k (q : RatMatrix (d i) (k + 1) × RatVector (d i)) v, Called (γ i) (x i) q → Chosen (γ i) q.1 v →
        rounds v q.1 ≤ R := by
  have hn := (PolyEnum.of_isBasis hx.fst basis).un
  obtain ⟨M, hM, small⟩ := small_met hn hg hx one le basis
  let Δ := Γ.ext (fun _ => ℕ) fun i k => k ≤ n i
  let Θ := Δ.ext (fun p => RatMatrix (d p.1) (p.2.1 + 1) × RatVector (d p.1)) fun p => Called (γ p.1) (x p.1)
  have instances :
      Small Δ _ fun p (q : RatMatrix (d p.1) (p.2.1 + 1) × RatVector (d p.1)) => Called (γ p.1) (x p.1) q :=
    ⟨_, hM.weaken, fun _ _ h => (Nat.add_le_add_right (Nat.le_add_left ..) _).trans (small _ _ h.met)⟩
  have vectors : Small Θ _ fun p => Chosen (γ p.1.1) p.2.1.1 :=
    (small_chosen hn hg hx one le basis).weaken.weaken.mono fun p v chosen => p.2.2.met.elim fun V level =>
      ⟨V, ⟨_, _⟩, _, level.next (zero_le_one.trans (one _)) (basis _) chosen⟩
  obtain ⟨_, forInstance, le₁⟩ := (pbd_rounds (Γ := Θ.ext _ fun p => Chosen (γ p.1.1) p.2.1.1) .var
    (by poly) fun p => p.1.2.2.basis).of_ext vectors
  obtain ⟨_, forRank, le₂⟩ := forInstance.of_ext instances
  obtain ⟨R, hR, le₃⟩ := forRank.of_ext (Small.nat_le hn.toPoly)
  exact ⟨R, hR, fun i k q v h chosen =>
    ((le₁ ⟨⟨i, k, Nat.le_of_succ_le h.rank_le⟩, q, h⟩ v chosen).trans (le₂ ..)).trans (le₃ ..)⟩

/-- The recursive call of line 11 is made on an instance that the recursion meets. -/
private theorem Called.descends {d n k : ℕ} {γ : ℝ} {x : RatMatrix d n × RatVector d}
    {q : RatMatrix d (k + 1) × RatVector d} {q'} (h : Called γ x q) (hγ : 1 ≤ γ) (hx : HasIndependentColumns x.1)
    (asked : (level q).Asked ((solving d γ).add (CVPIn k (γ ^ 2 * √k) d).ans) (.inr q')) : Called γ x q' := by
  obtain ⟨pos, v, chosen, rfl⟩ :=
    (costs_level (p := 0) (τ := 0) (T := 0) hγ h.basis fun _ _ _ => le_rfl).asks _ asked
  exact ⟨pos, h.met.next hγ hx chosen⟩

/-- There are `n - 1` levels, each with two calls, a recursive call and at most `R` rounds of the LLL algorithm. -/
private theorem events_cvp {d n R : ℕ} {γ : ℝ} {x : RatMatrix d n × RatVector d} (hγ : 1 ≤ γ) (pos : 1 ≤ n)
    (hx : HasIndependentColumns x.1)
    (rounds_le : ∀ k (q : RatMatrix d (k + 1) × RatVector d) v, Called γ x q → Chosen γ q.1 v → rounds v q.1 ≤ R) :
    (cvp x).events (.on (solving d γ)) ≤ ((n - 1) * (3 + R) : ℕ) :=
  (costs_cvp (J := fun _ => Called γ x) hγ (fun _ _ => Called.basis)
    (fun k q v h pos chosen => ⟨⟨pos, h.met.next hγ hx chosen⟩, by simpa using rounds_le k q v h chosen⟩)
    x ⟨pos, [], .top hx⟩).events

section
variable {x : ∀ i, RatMatrix (d i) (n i) × RatVector (d i)} (h : Short Γ (fun _ q => HasIndependentColumns q.1.2) ans)
  (sound : ∀ i q o, ans i q o → solving (d i) (γ i) q o) (hg : PBd Γ g) (hx : Poly Γ x) (one : ∀ i, 1 ≤ γ i)
  (le : ∀ i, γ i ≤ 2 ^ g i) (pos : ∀ i, 1 ≤ n i) (basis : ∀ i, HasIndependentColumns (x i).1)
include h sound hg hx one le pos basis

/-- One program for the recursion: the levels are the ranks, the instances of all levels have size at most `M`. -/
private theorem feas_recursion : Feas Γ (pace := .free) ans fun i => cvp (x i) := by
  have hn := (PolyEnum.of_isBasis hx.fst basis).un
  obtain ⟨M, hM, small⟩ := small_met hn hg hx one le basis
  let inner i k : AllowedAnswers (Cvp (d i) k) := (CVPIn k (γ i ^ 2 * √k) (d i)).ans
  let Δ (f : ℕ → ℕ) := Γ.tower (fun i k => Cvp (d i) (f k)) (fun i _ => Called (γ i) (x i)) fun i _ _ => M i + n i
  have called {f} (p : (Δ f).ι) : Called (γ p.1) (x p.1) p.2.2.1 := p.2.2.2
  have query f : Poly (Δ f) fun p => p.2.2.1 := by
    refine ⟨.inp, hM.older.of_le fun p => le_trans ?_ (small _ _ (called p).met)⟩
    exact Nat.add_le_add_right (Nat.le_add_left ..) _
  have bottom : Poly (Δ id) fun p => p.2.1 = 0 :=
    (PolyEnum.of_isBasis (query id).fst fun p => (called p).basis).un.toPoly.eq (.const 0)
  have step : Feas (Δ (· + 1)) (pace := .free) (fun p => (ans p.1).add (inner p.1 p.2.1)) fun p => level p.2.2.1 := by
    have digits : PBd (Δ (· + 1)) fun p => g p.1 * 2 + n p.1 := PBd.older (by poly : PBd Γ fun i => g i * 2 + n i)
    have outer : Short (Δ (· + 1)) (fun _ q => HasIndependentColumns q.1.2) fun p => ans p.1 :=
      Small.via (Δ := (Δ (· + 1)).ext (fun p => (BothSig (d p.1)).Query) fun _ q => HasIndependentColumns q.1.2) h
        (fun p => ⟨p.1.1, p.2⟩) (PBd.sz.of_le fun p => by simp only [Δ]; omega)
    have recursive : Short (Δ (· + 1)) (fun _ q => HasIndependentColumns q.1) fun p => inner p.1 p.2.1 :=
      short_solutions digits fun p => factor_le (one _) (le _) (Nat.le_of_succ_le (called p).rank_le)
    refine feas_level recursive (query _) (fun p => (called p).basis) outer (fun p => sound p.1) digits fun p => ?_
    exact (le p.1).trans (pow_le_pow_right₀ one_le_two (by omega))
  have correct i k q (h : Called (γ i) (x i) q) : (cvp q).Sure (ans i) (inner i k q) :=
    fun o out basis => (calls_cvp (one i) basis).sure o (out.mono (sound i)) h.pos
  have tower := Feas.tower (T := fun i => Cvp (d i)) (ans := ans) (cor := inner) (m := fun i _ _ => M i + n i)
    (fun _ _ => cvp) (fun _ _ => level) (fun _ _ _ => rfl) (fun i k q h => h.rank_le.trans (Nat.le_add_left ..))
    bottom (.pure .none) step correct fun i k q h q' asked =>
      ⟨h.descends (one i) (basis i) (asked.mono (Sum.rec (sound i) fun _ _ => id)), le_rfl⟩
  have solution : Small Γ _ fun i => inner i (n i) (x i) := Small.le
    (short_solutions (by poly : PBd Γ fun i => g i * 2 + n i) fun i => factor_le (one i) (le i) le_rfl)
    (Ctx.Le.refl.cut hx basis)
  have run := (tower.le (.toOver (ψ := fun i => ⟨i, n i, x i, pos i, [], .top (basis i)⟩) .refl hx.1
    (hM.add hn.bd))).resize_sure solution fun i => correct i _ _ ⟨pos i, [], .top (basis i)⟩
  have queries := (small_query hn hg hx one le basis).mono fun i q (asked : (cvp (x i)).Asked (ans i) q) =>
    asked.mono (sound i)
  exact ⟨run.program, queries, run.records, run.timely⟩

/-- [DH11, Section 5], the time of Algorithm 1, by Lemma 5; the oracles solve their problems for a factor `γ ≤ 2^g`. -/
@[poly] theorem brisk_cvp : Brisk Γ ans fun i => cvp (x i) := by
  have hn := (PolyEnum.of_isBasis hx.fst basis).un
  obtain ⟨R, hR, rounds_le⟩ := exists_rounds_le hg hx one le basis
  refine (feas_recursion h sound hg hx one le pos basis).brisk ⟨fun i => (n i - 1) * (3 + R i), by poly, fun i => ?_⟩
  exact (wp_mono_laws (L := .on _) (L' := .on _) (fun q μ hμ a ha => sound i q a (hμ a ha)) le_rfl le_rfl).trans
    (events_cvp (one i) (pos i) (basis i) (rounds_le i))

end

end Time

/-! ## Theorem 2 -/

open LM09

variable {d n k : ℕ} {γ : ℝ} {B : RatMatrix d k}

theorem pad_mulVec (B : RatMatrix d k) (x : RatVector k) : pad B *ᵥ x = Fin.snoc (α := fun _ => ℚ) (B *ᵥ x) 0 := by
  ext i
  induction i using Fin.lastCases <;> simp [pad, mulVec]

theorem init_pad_mulVec (B : RatMatrix d k) (x : RatVector k) : Fin.init (pad B *ᵥ x) = B *ᵥ x := by
  rw [pad_mulVec, Fin.init_snoc]

theorem norm_pad_mulVec (B : RatMatrix d k) (x : RatVector k) : ‖toSpace (pad B *ᵥ x)‖ = ‖toSpace (B *ᵥ x)‖ := by
  simp [pad_mulVec, norm_pt_two, dotProduct, Fin.sum_univ_castSucc]

theorem isBasis_pad (hB : HasIndependentColumns B) : HasIndependentColumns (pad B) :=
  isBasis_iff_injective.2 fun x y e => isBasis_iff_injective.1 hB <| by
    rw [← init_pad_mulVec, e, init_pad_mulVec]

theorem lam_pad_le (hB : HasIndependentColumns B) (hk : 1 ≤ k) :
    successiveMinimum (latticeOf (pad B)) 1 ≤ successiveMinimum (latticeOf B) 1 := by
  obtain ⟨z, ne, le⟩ := (hB.lam_one_le_iff hk).1 le_rfl
  exact ((isBasis_pad hB).lam_one_le_iff hk).2 ⟨z, ne, (norm_pad_mulVec ..).trans_le le⟩

theorem sol_of_pad (hB : HasIndependentColumns B) (hk : 1 ≤ k) (hγ : 1 ≤ γ) {v}
    (hv : (SVPIn k γ (d + 1)).IsSolution (pad B) v) :
    (SVPIn k γ d).IsSolution B (Fin.init v) := by
  obtain ⟨mem, ne, short⟩ := hv
  obtain ⟨z, rfl⟩ := mem_latP.1 mem
  rw [init_pad_mulVec]
  refine ⟨mulVec_mem_latP _ _, ?_, ?_⟩
  · rwa [Ne, hB.mulVec_ratV_eq_zero, ← (isBasis_pad hB).mulVec_ratV_eq_zero]
  · calc ‖toSpace (B *ᵥ ratV z)‖ = ‖toSpace (pad B *ᵥ ratV z)‖ := (norm_pad_mulVec ..).symm
      _ ≤ γ * successiveMinimum (latticeOf (pad B)) 1 := short
      _ ≤ γ * successiveMinimum (latticeOf B) 1 := mul_le_mul_of_nonneg_left (lam_pad_le hB hk) (zero_le_one.trans hγ)

private theorem sound_answer (hγ : 1 ≤ γ) (q : Bases d × Option (RatVector d))
    (h : HasIndependentColumns q.1.2 ∧ 2 ≤ q.1.1 ∧ q.1.1 ≤ n) :
    (answer q).Abides (SVPle (d + 1) (n + 1) γ).ans (SVPle (d + 1) (n + 1) γ).IsInstance (solving d γ q) := by
  obtain ⟨hB, two_le, le_n⟩ := h
  obtain ⟨⟨k, B⟩, _ | t⟩ := q
  · have pos : 1 ≤ k := one_le_two.trans two_le
    have inst : (SVPle (d + 1) (n + 1) γ).IsInstance ⟨k, pad B⟩ := ⟨⟨pos, le_n.trans n.le_succ⟩, isBasis_pad hB⟩
    refine (Abides.call inst).bind fun _ solves => .pure fun _ => ?_
    obtain ⟨v, rfl, hv⟩ := solves inst
    exact ⟨_, rfl, sol_of_pad hB pos hγ hv⟩
  · have direct :
        (bddVia (B, t)).Abides (SVPIn (k + 1) γ (d + 1)).ans HasIndependentColumns
          ((BDDIn k (1 / (2 * γ)) d).ans (B, t)) :=
      ⟨fun o out hx => (det_bddVia_svp hγ hx).sure o out, (queries_bddVia (x := (B, t)) hB).asks.of_top⟩
    have decodes := direct.subst fun C hC =>
      have inst : (SVPle (d + 1) (n + 1) γ).IsInstance ⟨k + 1, C⟩ := ⟨⟨k.succ_pos, Nat.succ_le_succ le_n⟩, hC⟩
      (Abides.call (S := SvpSig (d + 1)) (ans := (SVPle (d + 1) (n + 1) γ).ans) inst).imp fun _ solves _ => solves inst
    have mem := (sure_bddVia (x := (B, t))).mono fun _ mem z hz => mem_latP_iff_qlat.1 (mem z hz)
    exact ⟨(mem.subst fun _ _ _ => trivial).and decodes.sure, decodes.asks⟩

/-- [DH11, Theorem 2], with [LM09, Theorem 1]; all queries are instances. -/
theorem sound_cvpSvp [∀ r ν, (smithTask r ν).Method]
    (hγ : 1 ≤ γ) (hn : 1 ≤ n) {x : RatMatrix d n × RatVector d} (hx : HasIndependentColumns x.1) :
    (cvpSvp x).Abides (SVPle (d + 1) (n + 1) γ).ans (SVPle (d + 1) (n + 1) γ).IsInstance
      fun o => ∃ v ∈ o, (CVPIn n (γ ^ 2 * √n) d).IsSolution x v :=
  .subst ((calls_cvp hγ hx).toAbides.imp fun _ solves => solves hn) (sound_answer hγ)

variable {Γ : Ctx} {d n g : Γ.ι → ℕ} {γ : Γ.ι → ℝ} {ans : ∀ i, AllowedAnswers (SvpSig (d i + 1))}

@[poly] theorem poly_pad {B : ∀ i, RatMatrix (d i) (n i)} (hn : PolyFin Γ n) (hB : Poly Γ B) :
    Poly Γ fun i => pad (B i) := by
  poly [pad]

variable (h : Short Γ (fun _ q => HasIndependentColumns q.2) ans)
include h

@[poly] private theorem brisk_bdd {x : ∀ i, RatMatrix (d i) (n i) × RatVector (d i)} (hn : Poly Γ n) (hx : Poly Γ x)
    (basis : ∀ i, HasIndependentColumns (x i).1) :
    Brisk Γ ans fun i => (bddVia (x i)).subst fun C => ask (S := SvpSig (d i + 1)) ⟨_, C⟩ := by
  have call : Brisk (Γ.ext (fun i => RatMatrix (d i + 1) (n i + 1)) fun _ => HasIndependentColumns) (fun p => ans p.1)
      fun p => ask (S := SvpSig (d p.1 + 1)) ⟨_, p.2.1⟩ := by poly [Short.ask]
  exact brisk_subst (brisk_bddVia (.out call.feas) hx basis) (fun _ => (queries_bddVia (basis _)).asks) call
    fun _ _ => trivial

private theorem brisk_answer {q : ∀ i, Bases (d i) × Option (RatVector (d i))} (hq : Poly Γ q)
    (basis : ∀ i, HasIndependentColumns (q i).1.2) : Brisk Γ ans fun i => answer (q i) := by
  poly [Short.ask, PolyEnum.of_isBasis, answer, isBasis_pad]

/-- [DH11, Theorem 2], the time, with an oracle for `SVP_γ`, `γ ≤ 2^g`. -/
theorem brisk_cvpSvp (solves : ∀ i q o, ans i q o → (SVPle (d i + 1) (n i + 1) (γ i)).ans q o) (hg : PBd Γ g)
    {x : ∀ i, RatMatrix (d i) (n i) × RatVector (d i)} (hx : Poly Γ x) (pos : ∀ i, 1 ≤ n i) (one : ∀ i, 1 ≤ γ i)
    (le : ∀ i, γ i ≤ 2 ^ g i) (basis : ∀ i, HasIndependentColumns (x i).1) : Brisk Γ ans fun i => cvpSvp (x i) := by
  have answers : Brisk (Γ.ext (fun i => Bases (d i) × Option (RatVector (d i))) fun _ q => HasIndependentColumns q.1.2)
      (fun p => ans p.1)
      fun p => answer p.2.1 := by poly [brisk_answer]
  refine brisk_subst_good (fun _ short sound => brisk_cvp short sound hg hx one le pos basis) (fun i => ?_) answers
    fun _ ⟨_, o⟩ => ?_
  · exact (calls_cvp (one i) (basis i)).asks.mono fun q hq =>
      ⟨hq.1, fun o out => (sound_answer (one i) q hq).sure o (out.mono (solves i))⟩
  · cases o <;> trivial

end QL.Common.DH11
