/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Cut.Proof
import QL.Algo.Lattice.Basis.ListsPoly
import QL.Algo.Lattice.Rat.Reduce
import QL.Run.Short.Lists
import QL.Text.Alg.Course.Meets
public import QL.Data.Height.Matrix
import QL.Lattice.Euclid.Flag.Blocks
import QL.Run.Texts.BriskCosts

/-! # Paper 2: sizes and running time in Theorem 4.5 (a), Corollary 4.6 and Proposition 10.7 -/

public section

namespace QL.P02

open Matrix Euclid Alg

variable {Γ : Ctx} {n N : Γ.ι → ℕ} {B : ∀ i, List (QVec (n i))} {d : Γ.ι → ℚ} {a : ∀ i, QVec (n i)}
  {X : ∀ i, QMat (n i)} {ans : ∀ i, AllowedAnswers (subSig (n i))}

derive_poly dil given (K := ℚ)

/-- The vector `v` of `v vᵀ` is computed once. -/
private theorem poly_outer (ha : Poly Γ a) : Poly Γ fun i => vecMulVec (a i) (a i) :=
  ha.let_ (f := fun _ v => vecMulVec v v) (by clear ha; poly)

/-- The factor and the matrix are computed once. -/
private theorem poly_scale (hd : Poly Γ d) (hX : Poly Γ X) : Poly Γ fun i => d i • X i :=
  (hd.mk hX).let_ (f := fun _ p => p.1 • p.2) (by clear hd hX; poly)

@[poly] theorem poly_dilO (hN : PolyU Γ N) (hX : Poly Γ X) (ha : Poly Γ a) :
    Poly Γ fun i => dilO (N i) (X i) (a i) :=
  hX.let_ (f := fun i X => dilO (N i) X (a i)) (by poly [dilO, poly_scale, poly_outer])

@[poly] theorem poly_supNorm (ha : Poly Γ a) : Poly Γ fun i => supNorm (a i) := by
  have hl : Poly Γ fun i => List.ofFn fun j => |a i j| := by poly
  refine .foldr hl (.const 0) (by poly) (((Poly.const 0).small.or (.mem hl)).mono ?_)
  rintro i _ ⟨u, v, e, rfl⟩
  exact (v.foldr_max_eq_or_mem 0).imp_right fun mem => e ▸ List.mem_append_right u mem

open Classical in
/-- The members of a list that lie in the lattice of `B`: its HNF basis is computed once. -/
theorem poly_filter_spanZ {l : ∀ i, List (QVec (n i))} (hn : PolyU Γ n) (hB : Poly Γ B) (hl : Poly Γ l) :
    Poly Γ fun i => (l i).filter (· ∈ listSpan ℤ (B i)) :=
  (poly_spanZ hn hB).share fun lattice => hl.weaken.list_filter
    (Poly.zmem .var lattice.weaken fun _ => fg_listSpan _).decide

@[poly] theorem poly_roundBits (hn : PolyU Γ n) : PolyU Γ fun i => roundBits (n i) := Poly.un_clog (.const 4) (by poly)

private theorem small_rounded (hn : PolyU Γ n) :
    Small Γ (fun i => QVec (n i)) fun i u => ∃ (_ : Ties) (a : QVec (n i)), u = rounded a := by
  refine (Small.finPi hn.bd (.rat (poly_roundBits hn).bd (.const 0))).mono ?_
  rintro i _ ⟨_, a, rfl⟩ j
  obtain rfl | ha := eq_or_ne a 0
  · simp [show rounded (0 : QVec (n i)) j = 0 by simpa [rounded] using near_intCast (a := 0) (i := j) (z := 0),
      Nat.one_le_two_pow]
  · exact ⟨(Den.grid (rounded_mem ha j).1).den_le (by positivity), (rounded_mem ha j).2⟩

/-- Rules for ties that take polynomial time. -/
class Ties.Fast [Ties] : Prop where
  poly {Γ : Ctx} {n : Γ.ι → ℕ} {a : ∀ i, QVec (n i)} : PolyU Γ n → Poly Γ a → Poly Γ fun i => rounded (a i)

attribute [local instance] Ties.upward in
instance : Ties.Fast where
  poly {_ n a} hn ha := .resize_small
    ((poly_supNorm ha).let_ (f := fun i c j => (round (a i j / c * 2 ^ roundBits (n i)) : ℚ) / 2 ^ roundBits (n i))
      (by poly)) (small_rounded hn) fun _ => ⟨_, _, rfl⟩

/-- The LLL algorithm, when the basis and its Gram matrix are at hand. -/
theorem brisk_lllList_of (hn : PolyU Γ n) (hB : Poly Γ B) (h : ∀ i, Indep (B i)) (gram : Poly Γ fun i => gramL (B i)) :
    Brisk Γ (fun _ => ⊤) fun i => lllList (B i) := by
  have basis : Brisk Γ (fun _ => ⊤) fun i => lllList (B i) :=
    (feas_lllText gram fun i => (h i).posDef).bind (by poly [poly_combine])
  refine basis.resize_sure (small_reduced hn.bd hB.leafCount hB.leafCount) fun i => sure_lllList.mono ?_
  obtain ⟨indep, lat, -, red, le⟩ := (h i).lll
  exact fun _ e => e ▸ ⟨indep, red.size, lat.le, le⟩

/-- P02 Fact 2.1 (a): the algorithm of [LLL82] takes polynomial time. -/
theorem brisk_lllList (hn : PolyU Γ n) (hB : Poly Γ B) (h : ∀ i, Indep (B i)) :
    Brisk Γ (fun _ => ⊤) fun i => lllList (B i) :=
  Feas.share hB fun kept => brisk_lllList_of hn.weaken kept (fun _ => h _) (poly_gramL kept)

/-- P02 Fact 2.1 (d): the running time. -/
theorem brisk_nearestText {t : ∀ i, QVec (n i)} (hn : PolyU Γ n) (hB : Poly Γ B) (ht : Poly Γ t)
    (h : ∀ i, Indep (B i)) : Brisk Γ (fun _ => ⊤) fun i => nearestText (B i) (t i) := by
  refine .share (poly_gramL hB) ?_
  keep gram
  have target := (poly_coords hB ht).pi_neg Poly.var.ring_neg
  exact .bind (feas_planeText gram (fun i => gsSq_ne_zero (h i).posDef) target) (.step _ (by poly))

section
variable {B₁ : ∀ i, List (QVec (n i))} (hn : PolyU Γ n) (hB : Poly Γ B) (hB₁ : Poly Γ B₁) (h : ∀ i, Indep (B i))
  (h₁ : ∀ i, Indep (B₁ i)) (hs : ∀ i, IsSaturated (latL (B₁ i)) (latL (B i)))
include hn hB hB₁ h h₁ hs

/-- The quotient, when the projection and the lattice are at hand. -/
theorem brisk_quotientText_of (along : Poly Γ fun i => 1 - projL (B₁ i)) (hL : Poly Γ fun i => listSpan ℤ (B i)) :
    Brisk Γ (fun _ => ⊤) fun i => quotientText (B i) (B₁ i) := by
  have bases i := quot_bases (h i) (h₁ i) (hs i)
  have short i : ((adapted (B i) (B₁ i)).drop (B₁ i).length).length ≤ n i :=
    (List.drop_sublist ..).length_le.trans (adapted_spec (h i) _).1.length_le
  unfold quotientText
  keep hπ := along
  keep hU := poly_pickBasis_list (poly_map_mulVec hπ hB)
  keep hA := poly_adapted_of hn hB hπ
  keep hC := poly_map_mulVec hπ (hB₁.list_length.list_drop hA)
  keep hQ := poly_basisFrom hn hC hU (fun i => (bases i).1) (fun i => (bases i).2.2.1) (fun i => (bases i).2.2.2.1)
    fun i => (bases i).2.2.2.2
  have rank := Poly.enum_zrank hL
  have generators := Poly.zgen hL
  have images : Poly Γ fun i j => (1 - projL (B₁ i)) *ᵥ zgen (listSpan ℤ (B i)) j :=
    .lam rank (.mulVec (.const 1) hπ.weaken (generators.weaken.app .var))
  refine .share images ?_
  keep images
  exact .step _ (hQ.mk (hQ.list_map (.latPoint_fin (poly_zero hn).weaken generators.weaken
    (.intSolve images.weaken .var))))

/-- P02 Lemma 2.2; P03 Lemma 1.2: the basis and the lifts are computed in polynomial time. -/
theorem brisk_quotientText : Brisk Γ (fun _ => ⊤) fun i => quotientText (B i) (B₁ i) :=
  Feas.share (poly_spanZ hn hB) fun lattice => brisk_quotientText_of hn.weaken hB.weaken hB₁.weaken (fun _ => h _)
    (fun _ => h₁ _) (fun _ => hs _) (poly_one_sub_projL hn.weaken hB₁.weaken) lattice

end

theorem brisk_greedyText (hB : Poly Γ B) : Brisk Γ (fun _ => ⊤) fun i => greedyText (B i) := by
  refine .step_share (by poly) fun sorted =>
    .forEach (fun _ u T => T.Sublist u) (fun _ => .slnil) ?_ ((Small.sublist sorted).mono ?_) sorted .nil
      (.step _ (by poly))
  · rintro _ u x v T - sub _ out
    obtain rfl := out_step.1 out
    split
    exacts [sub.trans (List.sublist_append_left ..), sub.append (.refl _)]
  · exact fun _ T ⟨u, v, e, sub⟩ => e ▸ sub.trans (List.sublist_append_left ..)

/-- The removals in step 1: the bases are prefixes of `B`. -/
theorem brisk_removals (hd : Poly Γ d) (hB : Poly Γ B) (h : ∀ i, Indep (B i)) :
    Brisk Γ (fun _ => ⊤) fun i => removals (d i) (B i) := by
  unfold removals
  keep norms := poly_gsList hB h
  refine .loop_measure (fun i C => C <+: B i) (fun _ C => C.length) hB (.step _ (by poly))
    ((Small.sublist hB).mono fun _ _ h => h.sublist) hB.un_length.bd (fun _ => List.prefix_rfl) fun i C C' hC o => ?_
  replace o := out_step.1 o
  split_ifs at o with c
  cases o
  exact ⟨(List.dropLast_prefix C).trans hC, by simpa using List.length_pos_iff.2 c.1⟩

@[poly] theorem poly_orbit (hN : PolyU Γ N) (hX : Poly Γ X) (hB : Poly Γ B) :
    Poly Γ fun i => orbit (N i) (X i) (B i) := hX.let_ (f := fun i X => orbit (N i) X (B i)) (by poly [orbit])

/-- The change of step 1 in Algorithm 10.6, for a part `C` of the basis `B` of a module lattice. -/
theorem brisk_fixO {C : ∀ i, List (QVec (n i))} (hn : PolyU Γ n) (hN : PolyU Γ N) (hX : Poly Γ X) (hB : Poly Γ B)
    (hC : Poly Γ C) (h : ∀ i, Indep (B i)) (hm : ∀ i, IsMod (X i) (latL (B i))) (sub : ∀ i, C i ⊆ B i) :
    Brisk Γ (fun _ => ⊤) fun i => fixO (N i) (X i) (B i) (C i) := by
  choose indep lat len mem using fun i => pickBasis_orbit_spec (N := N i) (h i) (hm i) (sub i)
  refine .bind (.step _ (by poly)) (.ite (by poly)
    (.step_share (poly_pickBasis_list (poly_orbit hN hX hC)).weaken⁺ fun picked => ?_) (.pure hC.weaken⁺))
  refine .step_share (picked.list_length.list_take (poly_adapted hn.weaken⁺ hB.weaken⁺ picked))
    fun meet => ?_
  have basis := (poly_basisFrom hn.weaken⁺ meet picked.weaken⁺ (fun _ => indep _)
      (fun _ => (pickBasis_spec _).1) (fun _ => len _) fun _ => mem _)
  refine .step_share basis fun basis => ?_
  exact brisk_lllList (by poly) basis fun _ => ((indep _).basisFrom (pickBasis_spec _).1 (len _) (mem _)).1

/-- From `C` and further vectors of its lattice, the greedy algorithm takes none that is longer than all of `C`. -/
theorem short_greedy {n : ℕ} {C T : List (QVec n)} (further : ∀ u ∈ T, u ∈ listSpan ℤ C) :
    ∀ u ∈ greedy (C ++ T), u ∈ listSpan ℤ C ∧ normSq u ≤ 2 ^ (3 * leafCount C) := by
  have lattice : ∀ u ∈ C ++ T, u ∈ listSpan ℤ C :=
    List.forall_mem_append.2 ⟨fun _ hu => Submodule.subset_span hu, further⟩
  obtain ⟨indep, sub, -, spans⟩ := greedy_spec (C ++ T)
  refine fun u hu => ⟨lattice u (sub u hu), not_lt.1 fun long => ?_⟩
  obtain ⟨j, rfl⟩ := List.get_of_mem hu
  have short {v : QVec n} : ‖toSpace v‖ ≤ √(2 ^ (3 * leafCount C)) ↔ normSq v ≤ 2 ^ (3 * leafCount C) := by
    rw [Real.le_sqrt (norm_nonneg _) (by positivity), norm_vecR_sq]
    norm_cast
  have spanned : spanL C ≤ spanOfShort (fam (C ++ T)) √(2 ^ (3 * leafCount C)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    obtain ⟨l', e⟩ := List.get_of_mem (List.mem_append_left T (List.getElem_mem l.2))
    exact Submodule.subset_span ⟨l', short.2 (e ▸ normSq_le_of_mem (List.getElem_mem l.2) :), congrArg toSpace e⟩
  exact indep.notMem_span_image (s := {l | ‖fam (greedy (C ++ T)) l‖ ≤ √(2 ^ (3 * leafCount C))}) (x := j)
    (short.not.2 long.not_ge) ((spans _).ge (spanned (mem_spanQ.1 (spanZ_le_spanQ (lattice _ (sub _ hu))))))

/-- The sizes of the answers are among the numbers in which the running time is polynomial. -/
abbrev SmallAns (Γ : Ctx) {n : Γ.ι → ℕ} {A : Γ.ι → Type} [∀ i, Enc (A i)]
    (ans : ∀ i, List (QVec (n i)) × ℚ → A i → Prop) : Prop :=
  Small Γ A fun i a => ∃ q, ans i q a

local_rules [le] SmallAns

/-- If the pairs that are asked have polynomial size, and each answer has a size polynomial in that of its pair, then
the answers have polynomial size. -/
theorem smallAns_of_pairs {A : Γ.ι → Type} [∀ i, Enc (A i)] {asked : ∀ i, List (QVec (n i)) × ℚ → Prop}
    {out : ∀ i, List (QVec (n i)) × ℚ → A i → Prop} (pairs : Small Γ _ asked)
    (answers : Small (Γ.ext _ asked) (fun p => A p.1) fun p => out p.1 p.2.1) :
    SmallAns Γ fun i q a => asked i q ∧ out i q a :=
  (pairs.bind answers).mono fun _ _ ⟨q, hq, ha⟩ => ⟨q, hq, ha⟩

section
variable {D : ∀ i, QVec (n i) → QMat (n i)} {fix : ∀ i, Change (n i)}
  {ok : ∀ i, List (QVec (n i)) → ℚ → Prop} {cls : ∀ i, Submodule ℤ (Vec (Fin (n i))) → Prop}

section
open Real
variable {n : ℕ} {B B₀ : List (QVec n)} {d : ℚ} {A : QMat n} {D : QVec n → QMat n} {fix : Change n}
  {ok : List (QVec n) → ℚ → Prop} {cls : Submodule ℤ (Vec (Fin n)) → Prop}

/-- `A` and `A⁻¹` are products of `J` matrices. -/
private theorem ht_reach [Ties] {m : ℕ} (h : ∀ a : QVec n, a ≠ 0 → Ht m (D (rounded a)) ∧ Ht m (D (rounded a))⁻¹) {s}
    (r : Reach ⊤ (cutRound D fix d) (1, B, 0) s) : Ht (s.2.2 * (m + n)) s.1 ∧ Ht (s.2.2 * (m + n)) s.1⁻¹ := by
  refine r.inv (I := fun s => Ht (s.2.2 * (m + n)) s.1 ∧ Ht (s.2.2 * (m + n)) s.1⁻¹)
    ⟨Ht.one.mono (Nat.zero_le _), by simpa using Ht.one⟩ ?_
  rintro ⟨A, B, J⟩ _ hs o
  obtain ⟨-, -, a, ha, -, rfl⟩ := out_cutRound_inl o
  dsimp only at hs ⊢
  rw [Matrix.mul_inv_rev, add_one_mul]
  exact ⟨((h a ha).1.mul' hs.1).mono (by omega), (hs.2.mul' (h a ha).2).mono (by omega)⟩

/-- A bound for `‖B̃‖²` at all points of a run: the initial value, or `2^(n+3) d²`. -/
@[expose] def gsBd (B₀ : List (QVec n)) (d : ℚ) : ℚ := (B₀.map normSq).sum + 2 ^ (n + 3) * d ^ 2

theorem gsBd_nonneg : 0 ≤ gsBd B₀ d := add_nonneg (sum_normSq_nonneg _) (by positivity)

private theorem normSq_le_gsBd {u} (hu : u ∈ B₀) : normSq u ≤ gsBd B₀ d :=
  (normSq_le_sum hu).trans (le_add_of_nonneg_right (by positivity))

/-- The vectors of a reduced basis have norm at most `√n ‖B̃‖`. -/
theorem normSq_le_of_gsMax_le (h : Indep B) (red : IsSiegelReduced (fam B))
    (le : maxGramSchmidtNorm (fam B) ≤ max (maxGramSchmidtNorm (fam B₀)) (√2 ^ (n + 3) * d)) :
    ∀ u ∈ B, normSq u ≤ n * gsBd B₀ d := by
  have initial : maxGramSchmidtNorm (fam B₀) ≤ √(gsBd B₀ d) :=
    maxGramSchmidtNorm_le (by positivity) fun i => (norm_gramSchmidtVector_le ..).trans <|
    le_sqrt_of_sq_le ((norm_vecR_sq _).trans_le (mod_cast normSq_le_gsBd (List.getElem_mem _)))
  have later : √2 ^ (n + 3) * (d : ℝ) ≤ √(gsBd B₀ d) := by
    refine le_sqrt_of_sq_le ?_
    rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, sq_sqrt two_pos.le]
    exact_mod_cast show 2 ^ (n + 3) * d ^ 2 ≤ gsBd B₀ d from le_add_of_nonneg_left (sum_normSq_nonneg _)
  exact h.normSq_le red.size
    ((le_sqrt (maxGramSchmidtNorm_nonneg _) (mod_cast gsBd_nonneg)).1 (le.trans (max_le initial later)))

variable [Ties] (V : Steps D fix ok cls) (hd : 0 < d) (h₀ : Indep B₀) (c₀ : cls (latL B₀))
include V hd h₀ c₀

private theorem normSq_le_of_red (p : CutPoint D fix ⊤ B₀ d A B) (red : IsSiegelReduced (fam B)) :
    ∀ u ∈ B, normSq u ≤ n * gsBd B₀ d :=
  normSq_le_of_gsMax_le (V.point hd h₀ c₀ p).indep red (V.gsMax_point hd h₀ c₀ p)

/-- A dilation at most doubles the norms. -/
private theorem normSq_le_of_point (p : CutPoint D fix ⊤ B₀ d A B) : ∀ u ∈ B, normSq u ≤ 4 * n * gsBd B₀ d := by
  have nonneg : 0 ≤ gsBd B₀ d := gsBd_nonneg
  have n1 : (1 : ℚ) ≤ n := Nat.one_le_cast.2 (one_le_two.trans V.two_le)
  have weaker : n * gsBd B₀ d ≤ 4 * n * gsBd B₀ d := by gcongr; linarith
  obtain ⟨B', J, r, e⟩ := id p
  have start : RoundInv cls B₀ (A, B', J) := V.inv hd h₀ c₀ r
  obtain rfl | ⟨-, pre⟩ | rfl := e
  · obtain e | ⟨⟨A, C, J⟩, earlier, o⟩ := r.cases_tail
    · cases e
      exact fun u hu => (normSq_le_gsBd hu).trans (le_mul_of_one_le_left nonneg (by linarith))
    have h := V.inv hd h₀ c₀ earlier
    obtain ⟨-, -, a, ha, -, ⟨⟩⟩ := out_cutRound_inl o
    refine List.forall_mem_map.2 fun u hu => ?_
    have before := normSq_le_of_red V hd h₀ c₀ ⟨C, J, earlier, .inr (.inr rfl)⟩ (V.reduce hd h.indep h.cls).red u hu
    rw [← Rat.cast_le (K := ℝ), ← norm_vecR_sq] at before ⊢
    grw [vecR_mulVec, (V.norm _ (rounded_ne_zero ha) (toSpace u)).2, mul_pow, before]
    exact le_of_eq (by push_cast; ring)
  · exact fun u hu => (normSq_le_of_red V hd h₀ c₀ ⟨B', J, r, .inr (.inl ⟨strip_prefix .., List.prefix_rfl⟩)⟩
      start.indep.isRed_lll u (pre.subset hu)).trans weaker
  · exact fun u hu => (normSq_le_of_red V hd h₀ c₀ p (V.reduce hd start.indep start.cls).red u hu).trans weaker

end

/-- Matrices of bounded height, and short vectors of the image of the given lattice, have polynomial size. -/
theorem small_dilated (hn : PolyU Γ n) (hB : Poly Γ B) (hd : Poly Γ d) {m : Γ.ι → ℕ} (hm : PBd Γ m) :
    Small Γ (fun i => QMat (n i) × QMat (n i) × List (QVec (n i))) fun i p =>
      Ht (3 * n i ^ 2 * (m i + n i)) p.1 ∧ Ht (3 * n i ^ 2 * (m i + n i)) p.2.1 ∧ p.2.2.length ≤ n i ∧
        ∀ u ∈ p.2.2, u ∈ listSpan ℤ ((B i).map (p.1 *ᵥ ·)) ∧ normSq u ≤ 4 * n i * gsBd (B i) (d i) := by
  have matrices : Small Γ (fun i => QMat (n i)) fun i A => Ht (3 * n i ^ 2 * (m i + n i)) A := .ratHt hn.bd hn.bd
    (by poly)
  have bases := matrices.bind (β := fun i => List (QVec (n i)))
    ((small_short (Γ := Γ.ext _ fun i A => Ht (3 * n i ^ 2 * (m i + n i)) A) (n := fun p => n p.1)
      (B := fun p => (B p.1).map (p.2.1 *ᵥ ·)) (r := fun p => 4 * n p.1 * gsBd (B p.1) (d p.1)) hn.weaken
      (by poly) (by poly [gsBd])).list hn.bd.weaken)
  exact (matrices.prod (matrices.prod bases)).mono fun _ p ⟨ht, ht', rest⟩ => ⟨ht, ht', p.1, ht, rest⟩

theorem poly_dil_inv (ha : Poly Γ a) (h : ∀ i, a i ≠ 0) : Poly Γ fun i => (dil (a i))⁻¹ := by
  simp only [fun i => dil_inv (h i)]
  poly

@[poly] theorem poly_scaleList (hn : PolyU Γ n) (hB : Poly Γ B) (h : ∀ i, Indep (B i)) :
    Poly Γ fun i => scaleList (B i) := by
  have rank : PolyU Γ fun i => (B i).length := .of_le hB.list_length hn fun i => (h i).length_le
  poly [scaleList]
  refine .of_le (n := fun p => (Int.clog 4 (p.1.2.1 / 4 ^ (B p.1.1).length : ℚ)).natAbs +
    (2 * (B p.1.1).length + 1)) (.add (.rat_clog (by poly)) (by poly)) fun p => ?_
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left (List.mem_range.1 p.2.2).le _)

section
variable {A M : ∀ i, QMat (n i)} (hA : Poly Γ A) (hB : Poly Γ B)
include hA hB

/-- The matrix of the dilation is computed once. -/
private theorem poly_dilate {J : Γ.ι → ℕ} (hM : Poly Γ M) (hJ : Poly Γ J) :
    Poly Γ fun i => (M i * A i, (B i).map (M i *ᵥ ·), J i) :=
  hM.let_ (f := fun i M => (M * A i, (B i).map (M *ᵥ ·), J i)) (by clear hM; poly)

/-- The matrix `A⁻¹` is computed once. -/
private theorem poly_pullBack {S : ∀ i, List (QVec (n i))} (hn : PolyU Γ n) (hS : Poly Γ S) :
    Poly Γ fun i => (A i, (B i).map ((A i)⁻¹ *ᵥ ·), (S i).map ((A i)⁻¹ *ᵥ ·)) :=
  (Poly.matrix_inv hA).let_ (f := fun i M => (A i, (B i).map (M *ᵥ ·), (S i).map (M *ᵥ ·)))
    (by poly)

end

variable (Γ D fix ok cls) in
/-- Variants of the algorithm whose dilations, their inverses and step 1 are computed in polynomial time. -/
structure Variants : Prop where
  variant : ∀ i [Ties], Variant (D i) (fix i) (ok i) (cls i)
  dim : PolyU Γ n
  dil : Poly (Γ.all fun i => QVec (n i)) fun p => D p.1 p.2.1
  dil_inv : Poly (Γ.ext (fun i => QVec (n i)) fun _ a => a ≠ 0) fun p => (D p.1 p.2.1)⁻¹
  change : Brisk (Γ.ext (fun i => List (QVec (n i)) × List (QVec (n i))) fun i x =>
    Indep x.1 ∧ cls i (latL x.1) ∧ x.2 ⊆ x.1) (fun _ => ⊤) fun p => fix p.1 p.2.1.1 p.2.1.2

theorem variants_dil (hn : PolyU Γ n) (h₂ : ∀ i, 2 ≤ n i) :
    Variants Γ (n := n) (fun _ => dil) (fun _ => unchanged) (fun _ => Admissible) fun _ => ⊤ :=
  ⟨fun i _ => variant_dil (h₂ i), hn, dil.poly .var, poly_dil_inv .var fun p => p.2.2, .pure Poly.var.snd⟩

/-- P02 Proposition 10.7: the theorems on sizes and time apply to Algorithm 10.6. -/
theorem variants_dilO (hn : PolyU Γ n) (h₂ : ∀ i, 2 ≤ n i) (hN : PolyU Γ N) (hX : Poly Γ X)
    (root : ∀ i, IsRoot (N i) (X i)) : Variants Γ (fun i => dilO (N i) (X i)) (fun i => fixO (N i) (X i))
      (fun i => AdmissibleO (X i)) fun i => IsMod (X i) where
  variant i _ := variant_dilO (h₂ i) (root i)
  dim := hn
  dil := poly_dilO hN.weaken hX.weaken .var
  dil_inv := (poly_dilO hN.weaken hX.weaken .var).matrix_inv
  change := brisk_fixO hn.weaken hN.weaken hX.weaken Poly.var.fst Poly.var.snd (·.2.2.1) (·.2.2.2.1) (·.2.2.2.2)

namespace Variants

variable [Ties] (V : Variants Γ D fix ok cls)
include V

omit [Ties] in
theorem change_at {Δ : Ctx} {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) {B C : ∀ j, List (QVec (n (φ j)))} (hB : Poly Δ B)
    (hC : Poly Δ C) (h : ∀ j, Indep (B j) ∧ cls (φ j) (latL (B j)) ∧ C j ⊆ B j) :
    Brisk Δ (fun _ => ⊤) fun j => fix (φ j) (B j) (C j) := by poly

local_rules [le] Variants

omit [Ties] in
/-- Step 1. -/
theorem brisk_stepOne (hd : Poly Γ d) (hB : Poly Γ B) (h : ∀ i, Indep (B i)) (c : ∀ i, cls i (latL (B i))) :
    Brisk Γ (fun _ => ⊤) fun i => stepOne (fix i) (d i) (B i) := by
  refine (brisk_lllList V.dim hB h).bind ((brisk_removals (by poly) .var fun p => ?_).bind
    (V.change_at Ctx.Le.refl.ext⁺ Poly.var.weaken .var fun p => ?_))
  · exact sure_lllList _ p.2.2 ▸ (h _).indep_lll
  · obtain ⟨⟨i, _, reduced⟩, _, removed⟩ := p
    obtain rfl := sure_lllList _ reduced
    obtain rfl : _ = strip .. := removed.val_eq.symm
    exact ⟨(h i).indep_lll, (h i).latL_lll ▸ c i, (strip_prefix ..).subset⟩

omit [Ties] in
/-- The dilations along rounded vectors and their inverses have polynomially bounded height. -/
theorem exists_ht : ∃ m, PBd Γ m ∧ ∀ i [Ties] (a : QVec (n i)), a ≠ 0 →
    Ht (m i) (D i (rounded a)) ∧ Ht (m i) (D i (rounded a))⁻¹ := by
  have roundedVec : Small Γ (fun i => QVec (n i)) fun i u => ∃ (_ : Ties) (a : QVec (n i)), a ≠ 0 ∧ u = rounded a :=
    (small_rounded V.dim).mono fun _ _ ⟨rule, a, _, e⟩ => ⟨rule, a, e⟩
  obtain ⟨m₁, hm₁, le₁⟩ := roundedVec.image (f := D) (V.dil.extMono fun _ _ _ => trivial)
  obtain ⟨m₂, hm₂, le₂⟩ := roundedVec.image (f := fun i a => (D i a)⁻¹)
    (V.dil_inv.extMono (by rintro _ _ ⟨_, a, ha, rfl⟩; exact rounded_ne_zero ha))
  exact ⟨_, hm₁.add hm₂, fun i _ a ha => ⟨(Ht.of_leafCount _).mono (le_add_right (le₁ i _ ⟨_, ⟨_, a, ha, rfl⟩, rfl⟩)),
    (Ht.of_leafCount _).mono (le_add_left (le₂ i _ ⟨_, ⟨_, a, ha, rfl⟩, rfl⟩))⟩⟩

variable (hB : Poly Γ B) (h : ∀ i, Indep (B i)) (c : ∀ i, cls i (latL (B i)))
include hB h c

section
variable (hd : Poly Γ d) (pos : ∀ i, 0 < d i)
include hd pos

omit [Ties] in
/-- P02 Theorem 4.5 (a): the sizes of `A`, `A⁻¹` and the bases, for arbitrary answers and every rule for ties. -/
theorem small_cutPoint : Small Γ (fun i => QMat (n i) × QMat (n i) × List (QVec (n i))) fun i p =>
    p.2.1 = p.1⁻¹ ∧ ∃ _ : Ties, CutPoint (D i) (fix i) ⊤ (B i) (d i) p.1 p.2.2 := by
  obtain ⟨m, hm, ht⟩ := V.exists_ht
  refine (small_dilated V.dim hB hd hm).mono ?_
  rintro i ⟨A, _, C⟩ ⟨rfl : _ = A⁻¹, _, p⟩
  obtain ⟨B', J, r, -⟩ := id p
  obtain ⟨htA, htInv⟩ := ht_reach (ht i) r
  have rounds : J * (m i + n i) ≤ 3 * n i ^ 2 * (m i + n i) :=
    Nat.mul_le_mul_right _ ((V.variant i).inv (pos i) (h i) (c i) r).count
  have inv := (V.variant i).point (pos i) (h i) (c i) p
  refine ⟨htA.mono rounds, htInv.mono rounds, inv.indep.length_le, fun u hu =>
    ⟨?_, normSq_le_of_point (V.variant i).toSteps (pos i) (h i) (c i) p u hu⟩⟩
  rw [mem_spanZ, ((h i).map inv.isUnit).2]
  exact inv.sat.le (fam_mem_latL hu)

omit [Ties] in
/-- P02 Theorem 4.5 (a): the sizes of the pairs on which Sub is called. -/
theorem small_cut_asked : Small Γ (fun i => List (QVec (n i)) × ℚ) fun i q =>
    ∃ _ : Ties, (cutWith (D i) (fix i) (B i) (d i)).Asked ⊤ q := by
  refine (((V.small_cutPoint hB h c hd pos).image (f := fun _ x => x.2.2) Poly.var.snd.snd).prod
    (Poly.rat_mul (.const 2) hd).small).mono ?_
  rintro i q ⟨_, ⟨A, C, J⟩, r, o⟩
  obtain ⟨-, rfl⟩ := asked_cutRound o
  exact ⟨⟨(A, A⁻¹, _), ⟨rfl, _, C, J, r, .inr (.inr rfl)⟩, rfl⟩, rfl⟩

/-- The states of a run have polynomial size. -/
private theorem small_state : Small Γ (fun i => CutState (n i)) fun i =>
    Reach (ans i) (cutRound (D i) (fix i) (d i)) (1, B i, 0) := by
  have count : Poly Γ fun i => 3 * n i ^ 2 := by poly
  refine ((V.small_cutPoint hB h c hd pos).bind
    (Q := fun p s => s.1 = p.2.1.1 ∧ s.2.1 = p.2.1.2.2 ∧ s.2.2 ≤ 3 * n p.1 ^ 2)
    (Poly.var.fst.small.prod (Poly.var.snd.snd.small.prod (.nat_le count.weaken)))).mono ?_
  rintro i ⟨A, C, J⟩ r
  exact ⟨(A, A⁻¹, C), ⟨rfl, _, C, J, .mono (fun _ _ => Out.mono fun _ _ _ => trivial) _ _ r, .inl rfl⟩, rfl, rfl,
    ((V.variant i).inv (pos i) (h i) (c i) r).count⟩

/-- P02 Theorem 4.5 (a): the running time. -/
theorem brisk_cut [Ties.Fast] (hans : SmallAns Γ ans) : Brisk Γ ans fun i => cutWith (D i) (fix i) (B i) (d i) := by
  have inv i {s} (r : Reach (ans i) (cutRound (D i) (fix i) (d i)) (1, B i, 0) s) :=
    (V.variant i).inv (pos i) (h i) (c i) r
  have hn := V.dim
  refine .loop_measure _ (fun i s => 3 * n i ^ 2 - s.2.2) (by poly) (.step_share .var fun state => ?_)
    (V.small_state hB h c hd pos) (by poly) (fun _ => .refl) fun _ _ _ r o => ⟨r.tail o, lt_of_out_cutRound o⟩
  have first := (V.le Ctx.Le.refl.ext⁺).brisk_stepOne hd.weaken⁺ state.snd.fst
    (fun p => (inv _ p.1.2.2).indep) fun p => (inv _ p.1.2.2).cls
  have hD := V.dil
  clear V h c pos inv
  refine first.compute.bind (.ite (by poly) (.step _ (by poly)) (.bind (.ask (by poly) ?_)
      (.bind (.step _ (by poly [roundedDir])) (.step _ (by poly [cutAct, poly_dilate, poly_pullBack])))))
  exact Small.mono (hans.le Ctx.Le.refl.ext⁺) fun _ _ answer => ⟨_, answer⟩

end

/-- P02 Corollary 4.6; P03 Corollary 4.15: the sizes of the pairs, for arbitrary answers. -/
theorem small_scales_asked :
    Small Γ (fun i => List (QVec (n i)) × ℚ) fun i q => (scalesWith (cutWith (D i) (fix i)) (B i)).Asked ⊤ q := by
  have hl := poly_lll V.dim hB h
  refine ((Small.mem (poly_scaleList V.dim hl fun i => (h i).indep_lll)).bind
    ((V.le Ctx.Le.refl.ext).small_cut_asked hl.weaken
    (fun p => (h p.1).indep_lll) (fun p => (h p.1).latL_lll ▸ c p.1) .var
    fun p => pos_of_mem_scaleList (h p.1).indep_lll p.2.2)).mono fun i => ?_
  exact Asks.compute_bind (S := subSig _) sure_lllList (.step_bind (.bind (.mapA fun d hd q o => ⟨d, hd, _, o⟩)
    fun _ _ => .step_bind .none))

/-- P02 Corollary 4.6; P03 Corollary 4.15: the running time. -/
theorem brisk_scales [Ties.Fast] (hans : SmallAns Γ ans) :
    Brisk Γ ans fun i => scalesWith (cutWith (D i) (fix i)) (B i) := by
  have hl := poly_lll V.dim hB h
  refine .resize_sure ?_ ((small_short_pow V.dim.bd hl.leafCount ((PBd.const 3).mul hl.leafCount)).list V.dim.bd) ?_
  case refine_2 =>
    refine fun i => .compute_bind sure_lllList (.step_bind (.bind (P := ⊤) (fun _ _ => trivial) fun o _ =>
      .step_bind (.compute fun _ out => out_greedyText.1 out ▸ ?_)))
    exact ⟨(greedy_spec _).1.length_le, short_greedy fun _ hu => by simpa using (List.mem_filter.1 hu).2⟩
  let Δ := Γ.ext _ fun i => (compute (lllList (B i))).Out (ans i)
  have reduced (p : Δ.ι) : p.2.1 = lll (B p.1) := sure_lllList _ (out_compute.1 p.2.2)
  have indep (p : Δ.ι) : Indep p.2.1 := reduced p ▸ (h p.1).indep_lll
  have cls (p : Δ.ι) : cls p.1 (latL p.2.1) := reduced p ▸ (h p.1).latL_lll ▸ c p.1
  have scales := poly_scaleList (Γ := Δ) V.dim.weaken .var indep
  refine (brisk_lllList V.dim hB h).compute.bind (.step_share scales fun scales => .bind (.mapA scales ?_)
    (.step_share ?_ fun list => (brisk_greedyText list).compute))
  · exact (V.le Ctx.Le.refl.ext⁺).brisk_cut Poly.var.weaken.weaken (fun p => indep p.1.1) (fun p => cls p.1.1)
      .var (fun p => pos_of_mem_scaleList (indep p.1.1) p.2.2) (hans.le Ctx.Le.refl.ext⁺)
  · have dim := V.dim
    clear V reduced indep cls scales hl
    exact .list_append (by poly) (poly_filter_spanZ (by poly) (by poly) (by poly [CutOut.list]))

end Variants

end

variable [Ties] (hn : PolyU Γ n) (hB : Poly Γ B) (h : ∀ i, Indep (B i)) (h₂ : ∀ i, 2 ≤ n i)
include hn hB h h₂

/-- P02 Theorem 4.5 (a): the running time of Algorithm 4.4. -/
theorem swift_cut [Ties.Fast] (hd : Poly Γ d) (pos : ∀ i, 0 < d i) (hans : SmallAns Γ ans) :
    Brisk Γ ans fun i => cut (B i) (d i) :=
  (variants_dil hn h₂).brisk_cut hB h (fun _ => trivial) hd pos hans

/-- P02 Theorem 4.5 (a): the sizes of the pairs in Algorithm 4.4. -/
theorem small_cut_pairs (hd : Poly Γ d) (pos : ∀ i, 0 < d i) :
    Small Γ (fun i => List (QVec (n i)) × ℚ) fun i q => (cut (B i) (d i)).Asked ⊤ q :=
  ((variants_dil hn h₂).small_cut_asked hB h (fun _ => trivial) hd pos).mono fun _ _ o => ⟨_, o⟩

/-- P02 Corollary 4.6: the sizes of the pairs, with Algorithm 4.4. -/
theorem small_scales_pairs : Small Γ (fun i => List (QVec (n i)) × ℚ) fun i q => (scales (B i)).Asked ⊤ q :=
  (variants_dil hn h₂).small_scales_asked hB h fun _ => trivial

/-- P02 Corollary 4.6: the running time, with Algorithm 4.4. -/
theorem swift_scales [Ties.Fast] (hans : SmallAns Γ ans) : Brisk Γ ans fun i => scales (B i) :=
  (variants_dil hn h₂).brisk_scales hB h (fun _ => trivial) hans

end QL.P02
