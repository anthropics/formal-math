/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Dense.Short
import QL.P01.Data.Input.Euclid
import QL.Text.Alg.Hosted.Shown
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Algo.Lattice.Given.Sizes
import QL.P01.Decode.Lattice.VJ
import QL.Poly.Tactic.Reuse.Keep

/-! # Terms and quotients of the canonical filtration (Section 13.3); approximate SIVP (Theorem B (b)) -/

public section

namespace QL

open Alg Euclid Matrix Module
open scoped ENNReal

/-- The calls are made in ring degree at most `n`, and lead to ranks at most `k + 1`. -/
@[expose] def Both.Within (n k : ℕ) : Both.Query → Prop := Sum.elim (FiltQuery.Within n (k + 1)) (DgsQuery.Within · n k)

/-- Section 13.3, "Terms and quotients", last item: `(k + 2) 2^(-⌈lg (2k + 4)⌉) ≤ 1/2`. -/
theorem mul_pow_reps_le (k : ℕ) : (k + 2 : ℕ) * (1 / 2 : ℝ≥0∞) ^ reps k ≤ 1 / 2 := by
  have le_pow : ((2 * k + 4 : ℕ) : ℝ≥0∞) ≤ 2 ^ reps k := by exact_mod_cast Nat.le_pow_clog one_lt_two _
  rw [one_div, ← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.div_le_iff (by positivity) (by finiteness),
    ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact le_trans (le_of_eq (by push_cast; ring)) le_pow

theorem reps_le (k : ℕ) : reps k ≤ k + 2 :=
  (Nat.clog_le_iff_le_pow one_lt_two).2 (by have := k.lt_two_pow_self; rw [pow_add]; omega)

variable {r : ℕ} {α β : Type}

/-- A pair of terms, as module lattices. -/
noncomputable abbrev Given.terms (q : Given r) (p : TermPair r) : SubGiven r × SubGiven r :=
  (q.onTerm p.1, q.onTerm p.2)

theorem Given.zip_term (q : Given r) (Y : List (Submodule ℤ (Fin r → ℤ))) :
    (Y.map q.onTerm).zip (Y.map q.onTerm).tail = (termPairs Y).map q.terms := by
  rw [← List.map_tail, List.zip_map]
  rfl

theorem out_formTerms {S : Interface} {ans : AllowedAnswers S} {q : Given r} {Y P} (o : (formTerms q Y).Out ans P) :
    P = (termPairs Y).map q.terms := by
  obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := o
  exact q.zip_term Y

section
variable {n k i : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {q : Given r}
  {b : Fin r → F} {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} {W : Submodule ℤ (Fin r → ℤ)} {p : TermPair r}
  {S : Interface} {f : SubGiven r × SubGiven r → Alg (trySig ⊞ S) (Option α)} {g : List α → Alg (trySig ⊞ S) (Option β)}

/-- `D` lists outputs of `f` on the pairs of terms. -/
abbrev TermOuts (ans : AllowedAnswers (trySig ⊞ S)) (q : Given r)
    (f : SubGiven r × SubGiven r → Alg (trySig ⊞ S) (Option α)) (D : List α) : Prop :=
  List.Forall₂ (fun p d => (f (q.terms p)).Out ans (some d)) (termPairs (filtrationOf q.G)) D

theorem termOuts_of {ans : AllowedAnswers (trySig ⊞ S)} {D}
    (o : (mapTry ((termPairs (filtrationOf q.G)).map q.terms) f).Out ans (some D)) : TermOuts ans q f D :=
  List.forall₂_map_left_iff.1 (out_mapTry o)

theorem out_first {ans : AllowedAnswers (trySig ⊞ S)} (h : ∀ x o, ans (.inl x) o → tryAns x o) {N Y}
    (o : (tryFiltration N ⟨n, r, q⟩).inl.Out ans (some Y)) : Y = filtrationOf q.G :=
  out_tryFiltration ((out_inl.1 o).mono h)

theorem out_overTerms {a : AllowedAnswers S} {y} (o : (overTerms n q f g).Out (tryAns.add a) (some y)) :
    ∃ D, TermOuts (tryAns.add a) q f D ∧ (g D).Out (tryAns.add a) (some y) := by
  obtain ⟨_, o₁, o⟩ := out_andThen.1 o
  obtain rfl := out_first (fun _ _ => id) o₁
  obtain ⟨_, formed, o⟩ := o
  obtain rfl := out_formTerms formed
  exact (out_andThen.1 o).imp fun _ => And.imp_left termOuts_of

/-- The calls are answered by `stop` and `h` in each part. -/
theorem subst_overTerms {S' : Interface} (stop : ∀ x, Alg S' (trySig.Answer x)) (h : ∀ x, Alg S' (S.Answer x)) :
    (overTerms n q f g).subst (either stop h) =
      andThen ((tryFiltration (reps (r / n)) ⟨n, r, q⟩).subst stop) fun Y => (formTerms q Y).bind fun P =>
        andThen (mapTry P fun p => (f p).subst (either stop h)) fun D => (g D).subst (either stop h) := by
  rw [overTerms, subst_andThen, subst_either_inl]
  exact congrArg _ (funext fun Y => congrArg (Alg.bind _) (funext fun P => by rw [subst_andThen, subst_mapTry]))

variable (hq : q.Realizes b Λ ζ)
include hq

theorem Given.Realizes.pt_projRows (v : Fin r → ℚ) :
    rationalPoint (fun i => latticePoint b (hnfOf W i)) (projRows q.G (hnfOf W) v) =
      (linearSpan (latOf b W)).starProjection (rationalPoint b v) := by
  rw [hq.starProjection_pt, RatLat.onto, ← mulVec_mulVec, mulVec_transpose, RatLat.dualRows, Matrix.mul_assoc,
    ← mulVec_mulVec]
  exact pt_vecMul (hnfOf W) _

variable (hΛ : IsModLat n k Λ ζ)
include hΛ

/-- Section 13.3, "Terms and quotients", first item: the terms `M_i`, `i ≥ 1`, are module lattices, of rank between `1`
and `k`. -/
theorem Given.Realizes.term_sub (hW : (filtrationOf q.G)[i]? = some W) (hi : 1 ≤ i) : ∃ k', 1 ≤ k' ∧ k' ≤ k ∧
    IsModLat n k' (term hΛ.isLat i) ζ ∧ (q.sub W).Realizes (fun j => latticePoint b (hnfOf W j)) (term hΛ.isLat i) ζ :=
      by
  obtain ⟨le_len, term_eq⟩ := latOf_term (hq.map_filtration hΛ.isLat) hW
  have submod := hΛ.isSubmod_term i
  have rk_pos : 0 < latticeRank (term hΛ.isLat i) :=
    Nat.zero_lt_of_lt ((degree hΛ.isLat).rk_strictMono ((degree hΛ.isLat).term_lt_term hi le_len))
  have rk_le : latticeRank (term hΛ.isLat i) ≤ n * k :=
    ((degree hΛ.isLat).rk_le_top _).trans_eq (hΛ.rk_eq.trans (mul_comm ..))
  exact ⟨_, Nat.div_pos (Nat.le_of_dvd rk_pos (hΛ.dvd_rk submod)) hΛ.pos, Nat.div_le_of_le_mul rk_le, hΛ.sub submod,
    term_eq ▸ hq.sub (term_eq ▸ fun _ => submod.apply_mem)⟩

/-- Section 13.3, "Terms and quotients", first item: the quotients `M / M_i`, `i < s`, are module lattices, of rank
between `1` and `k`; with the images and preimages of points. -/
theorem Given.Realizes.term_quot (hW : (filtrationOf q.G)[i]? = some W) (hi : i < (degree hΛ.isLat).len) :
    ∃ b', 1 ≤ k - finrank ℤ W / n ∧ IsModLat n (k - finrank ℤ W / n) (quotientLattice (term hΛ.isLat i) Λ) ζ ∧
      (q.quot W).Realizes b' (quotientLattice (term hΛ.isLat i) Λ) ζ ∧
      (∀ t, rationalPoint b' (quotCoords (Given.perp W) t) = (linearSpan (term hΛ.isLat i))ᗮ.starProjection
        (rationalPoint b t)) ∧
      ∀ x, (linearSpan (term hΛ.isLat i))ᗮ.starProjection
        (latticePoint b (quotLift (Given.perp W) x)) = latticePoint b' x := by
  obtain ⟨-, term_eq⟩ := latOf_term (hq.map_filtration hΛ.isLat) hW
  have submod : IsSubmod ζ (term hΛ.isLat i) Λ := hΛ.isSubmod_term i
  have rk_lt : latticeRank (term hΛ.isLat i) < k * n := ((degree hΛ.isLat).rk_strictMono
    (lt_top_iff_ne_top.2 ((degree hΛ.isLat).term_eq_top_iff.not.2 hi.not_ge))).trans_eq hΛ.rk_eq
  have module := hΛ.along submod ((degree hΛ.isLat).term i).2
  rw [← term_eq] at submod rk_lt module ⊢
  rw [hq.rk_latOf] at rk_lt module
  obtain ⟨b', realizes, image⟩ := hq.quot_pt submod
  refine ⟨b', Nat.sub_pos_of_lt ((Nat.div_lt_iff_lt_mul hΛ.pos).2 rk_lt), module, realizes, image, fun x => ?_⟩
  obtain ⟨_, hy, hx⟩ := realizes.latticePoint_mem x
  obtain ⟨y, -, rfl⟩ := hq.lat_eq.ge hy
  have image_int (y) : (linearSpan (latOf b W))ᗮ.starProjection (latticePoint b y) = latticePoint b'
    (hnfOf (Given.perp W) *ᵥ y) := by
    rw [← pt_intCast, ← image, ← pt_intCast, castVec_mulVec]
    rfl
  exact (image_int _).trans (congrArg _ (map_zSolve (f := (hnfOf _).mulVecLin) Module.Finite.fg_top
    ⟨y, trivial, realizes.latticePoint_injective ((image_int y).symm.trans hx)⟩))

theorem length_termPairs_le : ((termPairs (filtrationOf q.G)).length : ℝ≥0∞) ≤ k :=
  Nat.cast_le.2 ((length_termPairs (hq.map_filtration hΛ.isLat)).trans_le hΛ.len_le)

theorem termPair_quot (hp : (termPairs (filtrationOf q.G))[i]? = some p) : ∃ b', 1 ≤ k - finrank ℤ p.1 / n ∧
    IsModLat n (k - finrank ℤ p.1 / n) (quotientLattice (term hΛ.isLat i) Λ) ζ ∧
      (q.quot p.1).Realizes b' (quotientLattice (term hΛ.isLat i) Λ) ζ ∧
      (∀ t, rationalPoint b' (quotCoords (Given.perp p.1) t) = (linearSpan (term hΛ.isLat i))ᗮ.starProjection
        (rationalPoint b t)) ∧
      ∀ x, (linearSpan (term hΛ.isLat i))ᗮ.starProjection
        (latticePoint b (quotLift (Given.perp p.1) x)) = latticePoint b' x :=
  hq.term_quot hΛ (List.getElem?_zip_eq_some.1 hp).1 (hq.termPairs_spec (hq.map_filtration hΛ.isLat) hp).1

/-- Section 13.3, "Terms and quotients", second item, by (10.3): `nd_max(M_(i+1)) = α_(i+1)`, an even power of which is
rational, and `nd_min(M / M_i) = α_(i+1)`; for a pair of terms in coordinates. -/
theorem termPair_roles (hp : (termPairs (filtrationOf q.G))[i]? = some p) :
    determinantSmoothing (term hΛ.isLat (i + 1)) = stepNd hΛ.isLat (i + 1) ∧
      (1 ≤ p.rank ∧ stepNd hΛ.isLat (i + 1) ^ (2 * p.rank) = p.det q.G) ∧
      extendedMinNormalizedDet (quotientLattice (term hΛ.isLat i) Λ) = .ofReal (stepNd hΛ.isLat (i + 1)) :=
  have ⟨hi, _, _, rank_pos, pow_eq⟩ := hq.termPairs_spec (hq.map_filtration hΛ.isLat) hp
  ⟨ndMax_term _ i.succ_pos hi, ⟨rank_pos, pow_eq⟩, ndMin_along_term _ hi⟩

/-- Section 13.3, "Terms and quotients", third item: Corollary 13.2 applies to `M_(i+1)` and `λ = α_(i+1)`; its bounds
hold with `Φ_r/κ_r`. -/
theorem termPair_dense (hp : (termPairs (filtrationOf q.G))[i]? = some p) :
    ∃ k' ≤ k, DenseData n k' (q.sub p.2) (fun j => latticePoint b (hnfOf p.2 j)) (term hΛ.isLat (i + 1)) ζ
    p.rank (p.det q.G) (stepNd hΛ.isLat (i + 1)) ∧ determinantSmoothing (term hΛ.isLat (i + 1)) ≤
      stepNd hΛ.isLat (i + 1) ∧ Phi (finrank ℤ p.2) * stepNd hΛ.isLat (i + 1) / kappa (finrank ℤ p.2) ≤
        Phi r * stepNd hΛ.isLat (i + 1) / kappa r := by
  obtain ⟨ndMax_eq, ⟨rank_pos, pow_eq⟩, -⟩ := termPair_roles hq hΛ hp
  obtain ⟨k', one_le, le, module, realizes⟩ :=
    hq.term_sub hΛ (List.getElem?_tail ▸ (List.getElem?_zip_eq_some.1 hp).2) i.succ_pos
  refine ⟨k', le, ⟨realizes, module, one_le, rank_pos, stepNd_pos .., pow_eq⟩, ndMax_eq.le, ?_⟩
  rw [mul_div_right_comm, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (Phi_div_kappa_mono (rank_pos.trans (Nat.sub_le ..)) (finrank_le_dim _))
    (stepNd_pos ..).le

/-- The term `M_(i+1)` and the number `α_(i+1)` are an input of Corollary 13.2, of rank at most `k`. -/
theorem termPair_within (hp : (termPairs (filtrationOf q.G))[i]? = some p) :
    DenseQuery.Within n k ⟨⟨n⟩, _, q.sub p.2, ⟨p.rank⟩, p.det q.G⟩ :=
  have ⟨_, rank_le, data, bound, _⟩ := termPair_dense hq hΛ hp
  have ⟨valid, rank⟩ := data.validAt bound
  ⟨⟨_, valid⟩, le_rfl, rank.trans_le rank_le⟩

omit [FiniteDimensional ℝ F] in
theorem overTerms_asks (hk : 1 ≤ k) {a : AllowedAnswers S} {ok : S.Query → Prop}
    (hf : ∀ (i : ℕ) p, (termPairs (filtrationOf q.G))[i]? = some p →
      (f (q.terms p)).Asks (tryAns.add a) (Sum.elim (FiltQuery.Within n (k + 1)) ok))
    (hg : ∀ D, TermOuts (tryAns.add a) q f D → (g D).Asks (tryAns.add a) (Sum.elim (FiltQuery.Within n (k + 1)) ok)) :
    (overTerms n q f g).Asks (tryAns.add a) (Sum.elim (FiltQuery.Within n (k + 1)) ok) := by
  refine .andThen (.inl (tryFiltration_asks ((hq.valid hΛ).within hk k.le_succ))) fun Y o => ?_
  obtain rfl := out_first (fun _ _ => id) o
  refine .bind (.step_bind .pure) fun _ formed => ?_
  obtain rfl := out_formTerms formed
  exact .andThen (.mapTry (List.forall_mem_map.2 fun p hp => hf _ p (List.getElem?_of_mem hp).choose_spec))
    fun D o => hg D (termOuts_of o)

/-- Section 13.3, "Terms and quotients", last item: at most `k + 2` calls, each of which fails with probability at most
`2^(-⌈lg (2k + 4)⌉)`. -/
theorem overTerms_prob {L : Laws S} (hf : ∀ (i : ℕ) p, (termPairs (filtrationOf q.G))[i]? = some p →
      (f (q.terms p)).prob (tryLaws.add L) (· = none) ≤ (1 / 2) ^ reps k)
    (hg : ∀ D, TermOuts (tryLaws.add L).ans q f D → (g D).prob (tryLaws.add L) (· = none) ≤ (1 / 2) ^ reps k) :
    (overTerms n q f g).prob (tryLaws.add L) (· = none) ≤ 1 / 2 := by
  refine le_trans (prob_andThen (r := (1 / 2) ^ reps k) (r' := k * (1 / 2) ^ reps k + (1 / 2) ^ reps k)
    (prob_inl.trans_le ((hq.valid hΛ).div_eq ▸ tryFiltration_prob)) fun Y o => ?_)
    ((le_of_eq (by push_cast; ring)).trans (mul_pow_reps_le k))
  obtain rfl := out_first (fun _ _ ⟨_, h, h'⟩ => h.1 _ h') o
  change prob _ (andThen (mapTry (List.zip ..) f) g) _ ≤ _
  rw [q.zip_term]
  refine prob_andThen ((prob_mapTry (List.forall_mem_map.2 fun p hp =>
    hf _ p (List.getElem?_of_mem hp).choose_spec)).trans ?_) fun D o => hg D (termOuts_of o)
  grw [List.length_map, length_termPairs_le hq hΛ]

/-- The first call, and at most `k` calls for the pairs of terms; a round costs `c`. -/
theorem overTerms_wp {a : AllowedAnswers S} {T T' c x y : ℝ≥0∞}
    (hf : ∀ (i : ℕ) p, (termPairs (filtrationOf q.G))[i]? = some p →
      (f (q.terms p)).wp ((Laws.on (tryAns.add a)).fn (Sum.elim (fun _ => T) fun _ => T')) c 0 ≤ x)
    (hg : ∀ D, (D.length : ℝ≥0∞) ≤ k →
      (g D).wp ((Laws.on (tryAns.add a)).fn (Sum.elim (fun _ => T) fun _ => T')) c 0 ≤ y) :
    (overTerms n q f g).wp ((Laws.on (tryAns.add a)).fn (Sum.elim (fun _ => T) fun _ => T')) c 0 ≤
      reps k * (T + c) + c + (k * (x + c) + c + y) := by
  have few := length_termPairs_le hq hΛ
  refine (Spends.andThen (ans := tryAns.add a) (R := ⊤) ((Spends.of_cost ((wp_inl _).trans_le
    ((hq.valid hΛ).div_eq ▸ tryFiltration_wp (L := .on tryAns) (p := fun _ => T)))).imp fun _ o _ e => e ▸ o)
    fun Y o => (Spends.of_cost ?_).imp fun _ _ _ _ => trivial).cost
  obtain rfl := out_first (fun _ _ => id) o
  change wp _ _ (andThen (mapTry (List.zip ..) f) g) _ ≤ _
  rw [q.zip_term]
  exact (Spends.andThen (ans := tryAns.add a) (R := ⊤) (.mapTry (P := ⊤) (List.forall_mem_map.2 fun p hp =>
    (Spends.of_cost (hf _ p (List.getElem?_of_mem hp).choose_spec)).imp fun _ _ _ _ => trivial)
      (List.length_map q.terms ▸ few)) fun D each =>
    (Spends.of_cost (hg D (each.length_eq ▸ (List.length_map q.terms).symm ▸ few))).imp fun _ _ _ _ => trivial).cost

end

section
variable {Γ : Ctx} {r : Γ.ι → ℕ} {W : ∀ i, Submodule ℤ (Fin (r i) → ℤ)} {t : ∀ i, Fin (r i) → ℚ}

derive_poly unary reps

theorem Poly.quotCoords (hW : Poly Γ W) (ht : Poly Γ t) : Poly Γ fun i => quotCoords (W i) (t i) := by
  poly [QL.quotCoords]

theorem Poly.subGiven_mk {x : ∀ i, Given (finrank ℤ (W i))} (hW : Poly Γ W) (hx : Poly Γ x) :
    Poly Γ fun i => (⟨W i, x i⟩ : SubGiven (r i)) :=
  sigma_mk (τ := fun i (W : Submodule ℤ (Fin (r i) → ℤ)) => Given (finrank ℤ W)) hW hx

variable {q : ∀ i, Given (r i)} {p : ∀ i, TermPair (r i)} (hq : Poly Γ q)
include hq

/-- Section 13.3, "Terms and quotients", first item: the term `W` is computed in polynomial time. -/
theorem Poly.given_onTerm (hW : Poly Γ W) : Poly Γ fun i => (q i).onTerm (W i) := hW.subGiven_mk (hq.given_sub hW)

/-- The same for the quotient; the basis of `M^* ∩ W^⊥` is computed once. -/
theorem Poly.given_over (hW : Poly Γ W) : Poly Γ fun i => (q i).over (W i) :=
  hW.given_perp.share fun kernel => kernel.subGiven_mk (hq.weaken.given_dual.given_sub kernel).given_dual

/-- The number `α_i`, from the Gram matrices of the two terms. -/
theorem Poly.given_alpha (hp : Poly Γ fun i => (q i).terms (p i)) : Poly Γ fun i => ((p i).rank, (p i).det (q i).G) :=
  have det {W : ∀ i, Submodule ℤ (Fin (r i) → ℤ)} (hW : Poly Γ fun i => (q i).onTerm (W i)) :
      Poly Γ fun i => (QL.gramOf (q i).G (W i)).det := .det (.const 1) (Given.poly_G hW.sigma_snd)
  have pair : Poly Γ p := hp.fst.sigma_fst.mk hp.snd.sigma_fst
  (pair.pair_rank hq.given_rank).toPoly.mk ((det hp.snd).rat_div (det hp.fst))

theorem Poly.given_un_rank (h : Poly Γ fun i => (p i).rank) : PolyU Γ fun i => (p i).rank :=
  .of_le h hq.given_rank fun _ => (Nat.sub_le ..).trans (finrank_le_dim _)

variable {S : Interface} [InterfaceCode S] {ans : AllowedAnswers S} {β : Γ.ι → Type} [∀ i, Enc (β i)]

/-- The terms are formed once. -/
theorem Feas.formTerms {Y : ∀ i, List (Submodule ℤ (Fin (r i) → ℤ))} (hY : Poly Γ Y) :
    Feas Γ (fun _ => ans) fun i => formTerms (q i) (Y i) :=
  bind (step _ (hY.list_map (hq.weaken.given_onTerm .var))) (pure (Poly.var.list_zip Poly.var.list_tail))

omit hq in
/-- A member of the list that `formTerms` returns is a pair of terms. -/
theorem Feas.onTerms {S' : Interface} {ans' : AllowedAnswers S'} {Y : ∀ i, List (Submodule ℤ (Fin (r i) → ℤ))}
    {P : ∀ i, List (SubGiven (r i) × SubGiven (r i))} {x} {f : ∀ i, SubGiven (r i) × SubGiven (r i) → Alg S (β i)}
    (chain : ∀ i, Y i = filtrationOf (q i).G) (formed : ∀ i, (QL.formTerms (q i) (Y i)).Out ans' (P i))
    (member : ∀ i, x i ∈ P i) (hx : Poly Γ x)
    (hf : ∀ {p : ∀ i, TermPair (r i)}, (Poly Γ fun i => (q i).terms (p i)) →
      (∀ i, p i ∈ termPairs (filtrationOf (q i).G)) → Feas Γ (fun _ => ans) fun i => f i ((q i).terms (p i))) :
    Feas Γ (fun _ => ans) fun i => f i (x i) := by
  choose p pair e using fun i => List.mem_map.1 (out_formTerms (formed i) ▸ member i)
  obtain rfl : (fun i => (q i).terms (p i)) = x := funext e
  exact hf hx fun i => chain i ▸ pair i

end

/-! ## Approximate SIVP and successive minima, over the algorithms of Corollary 9.9 and Theorem B (d) -/

variable (n : ℕ) (q : Given r) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Linearly independent vectors `y_1, …, y_r` with `‖y_j‖ ≤ Φ_r nd_j(Λ) ≤ Φ_r λ_j(Λ)`. -/
@[expose] def IsSivp (b : Fin r → F) {Λ : Submodule ℤ F} (_h : IsDiscreteLattice Λ) (l : List (Fin r → ℤ)) : Prop :=
  l.length = r ∧ (LinearIndependent ℝ fun j : Fin l.length => latticePoint b l[j]) ∧ ∀ j : Fin l.length,
    ‖latticePoint b l[j]‖ ≤ Phi r * successiveNormalizedDet Λ (j + 1) ∧ Phi r * successiveNormalizedDet Λ
      (j + 1) ≤ Phi r * successiveMinimum Λ (j + 1)

private theorem sure_extend {S : Interface} {ans : AllowedAnswers S} {ls : List (List (Fin r → ℤ))} :
    (forEach ls [] fun l chosen =>
    Alg.step [13, 0, 2, 2] (extendBy chosen l)).Sure ans (· = ls.foldl extendBy []) :=
  .forEach (fun u chosen => chosen = u.foldl extendBy []) rfl (by rintro _ _ _ _ - rfl; exact .step (by simp))

/-- The vectors chosen for the first `i` terms. -/
private structure Chosen (b : Fin r → F) {Λ : Submodule ℤ F} (h : IsDiscreteLattice Λ) (i : ℕ) (c : List (Fin r → ℤ)) :
    Prop where
  indep : latticeRank (listLat b c) = c.length
  length : c.length = latticeRank (term h i)
  le : listLat b c ≤ term h i
  norm : ∀ j (hj : j < c.length), ‖latticePoint b c[j]‖ ≤ Phi r * successiveNormalizedDet Λ (j + 1)

/-- A full-rank set in `M_(i+1)` of norm at most `Φ_r α_(i+1)`. -/
private structure FullSet (b : Fin r → F) {Λ : Submodule ℤ F} (h : IsDiscreteLattice Λ) (i : ℕ) (l : List (Fin r → ℤ)) :
    Prop where
  rk_eq : latticeRank (listLat b l) = latticeRank (term h (i + 1))
  le : listLat b l ≤ term h (i + 1)
  norm : ∀ y ∈ l, ‖latticePoint b y‖ ≤ Phi r * stepNd h (i + 1)

section
variable {n q} {k : ℕ} {b : Fin r → F} {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} (hq : q.Realizes b Λ ζ)
include hq

/-- New vectors are appended; the list stays independent, and its span contains `l`. -/
private theorem extendBy_spec (l c : List (Fin r → ℤ)) (hc : latticeRank (listLat b c) = c.length) :
    ∃ u ⊆ l, extendBy c l = c ++ u ∧ latticeRank (listLat b (c ++ u)) = (c ++ u).length ∧
      ∀ y ∈ l, (fun i => (y i : ℚ)) ∈ ratSpan (c ++ u) := by
  induction l generalizing c with
  | nil => exact ⟨[], by simp, by simp [extendBy], (List.append_nil c).symm ▸ hc, by simp⟩
  | cons y l ih =>
    by_cases h : (fun i => (y i : ℚ)) ∈ ratSpan c
    · obtain ⟨u, subset, appended, indep, spans⟩ := ih c hc
      exact ⟨u, List.subset_cons_of_subset _ subset, by simpa [extendBy, h] using appended, indep,
        List.forall_mem_cons.2 ⟨Submodule.span_mono (by simp +contextual) h, spans⟩⟩
    · obtain ⟨u, subset, appended, indep, spans⟩ := ih (c ++ [y])
        (rk_listLat_le.antisymm (by simpa [hc] using rk_listLat_lt hq (v := c ++ [y]) (by simp) (by simp) h))
      rw [List.append_assoc] at appended indep spans
      exact ⟨y :: u, List.cons_subset_cons _ subset, by simpa [extendBy, h] using appended, indep,
        List.forall_mem_cons.2 ⟨Submodule.subset_span (by simp), spans⟩⟩

/-- Proof of Theorem B (b): the new vectors are the `y_j` with `rk M_i < j ≤ rk M_(i+1)`, for which
`α_(i+1) = nd_j(M)`. -/
private theorem Chosen.extend {h : IsDiscreteLattice Λ} {i : ℕ} {c l} (hc : Chosen b h i c) (hl : FullSet b h i l) :
    Chosen b h (i + 1) (extendBy c l) := by
  obtain ⟨u, subset, appended, indep, spans⟩ := extendBy_spec hq l c hc.indep
  have le : listLat b (c ++ u) ≤ term h (i + 1) := listLat_le.2 (List.forall_mem_append.2
    ⟨listLat_le.1 (hc.le.trans ((degree h).term_mono i.le_succ)), fun y hy => listLat_le.1 hl.le y (subset hy)⟩)
  have len : (c ++ u).length = latticeRank (term h (i + 1)) := by
    refine (indep ▸ (h.mono ((degree h).term _).2.le).rk_mono le).antisymm ?_
    rw [← indep, ← hl.rk_eq, (hq.isLat _).rk_eq_finrank_linearSpan, (hq.isLat _).rk_eq_finrank_linearSpan]
    exact Submodule.finrank_mono (Submodule.span_le.2 (listLat_le (X := (linearSpan _).restrictScalars ℤ).2
      fun y hy => (mem_ratSpan hq).1 (spans y hy)))
  refine appended ▸ ⟨indep, len, le, fun j hj => ?_⟩
  rw [List.getElem_append]
  split
  · exact hc.norm _ _
  · rw [ndj_eq_stepNd h (by have := hc.length; omega) (hj.trans_eq len)]
    exact hl.norm _ (subset (List.getElem_mem _))

variable (hΛ : IsModLat n k Λ ζ)
include hΛ

/-- Proof of Theorem B (b): the set `𝒴_(i+1)`, by Corollary 13.2 (a). -/
private theorem termVectors_out [denseTask.Method] {i : ℕ} {p : TermPair r}
    (h : (termPairs (filtrationOf q.G))[i]? = some p) {l}
    (o : (termVectors n (fun _ M => shortVectors n M) (q.terms p)).Out (tryAns.add ⊤) (some l)) :
    FullSet b hΛ.isLat i l := by
  obtain ⟨k', -, H, -, le⟩ := termPair_dense hq hΛ h
  obtain ⟨_, ⟨_, -, rfl⟩, _ | l, o, _, -, ⟨⟩⟩ := o
  obtain ⟨e, ind, norm⟩ := shortVectors_sure H _ (out_tries (out_inr.1 o)) l rfl
  have el : listLat b (l.map (· ᵥ* hnfOf p.2)) = listLat (fun j => latticePoint b (hnfOf p.2 j)) l := by
    rw [listLat, listLat, ← latOf_map_vecMul, Submodule.map_span]
    simp [Set.image, eq_comm]
  refine ⟨by rw [el, (rk_listLat_iff H.toRealizes).2 ind, e, H.rk_eq],
    el ▸ listLat_le.2 fun y _ => H.latticePoint_mem y,
    List.forall_mem_map.2 fun y hy => ?_⟩
  rw [← latPoint_vecMul]
  exact ((norm y hy).trans le).trans (div_le_self (mul_pos (Phi_pos r) H.pos).le (one_le_kappa r))

/-- Theorem B (b), the outputs, whatever the samples are. -/
theorem sivp_sure [denseTask.Method] : (sivp n q).Sure (tryAns.add ⊤) fun o => ∀ l ∈ o, IsSivp b hΛ.isLat l := by
  rintro _ o l rfl
  obtain ⟨ls, sets, _, chosen, ⟨⟩⟩ := out_overTerms o
  obtain rfl := sure_extend _ chosen
  obtain ⟨count, each⟩ := List.forall₂_iff_get.1 sets
  have so_far (i) (hi : i ≤ ls.length) : Chosen b hΛ.isLat i ((ls.take i).foldl extendBy []) := by
    induction i with
    | zero => exact ⟨Nat.le_zero.1 rk_listLat_le, (degree hΛ.isLat).rk_bot.symm, listLat_le.2 (by simp), by simp⟩
    | succ i ih =>
      rw [List.take_succ_eq_append_getElem hi, List.foldl_append]
      exact (ih (Nat.le_of_succ_le hi)).extend hq
        (termVectors_out hq hΛ (List.getElem?_eq_getElem (count ▸ hi)) (each i (count ▸ hi) hi))
  have all := so_far _ le_rfl
  rw [List.take_length, ← count, length_termPairs (hq.map_filtration hΛ.isLat)] at all
  have full := all.length
  rw [term, (degree hΛ.isLat).term_eq_top_iff.2 le_rfl, Sat.coe_top] at full
  exact ⟨full.trans hq.rk_eq, (rk_listLat_iff hq).1 all.indep, fun j => ⟨all.norm _ j.2,
    mul_le_mul_of_nonneg_left (ndj_le_lam hΛ.isLat j.1.succ_pos (full ▸ j.2)) (Phi_pos r).le⟩⟩

omit [FiniteDimensional ℝ F] in
private theorem sivpBy_asks (hk : 1 ≤ k) {S : Interface} {short : ShortAlg S} {a : AllowedAnswers S}
    {ok : S.Query → Prop} (h : ∀ (i : ℕ) p, (termPairs (filtrationOf q.G))[i]? = some p →
      (short _ (q.sub p.2) p.rank (p.det q.G)).Asks a ok) :
    (sivpBy n q short).Asks (tryAns.add a) (Sum.elim (FiltQuery.Within n (k + 1)) ok) := by
  refine overTerms_asks hq hΛ hk (fun i p hp => ?_) fun _ _ => .bind ?_ fun _ _ => .pure
  · exact .step_bind (.bind (.inr (h i p hp).tries) fun _ _ => .step)
  · exact .forEach ⊤ trivial (fun _ _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ => .step

theorem sivp_asks [denseTask.Method] (hk : 1 ≤ k) : (sivp n q).Asks (tryAns.add ⊤) (Both.Within n k) :=
  sivpBy_asks hq hΛ hk fun _ _ hp =>
    have ⟨_, rank_le, data, bound, _⟩ := termPair_dense hq hΛ hp
    (shortVectors_asks data bound).mono fun _ ⟨valid, degree, rank⟩ => ⟨valid, degree, rank.trans rank_le⟩

/-- Section 13.3, "Terms and quotients", last item, for part (b): the calls are made in ranks at most `k + 1`. -/
theorem sivp_ranks (hk : 1 ≤ k) : (sivpBy n q (callShort n)).Asks (tryAns.add shortAns)
    (Sum.elim (FiltQuery.Within n (k + 1)) (DenseQuery.Within n k)) :=
  sivpBy_asks hq hΛ hk fun _ _ hp => .ask (termPair_within hq hΛ hp)

/-- Theorem B (b), the probability of "failure". -/
theorem sivp_prob [denseTask.Method] : (sivp n q).prob (tryLaws.add dgsLaws) (· = none) ≤ 1 / 2 := by
  refine overTerms_prob hq hΛ (fun _ _ hp => ?_) fun _ _ => (prob_eq_zero ?_).trans_le zero_le
  · obtain ⟨_, -, data, bound, -⟩ := termPair_dense hq hΛ hp
    have few := prob_tries (N := reps k) (shortVectors_prob data bound)
    rw [termVectors, (hq.valid hΛ).div_eq]
    refine (wp_inr _).trans_le (le_trans (prob_mono (E := dgsLaws.fn 0) (t := tries ..) ?_) few)
    simp
  · rintro _ ⟨_, -, rfl⟩
    nofun

/-- Section 13.3, "Terms and quotients", last item, for part (b): one call to the algorithm of Corollary 9.9 (an
execution counts `T`) and at most `k` calls to that of Corollary 13.2 (a) (`T'`); each call is executed at most
`⌈lg (2k + 4)⌉` times. A round of a loop counts `c`. -/
theorem sivp_calls (T T' c : ℝ≥0∞) :
    (sivpBy n q (callShort n)).wp ((Laws.on (tryAns.add shortAns)).fn (Sum.elim (fun _ => T) fun _ => T')) c 0 ≤
      reps k * (T + k * T') + (k + 1) * (reps k + 3) * c := by
  refine (overTerms_wp hq hΛ (x := reps k * (T' + c) + c) (y := c + k * (c + 0))
    (fun _ p _ => (wp_inr _).trans_le ?_) fun _ le => ?_).trans_eq (by ring)
  · rw [(hq.valid hΛ).div_eq]
    exact wp_tries ((Laws.fn_le_const (x := 0) fun _ _ => le_rfl).trans_eq (add_zero _))
  · refine (wp_forEach_le (T := 0) (Laws.good ..) ⊤ trivial (fun _ _ _ _ _ _ _ _ => trivial)
      fun _ _ _ _ _ _ => le_rfl).trans ?_
    grw [le]

theorem sivp_wp (T : ℕ) : (sivpBy n q (callShort n)).wp ((Laws.on (tryAns.add shortAns)).fn fun _ => T) 1 0 ≤
    (5 * (k + 1) ^ 2 : ℕ) * (T + 1 : ℕ) := by
  refine (Sum.elim_lam_const_lam_const (T : ℝ≥0∞) ▸ sivp_calls hq hΛ T T 1).trans ?_
  norm_cast
  grw [reps_le k]
  ring_nf
  omega

end

/-- The algorithm of Theorem B (b) calls the algorithm of Corollary 13.2 (a). -/
theorem subst_sivp {S : Interface} (stop : ∀ x, Alg S (trySig.Answer x)) (dgs : ∀ x, Alg S (dgsSig.Answer x)) :
    (sivp n q).subst (either stop dgs) =
      (sivpBy n q (callShort n)).subst (either stop fun x : DenseQuery => x.short.subst dgs) := by
  simp only [sivp, sivpBy, subst_overTerms, termVectors, alpha, bind_eq, subst, subst_step, subst_either_inr,
    subst_tries, subst_forEach]
  rfl

@[poly] private theorem Poly.extendBy {Γ : Ctx} {r : Γ.ι → ℕ} {c l : ∀ i, List (Fin (r i) → ℤ)} (hc : Poly Γ c)
    (hl : Poly Γ l) : Poly Γ fun i => extendBy (c i) (l i) := by
  refine foldl_grow hl hc (by poly) fun i x y => ?_
  have := leafCount_append x [y]
  split <;> simp [QL.leafCount] at *
  omega

private theorem Feas.termVectors {Γ : Ctx} {r n : Γ.ι → ℕ} {q : ∀ i, Given (r i)} {p : ∀ i, TermPair (r i)}
    (hn : PolyU Γ n) (hq : Poly Γ q) (hp : Poly Γ fun i => (q i).terms (p i)) :
    Feas Γ (fun _ => tryAns.add shortAns) fun i => termVectors (n i) (QL.callShort (n i)) ((q i).terms (p i)) := by
  have term : Poly Γ fun i => (p i).2 := hp.snd.sigma_fst
  keep numbers := hq.given_alpha hp
  refine bind (inr (tries ?_ (callShort hn hp.snd.sigma_snd (hq.given_un_rank numbers.fst) numbers.snd))) (step _ ?_)
  all_goals poly

private theorem Feas.extend {Γ : Ctx} {r : Γ.ι → ℕ} {ls : ∀ i, List (List (Fin (r i) → ℤ))} {S : Interface}
    [InterfaceCode S] {ans : ∀ _, AllowedAnswers S} (h : Poly Γ ls) :
    Feas Γ ans fun i => Alg.forEach (ls i) [] fun l chosen => .step [13, 0, 2, 2] (extendBy chosen l) := by
  have chosen {r} (l c : List (Fin r → ℤ)) : (extendBy c l).Sublist (c ++ l) := by
    induction l generalizing c with
    | nil => simp [extendBy]
    | cons y l ih =>
      refine (ih _).trans ?_
      dsimp only
      split <;> simp
  refine forEach (fun _ u chosen => chosen = u.foldl extendBy []) (fun _ => rfl)
    (by rintro _ _ _ _ _ - rfl; exact .step (by simp)) (.of_le h.leafCount ?_) h .nil (by poly)
  rintro i _ ⟨u, v, e, rfl⟩
  have : u.foldl extendBy [] = extendBy [] u.flatten := List.foldl_flatten.symm
  grw [this, leafCount_le_of_sublist (chosen ..), List.nil_append, leafCount_flatten_le, e]
  exact leafCount_le_of_sublist (List.sublist_append_left ..)

theorem Feas.sivpBy {Γ : Ctx} {r n k : Γ.ι → ℕ} {q : ∀ i, Given (r i)} (hn : PolyU Γ n) (hq : Poly Γ q)
    (hv : ∀ i, (q i).Valid (n i) (k i)) :
    Feas Γ (fun _ => tryAns.add shortAns) fun i => sivpBy (n i) (q i) (QL.callShort (n i)) := by
  refine andThen (inl (tryFiltration (by poly) hn.toPoly hq fun i => (hv i).posDef))
    (bind (formTerms hq.weaken .var) (andThen (mapTry .var ?_) (bind (extend .var) (pure (.some .var)))))
  exact onTerms (fun x => out_first (fun _ _ => id) x.1.1.2.2) (·.1.2.2) (·.2.2) .var fun hp _ =>
    termVectors hn.weaken⁺ hq.weaken⁺ hp

end QL
