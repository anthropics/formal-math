/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Adjoint.Chains.Query
public import QL.Quantum.Uniform.Flat
public import QLStatement.P01.Text.Five.Group
import QL.P01.Pair.PolyReduced
import QL.Data.ZModule.Size
import QL.P01.Pair.Signs
import QL.P01.Adjoint.Chains.Chain

/-! # The output of the decomposition circuit (Corollary 36.5) -/

namespace QL.Pair

open Matrix
open scoped Pointwise

/-! ## The output -/

public section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℚ} {L N : Submodule ℤ (ι → ℚ)} {Ω : EndStr ι}
  {l : List (Matrix ι ι ℚ)} {o : List (Submodule ℤ (ι → ℚ))} (hP : IsPair S N L)
include hP

/-- These sublattices are orthogonal summands of `L` that lie in `N`. -/
theorem SplitOk.summands (h : SplitOk S L N Ω o) : SummandsOk S L N o := by
  obtain ⟨ps, mem, orth, rfl⟩ := h
  have b p (hp : p ∈ ps) := hP.levelTwo.summands.mapsTo (mem p hp).1.1
  exact ⟨List.forall_mem_map.2 fun p hp => (b p hp).1, List.forall_mem_map.2 fun p hp => (b p hp).2,
    List.pairwise_map.2 (orth.imp_of_mem fun hp _ => (act_le_perp hP.nested (mem _ hp).1.1).2)⟩

omit [DecidableEq ι] in
theorem SplitOk.ne_bot (h : SplitOk S L N Ω o) : ∀ P ∈ o, P ≠ ⊥ := by
  obtain ⟨ps, mem, -, rfl⟩ := h
  exact List.forall_mem_map.2 fun p hp => mt (act_eq_bot hP.nested).1 (mem p hp).2

/-- Proof of 36.5: the list has at most `r` entries, as these are nonzero, pairwise orthogonal projections. -/
theorem SplitOk.length_le (h : SplitOk S L N Ω o) : o.length ≤ Fintype.card ι := by
  obtain ⟨ps, mem, orth, rfl⟩ := h
  exact (List.length_map _).trans_le (length_le_card hP.nested (fun p hp => (mem p hp).imp_left And.left) orth)

/-- A list of lattices `p L` is complete if and only if the `p` are the atoms. -/
theorem splitAll_iff (hl : ∀ p ∈ l, p ∈ BBE S L N Ω) :
    SplitAll S L N Ω (l.map (act · L)) ↔ {p | p ∈ l} = atoms (BBE S L N Ω) := by
  rw [← hP.levelTwo.summands.injOn.image_eq_image_iff (s₁ := {p | p ∈ l}) (fun p hp => (hl p hp).1) fun _ h => h.1.1,
    Set.ext_iff]
  simp [SplitAll]

/-- If `Ω = ∅`, the `p L` for the atoms `p` are the indecomposable summands of `L` that lie in `N`. -/
theorem splitAll_nil : SplitAll S L N [] o ↔ SummandsAll S L N o := by
  have e : BBE S L N [] = BB S L N := Set.inter_eq_left.2 fun _ h => rr_nil.ge h.2.2
  refine forall_congr' fun P => iff_congr .rfl ⟨?_, fun ⟨h, hi, hN⟩ => ?_⟩
  · rintro ⟨p, hp, rfl⟩
    rw [e] at hp
    exact ⟨(hP.levelTwo.summands.mapsTo hp.1).1, (hP.levelTwo.atoms _ hp.1).1 hp,
      (hP.levelTwo.summands.mapsTo hp.1).2⟩
  · obtain ⟨p, hp, rfl⟩ := hP.levelTwo.summands.surjOn (a := P) ⟨h, hN⟩
    exact ⟨p, e ▸ (hP.levelTwo.atoms _ hp).2 hi, rfl⟩

omit hP [Fintype ι] in
private theorem half (p : Matrix ι ι ℚ) : (1 / 2 : ℚ) • (1 - (1 - 2 • p)) = p := by
  rw [sub_sub_cancel, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; simp

variable (hΩ : Ω.Single) (hl : AllIn l (OrthQ S L Ω ((2 : ℤ) • rr L N Ω)))
include hΩ hl

/-- Proof of 36.5: the `q_a` lie in `𝔅_Ω(L, N)`, by 35.3 (e). -/
private theorem half_mem : ∀ q ∈ l.map fun h => (1 / 2 : ℚ) • (1 - h), q ∈ BBE S L N Ω :=
  List.forall_mem_map.2 fun h hh => by
    obtain ⟨p, hp, rfl⟩ := (boolean_BBE hP hΩ).1.surjOn (hl h hh)
    exact (half p).symm ▸ hp

/-- Proof of 36.5: the list consists of nonzero elements of `𝔅_Ω(L, N)`, … -/
theorem mem_splitProj : ∀ p ∈ splitProj l, p ∈ BBE S L N Ω ∧ p ≠ 0 :=
  ((idems_BBE hP).foldl_splitBy (half_mem hP hΩ hl)).1

/-- … which are pairwise orthogonal. -/
theorem pairwise_splitProj : (splitProj l).Pairwise fun p p' => p * p' = 0 :=
  ((idems_BBE hP).foldl_splitBy (half_mem hP hΩ hl)).2

private theorem orth_splitProj : (splitProj l).Pairwise fun p p' => p * p' = 0 ∧ p' * p = 0 :=
  have mem := mem_splitProj hP hΩ hl
  (pairwise_splitProj hP hΩ hl).imp_of_mem fun hp hq h =>
    ⟨h, ((idems_BBE hP).comm (mem _ hq).1 (mem _ hp).1).eq.trans h⟩

/-- Proof of 36.5: if the `h_a` generate `O(L; 2𝔯)`, then the `q_a` generate `𝔅_Ω(L, N)`, because products in `O(L; 2𝔯)`
correspond to symmetric differences. -/
private theorem obtainedFrom_of_generates (gen : Generates l (OrthQ S L Ω ((2 : ℤ) • rr L N Ω))) :
    ∀ p ∈ BBE S L N Ω, ObtainedFrom (l.map fun h => (1 / 2 : ℚ) • (1 - h)) p := fun p hp => by
  obtain ⟨-, _, algebra⟩ := hP.levelTwo.boolean
  have mem {x} (hx : ObtainedFrom (l.map fun h => (1 / 2 : ℚ) • (1 - h)) x) : x ∈ BB S L N :=
    (hx.mem (idems_BBE hP) (half_mem hP hΩ hl)).1
  have key (g : GL ι ℚ) (hg : g ∈ Subgroup.closure {h : GL ι ℚ | h.1 ∈ l}) :
      ∃ x, ObtainedFrom (l.map fun h => (1 / 2 : ℚ) • (1 - h)) x ∧ g.1 = 1 - 2 • x := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      refine ⟨_, .of (List.mem_map.2 ⟨_, hg, rfl⟩), ?_⟩
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; simp
    | one => exact ⟨0, .zero, by simp⟩
    | mul g g' hg hg' h h' =>
      obtain ⟨x, hx, e⟩ := h
      obtain ⟨y, hy, e'⟩ := h'
      obtain ⟨-, difference, product⟩ := algebra ⟨x, mem hx⟩ ⟨y, mem hy⟩
      exact ⟨_, hx.symmDiff hy, by rw [Units.val_mul, e, e', product, difference]⟩
    | inv g hg h =>
      obtain ⟨x, hx, e⟩ := h
      refine ⟨x, hx, Units.inv_eq_of_mul_eq_one_right ?_⟩
      rw [e, one_sub_mul_self (mem hx).1]
  obtain ⟨g, hg, e⟩ := (boolean_BBE hP hΩ).1.mapsTo hp
  obtain ⟨x, hx, e'⟩ := key g (gen.ge hg)
  rwa [← half p, ← show g.1 = 1 - 2 • p from e, e', half]

/-- Proof of 36.5: in this case the list consists of the atoms, as it generates the same Boolean algebra as the `q_a`
(`sum_foldl_splitBy`). -/
theorem splitProj_eq_atoms (gen : Generates l (OrthQ S L Ω ((2 : ℤ) • rr L N Ω))) :
    {p | p ∈ splitProj l} = atoms (BBE S L N Ω) :=
  (idems_BBE hP).foldl_splitBy_eq_atoms (half_mem hP hΩ hl) (obtainedFrom_of_generates hP hΩ hl gen)

omit hP hΩ hl in
/-- The rounds of Construction 36.4 split the list by one `q_a` after the other. -/
theorem snd_foldl_splitRound : (l.foldl splitRound (0, [])).2 = splitProj l := by
  rw [splitProj, halves, List.foldl_map]
  exact (List.foldl_hom Prod.snd fun _ _ => rfl).symm

variable (S L N Ω) in
/-- The states after some rounds for elements of `O(L; 2𝔯)`. -/
@[expose] def SplitState (s : Matrix ι ι ℚ × List (Matrix ι ι ℚ)) : Prop :=
  ∃ u, AllIn u (OrthQ S L Ω ((2 : ℤ) • rr L N Ω)) ∧ s = u.foldl splitRound (0, [])

omit hl in
/-- They consist of members of `𝔅_Ω(L, N)`, and the list has at most `r` entries. -/
theorem SplitState.mem {s} (hs : SplitState S L N Ω s) :
    s.1 ∈ BBE S L N Ω ∧ s.2.length ≤ Fintype.card ι ∧ ∀ p ∈ s.2, p ∈ BBE S L N Ω := by
  obtain ⟨u, inside, rfl⟩ := hs
  have mem := mem_splitProj hP hΩ inside
  rw [snd_foldl_splitRound]
  refine ⟨?_, length_le_card hP.nested (fun p hp => (mem p hp).imp_left And.left) (pairwise_splitProj hP hΩ inside),
    fun p hp => (mem p hp).1⟩
  exact List.foldlRecOn (motive := fun s : _ × _ => s.1 ∈ BBE S L N Ω) u _ (idems_BBE hP).zero fun _ _ h hh =>
    half_mem hP hΩ inside _ (List.mem_map_of_mem hh)

variable [Enumeration ι] [Enc ι]

theorem splitOk_splitOut : SplitOk S L N Ω (splitOut L l) := by
  have mem := mem_splitProj hP hΩ hl
  obtain ⟨ps, e, pm⟩ :=
    List.perm_comp_forall₂ (List.perm_insertionSort (fun P P' => (enc P).prefixCode ≤ (enc P').prefixCode)
    ((splitProj l).map (act · L))) (List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun _ _ => rfl) :
      List.Forall₂ (fun P p => P = act p L) _ (splitProj l))
  refine ⟨ps, fun p hp => mem p (pm.subset hp), ?_, ?_⟩
  · exact (orth_splitProj hP hΩ hl).perm pm.symm And.symm |>.imp And.left
  · exact List.forall₂_eq_eq_eq ▸ List.forall₂_map_right_iff.2 e

theorem splitAll_splitOut (gen : Generates l (OrthQ S L Ω ((2 : ℤ) • rr L N Ω))) : SplitAll S L N Ω (splitOut L l) :=
  fun P => by
  rw [← splitProj_eq_atoms hP hΩ hl gen, splitOut, sortedImages, List.mem_insertionSort, List.mem_map]
  rfl

omit hl in
/-- Corollary 36.5, the output, for any distribution of the lists that `𝒢` returns. -/
theorem splitting_spec {𝒢 : PMF (List (Matrix ι ι ℚ))}
    (ok : ∀ l ∈ 𝒢.support, AllIn l (OrthQ S L Ω ((2 : ℤ) • rr L N Ω)))
    (good : 3 / 4 ≤ 𝒢.prob {l | Generates l (OrthQ S L Ω ((2 : ℤ) • rr L N Ω))}) : Splits S L N Ω (splitting L 𝒢) := by
  refine ⟨fun o ho => ?_, good.trans ?_, fun e o => by subst e; exact splitAll_nil hP⟩
  · obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    exact ⟨splitOk_splitOut hP hΩ (ok l hl), (splitOk_splitOut hP hΩ (ok l hl)).summands hP⟩
  · rw [splitting, PMF.pr_map]
    exact ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (PMF.toOuterMeasure_mono _ fun l h => splitAll_splitOut hP hΩ (ok l h.2) h.1)

end

/-! ## Sizes and time -/

section
variable {ι : Type} [Fintype ι] {S p : Matrix ι ι ℚ} {L N : Submodule ℤ (ι → ℚ)}
  [DecidableEq ι] [Enumeration ι] [Enc ι] {a : ℕ}

/-- The denominators of a projection come from the lattice (`d ℤ^ι ⊆ L ⊆ d⁻¹ ℤ^ι`, so `d² p` is integral), its absolute
values from `‖p e_k‖ ≤ ‖e_k‖` for the basis `(e_k)` to which the matrices refer; this is the given basis of `L` if the
input is its Gram matrix. -/
private theorem ht_of_mem_BB (hP : IsPair S N L) (near : ZNear a L (integerVectors ι)) (hp : p ∈ BB S L N) :
    Ht (2 * a + 5 * leafCount S) p := by
  have contracts (k) : quad S (p *ᵥ Pi.single k 1) ≤ quad S (Pi.single k 1) := quad_mulVec_le_of_mem_BB hP.posDef hp _
  refine (near.ht_of_maps (S := S) near (fun x hx => hP.le (hp.2.2 x hx)) hP.posDef fun k => ?_).mono (by omega)
  simpa [quad_apply] using contracts k

/-- A summand is `p L` for a projection `p`, and multiples of the columns of `p` span its space. -/
public theorem IsSummand.zht {P : Submodule ℤ (ι → ℚ)} (summand : S.bilin.IsSummand P L) (hP : IsPair S N L)
    (le_N : P ≤ N) (near : ZNear a L (integerVectors ι)) : ZHt (3 * a + 5 * leafCount S) P := by
  obtain ⟨p, hp, rfl⟩ := hP.levelTwo.summands.surjOn ⟨summand, le_N⟩
  have height := ht_of_mem_BB hP near hp
  have le : act p L ≤ L := act_le_iff.2 fun y hy => hP.le (hp.2.2 y hy)
  have fg : (act p L).FG := hP.latL.fg.of_le le
  obtain ⟨d, pos, d_le, outOf, into⟩ := near
  refine ⟨fg, ?_, Set.range fun k => d • p.col k, ?_, ?_, ?_⟩
  · refine (Nat.le_of_dvd pos (zDen_dvd fg fun x hx j => ?_)).trans
      (d_le.trans (Nat.pow_le_pow_right two_pos (by omega)))
    exact (outOf x (le hx) _).imp fun _ e => (nsmul_eq_mul ..).symm.trans e
  · rintro _ ⟨k, rfl⟩
    exact ⟨_, into _ (single_mem_integerVectors k), by simp [-nsmul_eq_mul]⟩
  · rintro _ ⟨y, -, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨fun k => y k / d, funext fun j => ?_⟩
    simp [mulVec, dotProduct, ← mul_assoc, pos.ne', mul_comm (y _)]
  · rintro _ ⟨k, rfl⟩ j
    change |(d • p.col k) _| ≤ _
    rw [Pi.smul_apply, nsmul_eq_mul, abs_mul, Nat.abs_cast,
      show 3 * a + 5 * leafCount S = a + (2 * a + 5 * leafCount S) by ring, pow_add]
    exact mul_le_mul (mod_cast d_le) (height.abs_le ..) (abs_nonneg _) (by positivity)

end

public section
variable {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)]
  [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] {S : ∀ i, Matrix (ι i) (ι i) ℚ} {L N : ∀ i, Submodule ℤ (ι i → ℚ)}
  {Ω : ∀ i, EndStr (ι i)} {l : ∀ i, List (Matrix (ι i) (ι i) ℚ)}

omit [∀ i, Enc.Injective (ι i)] in
/-- Proof of 36.5, last sentence: the matrices of the `p ∈ 𝔅(L, N)` have polynomially many bits. -/
theorem small_BB (hS : Poly Γ S) (hL : PBd Γ fun i => leafCount (L i)) (hP : ∀ i, IsPair (S i) (N i) (L i)) :
    Small Γ (fun i => Matrix (ι i) (ι i) ℚ) fun i p => p ∈ BB (S i) (L i) (N i) := by
  have lat i := (hP i).latL
  have height i {p} := ht_of_mem_BB (p := p) (hP i) (near_std (L i))
  exact (Small.like hS (.rat (by poly) (by poly))).mono fun i _ h j k =>
    ⟨(height i h).den_le j k, (height i h).abs_le j k⟩

/-- So have the summands `p L`. -/
theorem small_summand (hS : Poly Γ S) (hL : PBd Γ fun i => leafCount (L i)) (hP : ∀ i, IsPair (S i) (N i) (L i)) :
    Small Γ (fun i => Submodule ℤ (ι i → ℚ)) fun i P => (S i).bilin.IsSummand P (L i) ∧ P ≤ N i := by
  have lat i := (hP i).latL
  have zero := Poly.pi_zero hS.enum_of_matrix (.const (0 : ℚ))
  exact (Small.subgroup zero (.qdim zero) (by poly) (by poly)).mono fun i _ h =>
    IsSummand.zht h.1 (hP i) h.2 (near_std (L i))

theorem small_splitOk (hS : Poly Γ S) (hL : PBd Γ fun i => leafCount (L i)) (hP : ∀ i, IsPair (S i) (N i) (L i)) :
    Small Γ (fun i => List (Submodule ℤ (ι i → ℚ))) fun i => SplitOk (S i) (L i) (N i) (Ω i) :=
  ((small_summand hS hL hP).list hS.enum_of_matrix.card_bd).mono fun i _ h =>
    ⟨h.length_le (hP i), fun P mem => ⟨(h.summands (hP i)).summand P mem, (h.summands (hP i)).le P mem⟩⟩

/-- The projection `q = (1 - h) / 2` lies in `𝔅(L, N)`, which bounds its length. -/
private theorem poly_half {h : ∀ i, Matrix (ι i) (ι i) ℚ} (hS : Poly Γ S) (hL : PBd Γ fun i => leafCount (L i))
    (hh : Poly Γ h) (hP : ∀ i, IsPair (S i) (N i) (L i)) (hΩ : ∀ i, (Ω i).Single)
    (ok : ∀ i, AllIn [h i] (OrthQ (S i) (L i) (Ω i) ((2 : ℤ) • rr (L i) (N i) (Ω i)))) :
    Poly Γ fun i => (1 / 2 : ℚ) • (1 - h i) := by
  have isometry i : IsIsometry (S i) (L i) (S i) (L i) (h i) := by
    obtain ⟨g, hg, same⟩ := ok i _ List.mem_cons_self
    exact same ▸ hg.1.1
  have short := hh.resize_small (small_isometry hS (hP · |>.posDef) hL (hP · |>.latL)) isometry
  have half := (((Poly.const 1).matrix_one hS.enum_of_matrix).matrix_sub short).matrix_smul (c := fun _ => (1 / 2 : ℚ))
    ((Poly.const _).rat_mul .var)
  exact half.resize_small (small_BB hS hL hP) fun i => (half_mem (hP i) (hΩ i) (ok i) _ List.mem_cons_self).1

/-- The `q_a = (1 - h_a) / 2`. -/
theorem poly_halves (hS : Poly Γ S) (hL : Poly Γ L) (hl : Poly Γ l) (hP : ∀ i, IsPair (S i) (N i) (L i))
    (hΩ : ∀ i, (Ω i).Single) (ok : ∀ i, AllIn (l i) (OrthQ (S i) (L i) (Ω i) ((2 : ℤ) • rr (L i) (N i) (Ω i)))) :
    Poly Γ fun i => halves (l i) :=
  hl.list_map (poly_half hS.weaken hL.leafCount.weaken .var (fun _ => hP _) (fun _ => hΩ _) fun p =>
    List.forall_mem_singleton.2 (ok _ _ p.2.2))

/-- The lists of projections, for each `a` in turn, from the `q_a`. -/
theorem poly_scanl_splitBy (hS : Poly Γ S) (hL : Poly Γ L) (given : Poly Γ fun i => halves (l i))
    (hP : ∀ i, IsPair (S i) (N i) (L i)) (hΩ : ∀ i, (Ω i).Single)
    (ok : ∀ i, AllIn (l i) (OrthQ (S i) (L i) (Ω i) ((2 : ℤ) • rr (L i) (N i) (Ω i)))) :
    Poly Γ fun i => (halves (l i)).scanl splitBy [] :=
  poly_scanl_splitBy_of (.const 1) hS.enum_of_matrix given (fun i => idems_BBE (hP i))
    (fun i => half_mem (hP i) (hΩ i) (ok i)) ((small_BB hS hL.leafCount hP).mono fun _ _ h => h.1)
    (PBd.length given) hS.enum_of_matrix.card_bd
    fun i => ncard_atoms_le (hP i).nested (idems_BBE (hP i)) Set.inter_subset_left

/-- The sorted list of the sublattices, from the projections and the given basis `b` of `L`. -/
theorem poly_splitOut (hS : Poly Γ S) (hL : PBd Γ fun i => leafCount (L i)) {r : Γ.ι → ℕ} {b : ∀ i, Fin (r i) → ι i → ℚ}
    (hb : Poly Γ b) (basis : ∀ i, IsBasis (b i) (L i) ℚ) (given : Poly Γ fun i => splitProj (l i))
    (hP : ∀ i, IsPair (S i) (N i) (L i)) (hΩ : ∀ i, (Ω i).Single)
    (ok : ∀ i, AllIn (l i) (OrthQ (S i) (L i) (Ω i) ((2 : ℤ) • rr (L i) (N i) (Ω i)))) :
    Poly Γ fun i => splitOut (L i) (l i) :=
  have projection : Poly (Γ.ext _ fun i p => p ∈ splitProj (l i)) fun p => p.2.1 :=
    Poly.var.resize_small (small_BB hS hL hP).weaken fun p => (mem_splitProj (hP _) (hΩ _) (ok _) _ p.2.2).1.1
  have short := given.resize_small ((small_BB hS hL hP).list hS.enum_of_matrix.card_bd) fun i =>
    ⟨by simpa [splitOut, sortedImages] using (splitOk_splitOut (hP i) (hΩ i) (ok i)).length_le (hP i),
      fun p mem => (mem_splitProj (hP i) (hΩ i) (ok i) p mem).1.1⟩
  have generators : Poly (Γ.ext _ fun i p => p ∈ splitProj (l i)) fun p k => p.2.1 *ᵥ b p.1 k :=
    .lam hb.enum_of_fun.weaken (.mulVec (.const 1) projection.weaken (hb.weaken.weaken.app .var))
  have spanned : Poly (Γ.ext _ fun i p => p ∈ splitProj (l i)) fun p => act p.2.1 (L p.1) :=
    (Poly.zspan_range (.pi_zero hS.enum_of_matrix.weaken (.const 0)) generators).congr fun p => by
      rw [← (basis _).spannedLattice_eq, spannedLattice, act, Submodule.map_span, ← Set.range_comp]; rfl
  have images := short.list_map spanned
  (images.list_insertionSort (by poly [Poly.bits_le])).resize_small
    (small_splitOk hS hL hP) fun i => splitOk_splitOut (hP i) (hΩ i) (ok i)

variable (hS : Poly Γ S) (hL : PBd Γ fun i => leafCount (L i)) (hP : ∀ i, IsPair (S i) (N i) (L i))
  (hΩ : ∀ i, (Ω i).Single)
include hS hL hP hΩ

omit [∀ i, Enc.Injective (ι i)] in
/-- Proof of 36.5, last sentence: the states of the rounds have polynomially many bits. -/
theorem small_splitState : Small Γ _ fun i => SplitState (S i) (L i) (N i) (Ω i) :=
  ((small_BB hS hL hP).prod ((small_BB hS hL hP).list hS.enum_of_matrix.card_bd)).mono fun i _ h =>
    have ⟨last, few, mem⟩ := h.mem (hP i) (hΩ i)
    ⟨last.1, few, fun p hp => (mem p hp).1⟩

variable {s : ∀ i, Matrix (ι i) (ι i) ℚ × List (Matrix (ι i) (ι i) ℚ)} (hs : Poly Γ s)
  (state : ∀ i, SplitState (S i) (L i) (N i) (Ω i) (s i))
include hs state

/-- One round of Construction 36.4. -/
theorem poly_splitRound {h : ∀ i, Matrix (ι i) (ι i) ℚ} (hh : Poly Γ h)
    (ok : ∀ i, AllIn [h i] (OrthQ (S i) (L i) (Ω i) ((2 : ℤ) • rr (L i) (N i) (Ω i)))) :
    Poly Γ fun i => splitRound (s i) (h i) := by
  have mem i := (state i).mem (hP i) (hΩ i)
  have small := (small_BB hS hL hP).mono (P' := fun i p => p ∈ BBE (S i) (L i) (N i) (Ω i)) fun _ _ h => h.1
  have list := hs.snd.resize_small (small.list hS.enum_of_matrix.card_bd) fun i => (mem i).2
  refine (poly_half hS hL hh hP hΩ ok).share fun half => half.mk ?_
  exact poly_splitBy (.const 1) hS.enum_of_matrix.weaken list.weaken (fun p => idems_BBE (hP p.1))
    (fun p => (mem p.1).2.2) small.weaken (hS.enum_of_matrix.card_bd.weaken.of_le fun p => (mem p.1).2.1) half
    fun p => half_mem (hP _) (hΩ _) (ok _) _ List.mem_cons_self

/-- The output of Construction 36.4, from the state after the last round. -/
theorem poly_splitResult {r : Γ.ι → ℕ} {b : ∀ i, Fin (r i) → ι i → ℚ} (hb : Poly Γ b)
    (basis : ∀ i, IsBasis (b i) (L i) ℚ) : Poly Γ fun i => (sortedImages (L i) (s i).2).map hermiteBasis := by
  choose u inside same using state
  have projections i : (s i).2 = splitProj (u i) := same i ▸ snd_foldl_splitRound
  exact ((poly_splitOut hS hL hb basis (hs.snd.congr projections) hP hΩ inside).list_map Poly.var.zgen_list).congr
    fun i => by rw [projections]; rfl

end

end QL.Pair
