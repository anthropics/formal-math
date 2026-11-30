/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.MP13.Fine
public import QL.Algo.Lattice.Basis.ListsPoly
public import QL.Algo.Lattice.Data.Size
import QL.Poly.Tactic.Reuse.Keep
import QL.Algo.Lattice.Rat.Reduce
import QL.Data.ZModule.Vectors

/-! # [MP13] Theorem 3.8: the procedures take polynomial time -/

public section

namespace QL.MP13

open P02 Alg Draw Common Matrix

/-! ## The computations -/

section Poly

variable {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {n k : Γ.ι → ℕ} {r e : Γ.ι → ℚ}

derive_poly allSome

/-- The matrix `B` gives the shape. -/
theorem poly_ofCols_resized {B : ∀ i, QMat (n i)} {l : ∀ i, List (QVec (n i))} (hn : PolyU Γ n) (hB : Poly Γ B)
    (hl : Poly Γ l) : Poly Γ fun i => ofCols (l i) := by
  refine .resize_shape (poly_ofCols (.fin hn) hl) hB (.of_le (hl.leafCount.add (.const (leafCount (0 : ℚ)))) fun _ _ =>
    id)
    fun i j k => ?_
  rw [ofCols, transpose_apply, of_apply, padRows, List.getD_eq_getElem?_getD]
  cases e : (l i)[k.1]?
  exacts [le_add_self, le_add_right ((leafCount_apply_le _ j).trans (leafCount_le_of_mem (List.mem_of_getElem? e)))]

derive_poly unitSq given unary n, (Indep (cols B))

@[poly] theorem independent.poly {l : ∀ i, List (QVec (n i))} (hn : PolyU Γ n) (hl : Poly Γ l) :
    Poly Γ fun i => independent (l i) := by
  have picked := poly_pickBasis_list hl
  poly [independent]

/-- The new basis is computed once. -/
private theorem poly_halved {S S' : ∀ i, List (QVec (n i))} (hG : Poly Γ fun i => gsMaxSq (S i)) (hS' : Poly Γ S')
    (indep' : ∀ i, Indep (S' i)) : Poly Γ fun i => (if gsMaxSq (S' i) ≤ gsMaxSq (S i) / 4 then .inl (S' i)
      else .inr none : List (QVec (n i)) ⊕ Option (Sample (n i))) := by
  poly

theorem feas_reduce {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {B : ∀ i, QMat (n i)} (hn : PolyU Γ n) (hB : Poly Γ B) (iB : ∀ i, Indep (cols (B i))) :
    Feas Γ ans fun i => reduce (B i) := by
  have columns := poly_cols_sq hB
  let Δ := Γ.ext _ fun i => (lllText (gramL (cols (B i)))).Out (ans i)
  have output (p : Δ.ι) : P02.combine (cols (B p.1)) p.2.1 = lll (cols (B p.1)) := by
    rw [sure_lllText (iB _).posDef _ p.2.2, lll_eq]
  have vectors : Poly Δ fun p => P02.combine (cols (B p.1)) p.2.1 :=
    (poly_combine hn.weaken columns.weaken .var).resize_small
      (small_reduced hn.bd columns.leafCount columns.leafCount).weaken fun p =>
        have ⟨indep, same, _, red, le⟩ := (iB p.1).lll
        output p ▸ ⟨indep, red.size, same.le, le⟩
  exact .bind (feas_lllText (poly_gramL columns) fun i => (iB i).posDef)
    (.step _ (poly_ofCols_resized hn.weaken hB.weaken vectors))

derive_poly omegaSq

theorem sumUpTo_eq {n : ℕ} (R : ℚ) (l : List (Sample n)) :
    ∃ u : List (Sample n), u.Sublist l ∧ sumUpTo R l = ((u.map (·.1)).sum, (u.map (·.2)).sum) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], .refl _, rfl⟩
  | append_singleton l x ih =>
    obtain ⟨u, hu, e⟩ := ih
    rw [sumUpTo, List.foldl_append, ← sumUpTo, e, List.foldl_cons, List.foldl_nil]
    split
    exacts [⟨u ++ [x], hu.append (.refl _), by simp⟩, ⟨u, hu.trans (List.sublist_append_left ..), rfl⟩]

@[poly] theorem poly_sumUpTo {l : ∀ i, List (Sample (n i))} (hn : PolyU Γ n) (hr : Poly Γ r) (hl : Poly Γ l) :
    Poly Γ fun i => sumUpTo (r i) (l i) := by
  poly [sumUpTo]
  refine ((Small.sublist hl).image (f := fun _ u => ((u.map (·.1)).sum, (u.map (·.2)).sum)) (by poly)).mono ?_
  rintro i _ ⟨u, v, e, rfl⟩
  obtain ⟨w, hw, e'⟩ := sumUpTo_eq (r i) u
  exact ⟨w, hw.trans (e ▸ List.sublist_append_left ..), e'⟩

derive_poly subsetSum normal

variable {P : Γ.ι → Par}

@[poly] theorem polyU_M (hm : PolyU Γ fun i => (P i).m) (hT : PolyU Γ fun i => (P i).T) :
    PolyU Γ fun i => (P i).M := hT.un_mul hm

/-- The coordinates of each sample are computed once. -/
@[poly] theorem Par.lift.poly {B : ∀ i, QMat (P i).n} {l r} (hB : Poly Γ B) (hl : Poly Γ l) (hr : Poly Γ r)
    (n : PolyU Γ fun i => (P i).n) (m : PolyU Γ fun i => (P i).m) (T : PolyU Γ fun i => (P i).T)
    (q : Poly Γ fun i => (P i).q) (d : Poly Γ fun i => (P i).d) : Poly Γ fun i => (P i).lift (B i) (l i) (r i) := by
  have columns (P : Par) (B l r) : P.lift B l r = of fun i (j : Fin P.M) =>
      (((l.map fun x => latCoef B x.1).getD j 0 i % (P.q / P.d : ℕ) +
        (P.q / P.d : ℕ) * (r.getD (i * P.M + j) 0 : ℕ) : ℤ) : ZMod P.q) := by
    have zero : latCoef B 0 = 0 := funext fun _ => by simp [latCoef]
    have entry (j) := List.getD_map l (0, 0) (n := j) fun x : Sample P.n => latCoef B x.1
    simp only [Par.lift, ← entry, zero]
  have inverse : Poly Γ fun i => (B i)⁻¹ := by poly
  have coordinates : Poly Γ fun i => (l i).map fun x => latCoef (B i) x.1 :=
    hl.list_map (poly_latCoef inverse.weaken Poly.var.fst)
  simp only [columns]
  clear hB inverse
  poly

derive_poly Par.result Par.block Par.pad given unary P.n, unary P.m, unary P.T, P.q, P.d
derive_poly Par.matrix given unary P.n, unary P.m, P.q
derive_poly Par.Collides given unary P.n, unary k, P.q, P.b2, P.bi, P.d
derive_poly Par.lo Par.hi Par.top Par.len

end Poly

/-! ## The procedures -/

/-- The numbers are valid and at hand, the draws are sound, and the calls have small answers. -/
structure Ctl (Γ : Ctx) (P : Γ.ι → Par) (ans : ∀ i, AllowedAnswers (P i).Sg) : Prop where
  valid : ∀ i, (P i).Valid
  sound : ∀ i, Sound (ans i)
  n : PolyU Γ fun i => (P i).n
  m : PolyU Γ fun i => (P i).m
  q : Poly Γ fun i => (P i).q
  b2 : Poly Γ fun i => (P i).b2
  bi : Poly Γ fun i => (P i).bi
  d : Poly Γ fun i => (P i).d
  c : PolyU Γ fun i => (P i).c
  T : PolyU Γ fun i => (P i).T
  start : PolyU Γ fun i => (P i).n ^ 2 * (P i).M ^ (P i).c
  uniform : Feas Γ ans fun i => uniform (P i) (P i).d
  gauss : Feas (Γ.ext (fun i => List (QVec (P i).n) × ℚ) fun _ x => Indep x.1 ∧ 0 < x.2) (fun p => ans p.1)
    fun p => gauss (P p.1) p.2.1.1 p.2.1.2
  ask : Feas (Γ.ext (fun i => (P i).Mat (P i).m) fun _ _ => True) (fun p => ans p.1)
    fun p => .ask (S := (P p.1).Sg) (.inr p.2.1)

variable {Γ : Ctx} {P : Γ.ι → Par} {ans : ∀ i, AllowedAnswers (P i).Sg} {B : ∀ i, QMat (P i).n}
  {l : ∀ i, List (Sample (P i).n)} {e r : Γ.ι → ℚ} {k : Γ.ι → ℕ} {S U : ∀ i, List (QVec (P i).n)} (h : Ctl Γ P ans)

theorem feas_option {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {α β : Γ.ι → Type} [∀ i, Enc (α i)]
    [∀ i, Enc (β i)] {ans : ∀ i, AllowedAnswers (S i)} {x : ∀ i, Option (α i)} {f : ∀ i, α i → Alg (S i) (Option (β i))}
    (hx : Poly Γ x) (hf : Feas (Γ.ext α fun i a => x i = some a) (fun p => ans p.1) fun p => f p.1 p.2.1) :
    Feas Γ ans fun i => (x i).elim (.pure none) (f i) := by poly

include h

local_rules [le, weaken, weakenSub] Ctl

derive_poly collide

/-- The running time in Lemma 3.1. -/
@[poly] theorem feas_amplify {A : ∀ i, (P i).Mat (P i).M} (hA : Poly Γ A) :
    Feas Γ ans fun i => amplify (P i) (A i) := by
  poly [amplify]
  · exact .option_filter .var (by poly)
  · exact .unit

theorem feas_divisors (entry : Feas Γ ans fun i => uniform (P i) (P i).q) : Feas Γ ans fun i => divisors (P i) := by
  poly [divisors]
  refine .option_filter .var ?_
  poly
  exact Poly.var.weaken.weaken

/-- The running time in Lemma 3.6. -/
@[poly] theorem feas_combine (hB : Poly Γ B) (hl : Poly Γ l) : Feas Γ ans fun i => combine (P i) (B i) (l i) := by
  have : ∀ i, NeZero (P i).q := fun i => ⟨(h.valid i).q_ne⟩
  have small : Small Γ (fun i => (P i).Mat (P i).M) fun _ _ => True :=
    (Small.pi (.fin h.n) (.pi (.fin (polyU_M h.m h.T)) (.zmod h.q))).mono fun _ _ _ _ _ => trivial
  have lift : Poly (Γ.all fun _ => List ℕ) fun p => (P p.1).lift (B p.1) (l p.1) p.2.1 :=
    .resize_small (by poly) small.weaken fun _ => trivial
  poly [combine]

theorem Ctl.basis (hB : Poly Γ B) (iB : ∀ i, Indep (cols (B i))) (hU : Poly Γ U) (full : ∀ i, Full (B i) (U i)) :
    Poly Γ fun i => basisFrom (cols (B i)) (U i) :=
  poly_basisFrom h.n (poly_cols_sq hB) hU iB (fun i => (full i).indep)
    (fun i => (full i).len.trans (length_cols _).symm) fun i => (full i).mem

theorem feas_gauss (hS : Poly Γ S) (indep : ∀ i, Indep (S i)) (he : Poly Γ e) (e0 : ∀ i, 0 < e i) :
    Feas Γ ans fun i => gauss (P i) (S i) (e i) := by poly [Feas.feed₂]

/-- The running time in Lemma 3.5. -/
@[poly]
theorem feas_narrow (hB : Poly Γ B) (iB : ∀ i, Indep (cols (B i))) (he : Poly Γ e) (e0 : ∀ i, 0 < e i) (hl : Poly Γ l)
    (mem : ∀ i, ∀ y ∈ l i, y.1 ∈ listSpan ℤ (cols (B i))) : Feas Γ ans fun i => narrow (P i) (B i) (e i) (l i) := by
  have full i U (hU : independent (((l i).filter (·.2 ≤ e i / ((P i).n * omegaSq (P i).n))).map (·.1)) = some U) :=
    Full.of_independent (B := B i) hU (List.forall_mem_map.2 fun x hx => mem _ x (List.mem_of_mem_filter hx))
  keep small : Poly Γ fun i => (l i).filter (·.2 ≤ e i / ((P i).n * omegaSq (P i).n)) := by poly
  refine .ite (by poly) (.step_option (by poly) (.pure .none) ?_) (.step _ (by poly))
  refine .step_let (h.weakenSub.weaken.basis hB.weakenSub.weaken (fun _ => iB _) .var fun p => full _ _ p.2.2)
    (.bind (feas_gauss h.weakenSub.weaken.weaken .var (fun p => ?_) he.weakenSub.weaken.weaken fun _ => e0 _)
      (.step _ (by poly)))
  exact p.2.2 ▸ ((full _ _ p.1.2.2).basis (iB _)).indep

omit h in
theorem feas_via {α : Γ.ι → Type} [∀ i, Enc (α i)] {t : ∀ i, Alg (P i).Sg (Option (Sample (P i).n))}
    {f : ∀ i, List (Sample (P i).n) → Alg (P i).Sg (Option (α i))} (ht : Feas Γ ans t)
    (st : ∀ i, (t i).Sure (ans i) (InL (B i))) (hk : PolyU Γ k)
    (hf : Feas (Γ.ext _ fun i (l : List (Sample (P i).n)) => ∀ y ∈ l, y.1 ∈ listSpan ℤ (cols (B i)))
      (fun p => ans p.1) fun p => f p.1 p.2.1) : Feas Γ ans fun i => via (P i) (t i) (k i) (f i) := by
  have h₁ := Feas.mapA (l := fun i => List.range (k i)) (f := fun i _ => t i) (by poly) ht.weaken
  refine .bind h₁ ((feas_option (Γ := Γ.ext _ fun i => (mapA (List.range (k i)) fun _ => t i).Out (ans i))
    (x := fun p => allSome p.2.1)
    (f := fun p => f p.1) (allSome.poly .var) (Feas.feed (f := f) hf Ctx.Le.refl.ext⁺ .var fun p y hy => ?_)))
  obtain ⟨_, _, h⟩ := (Sure.mapA_mem (fun _ _ => st _) _ p.1.2.2).2 _ ((allSome_eq_some p.2.2).2 y hy)
  exact h y rfl

derive_poly subphase

omit h in
private theorem sum_normSq_le {n : ℕ} (U : List (QVec n)) : (U.map P02.normSq).sum ≤ 2 ^ (4 * leafCount U) :=
  calc (U.map P02.normSq).sum ≤ (U.map P02.normSq).length • 2 ^ (3 * leafCount U) :=
        List.sum_le_length_nsmul _ _ (List.forall_mem_map.2 fun _ => normSq_le_of_mem)
    _ ≤ 2 ^ leafCount U * 2 ^ (3 * leafCount U) := by
        rw [List.length_map, nsmul_eq_mul]
        gcongr
        exact_mod_cast ((length_lt_leafCount U).trans Nat.lt_two_pow_self).le
    _ = _ := by ring

theorem small_inv (hB : Poly Γ B) (hk : PBd Γ k) (r_le : ∀ i, r i ≤ 2 ^ k i) (he : Poly Γ e) :
    Small Γ (fun i => Sample (P i).n) fun i x => ∃ j ≤ (P i).c, Inv (P i) (B i) (r i) (e i) j x := by
  have growth : Poly Γ fun i => ((P i).b2 * (P i).M + 1) ^ (P i).c := by poly
  have h₁ := small_short_pow h.n.bd (poly_cols_sq hB).leafCount (hk.add growth.leafCount)
  have h₂ := ((Small.un h.c.bd).prod (Small.nat_le (n := fun i => ((P i).b2 + 1) ^ (P i).c) (by poly))).image
    (f := fun i x => e i * x.2 / (P i).q ^ (2 * x.1.n)) (by poly)
  refine (h₁.prod h₂).mono ?_
  rintro i x ⟨j, hj, a, b, k, hk, c⟩
  refine ⟨⟨a, b.trans ((mul_le_mul (r_le i) ?_ (by positivity) (by positivity)).trans_eq (pow_add ..).symm)⟩,
    (⟨j⟩, k), ⟨hj, hk.trans (Nat.pow_le_pow_right (Nat.succ_pos _) hj)⟩, c⟩
  exact_mod_cast (Nat.pow_le_pow_right (Nat.succ_pos _) hj).trans (lt_two_pow_leafCount _).le

theorem feas_subphases (hB : Poly Γ B) (iB : ∀ i, Indep (cols (B i))) (he : Poly Γ e) (hr : Poly Γ r) (hU : Poly Γ U)
    (mem : ∀ i, (U i).length ≤ (P i).n ^ 2 * (P i).M ^ (P i).c ∧ ∀ y ∈ U i, y ∈ listSpan ℤ (cols (B i))) :
    Feas Γ ans fun i =>
      forEachUntil (List.range (P i).c) ((U i).map (·, r i)) fun _ => subphase (P i) (B i) (e i) := by
  refine .forEachUntil (fun i u l => l.length ≤ (P i).n ^ 2 * (P i).M ^ (P i).c ∧
      ∀ y ∈ l, Inv (P i) (B i) ((U i).map P02.normSq).sum (r i) u.length y)
    (fun i => ⟨by simpa using (mem i).1, inv_start (mem i).2 _⟩) (fun i u x v s s' _ hs o => ?_)
    (((small_inv h hB ((PBd.const 4).mul hU.leafCount) (fun i => sum_normSq_le (U i)) hr).list h.start.bd).mono ?_)
    (by poly) (by poly) (by poly)
  · simpa using (fine_subphase (h.valid _) (iB _) (sum_normSq_nonneg _) (Par.start_le _) hs.1 hs.2).sure _ o
  · rintro i s ⟨u, v, e, a, b⟩
    have := congrArg List.length e
    exact ⟨a, fun y hy => ⟨u.length, by simp at this; omega, b y hy⟩⟩

/-- The end of a phase. -/
theorem feas_next (hB : Poly Γ B) (iB : ∀ i, Indep (cols (B i))) (hG : Poly Γ fun i => gsMaxSq (S i))
    (hl : Poly Γ l) (mem : ∀ i, ∀ y ∈ l i, y.1 ∈ listSpan ℤ (cols (B i))) : Feas Γ ans fun i =>
      (Alg.step [201369, 3, 7, 5] (independent ((l i).map (·.1)))).bind fun found =>
        .step [201369, 3, 7, 6] ((P i).next (B i) (S i) found) := by
  have full i U (hU : independent ((l i).map (·.1)) = some U) :=
    Full.of_independent (B := B i) hU (List.forall_mem_map.2 (mem i))
  have basis := Ctl.basis (Γ := Γ.ext _ fun i U => independent ((l i).map (·.1)) = some U) h.weaken hB.weaken
    (fun _ => iB _) .var fun p => full _ _ p.2.2
  exact .step_option (have := h.n; by poly) (by poly [Par.next])
    (.step _ (poly_halved hG.weaken basis fun p => ((full _ _ p.2.2).basis (iB _)).indep))

theorem feas_phase (hB : Poly Γ B) (iB : ∀ i, Indep (cols (B i))) (he : Poly Γ e) (e0 : ∀ i, 0 < e i) (hS : Poly Γ S)
    (basis : ∀ i, Basis (B i) (S i)) : Feas Γ ans fun i => phase (P i) (B i) (e i) (S i) := by
  have hG := poly_gsMaxSq hS fun i => (basis i).indep
  keep width : Poly Γ fun i => (P i).width (e i) (S i) := by unfold Par.width; poly
  have draw := feas_gauss h hS (fun i => (basis i).indep) width fun i => (h.valid i).width_pos (e0 i) _
  have drawn i ys (o : (mapA (List.range ((P i).n ^ 2 * (P i).M ^ (P i).c)) fun _ =>
      gauss (P i) (S i) ((P i).width (e i) (S i))).Out (ans i) ys) :
      ys.length ≤ (P i).n ^ 2 * (P i).M ^ (P i).c ∧ ∀ y ∈ ys, y ∈ listSpan ℤ (cols (B i)) := by
    have := Sure.mapA_mem (fun _ _ => (fine_gauss (h.sound i) (basis i) ((h.valid i).width_pos (e0 i) _) 0).sure) _ o
    exact ⟨by simp [this.1], fun y h => have ⟨_, _, h⟩ := this.2 y h; h⟩
  refine .ite (by poly) (by poly) (.bind (by poly) (.bind (feas_subphases h.weakenSub.weaken hB.weakenSub.weaken
    (fun _ => iB _) he.weakenSub.weaken width.weakenSub.weaken .var fun p => drawn _ _ p.2.2)
      (.sum_elim .var ?_ (by poly))))
  exact feas_next h.weakenSub.weaken.weaken.weaken (by poly) (fun _ => iB _) hG.weakenSub.weaken.weaken.weaken .var
    fun p => (fine_subphases (h.valid _) (iB _) (drawn _ _ p.1.1.2.2).1 (drawn _ _ p.1.1.2.2).2 _).sure (.inl p.2.1)
      (p.2.2 ▸ p.1.2.2)

variable (hB : Poly Γ B) (iB : ∀ i, Indep (cols (B i))) (he : Poly Γ e) (e0 : ∀ i, 0 < e i)
include hB iB

theorem feas_phases (he : Poly Γ e) (e0 : ∀ i, 0 < e i) : Feas Γ ans fun i => phases (P i) (B i) (e i) := by
  have stage i S (r : Reach (ans i) (phase (P i) (B i) (e i)) (cols (B i)) S) : Stage (B i) S :=
    r.inv (stage_cols (h.valid i).n_pos (iB i)) fun _ _ hS o =>
      ((fine_phase (h.valid i) (iB i) (h.sound i) (e0 i) hS).sure _ o).1
  refine .loop (by poly) (feas_phase h.weaken hB.weaken (fun _ => iB _) he.weaken (fun _ => e0 _) .var
    fun p => (stage _ _ p.2.2).toBasis) (((small_short h.n (poly_cols_sq hB)
      (r := fun i => ((cols (B i)).map P02.normSq).sum + (P i).n * gsMaxSq (cols (B i))) (by poly)).list h.n.bd).mono
        fun i S r => ⟨(stage i S r).len.le, fun b hb => ⟨?_, (stage i S r).short b hb⟩⟩)
  exact (stage i S r).spanZ_eq ▸ Submodule.subset_span hb

/-- Lemma 3.5, then Lemma 3.6, on the samples of `t`. -/
theorem feas_narrowCombine {t : ∀ i, Alg (P i).Sg (Option (Sample (P i).n))} {a} (ht : Feas Γ ans t)
    (st : ∀ i, Fin' (ans i) (t i) a (InL (B i))) (hr : Poly Γ r) (r0 : ∀ i, 0 < r i) :
    Feas Γ ans fun i => narrowCombine (P i) (B i) (t i) (r i) :=
  feas_via (feas_via ht (fun i => (st i).sure) (by poly)
    (feas_narrow h.weaken hB.weaken (fun _ => iB _) hr.weaken (fun _ => r0 _) .var fun p => p.2.2))
    (fun i => (fine_via (st i) two_sq_le (by omega) (fun _ => fine_narrow (iB i) (h.sound i) (r0 i)) nofun).sure)
    (polyU_M h.m h.T) (by poly)

section
variable (hG : ∀ i, gsMaxSq (cols (B i)) ≤ 4 ^ (P i).n * e i)
include he e0 hG

/-- The running time in Lemma 3.7. -/
theorem feas_short : Feas Γ ans fun i => short (P i) (B i) (e i) :=
  feas_narrowCombine h hB iB (feas_phases h hB iB he e0) (fun i => fine_loop (h.valid i) (iB i) (h.sound i) (e0 i)
    (stage_cols (h.valid i).n_pos (iB i)) ((h.valid i).left_le (e0 i) (hG i))) (by poly)
    fun i => (h.valid i).hi_pos (e0 i)

derive_poly find [feas_short, feas_narrowCombine, Par.Valid.top_pos, fine_short]

end

theorem feas_guesses : Feas Γ ans fun i => guesses (P i) (B i) := by
  refine .step_share (unitSq.poly hB h.n iB) fun unit => .bind (.mapA (by poly) (.step_share ?_ fun he =>
    find.feas h.weaken.weaken.weaken hB.weaken.weaken.weaken (fun _ => iB _) he
      (fun _ => mul_pos (by positivity) (unitSq_pos (h.valid _) (iB _)))
      fun _ => gsMaxSq_le_unitSq (h.valid _) (iB _) _))
    (.step _ (have := h.n; by poly [toFn]))
  refine ((Poly.const 4).rat_pow (.of_le .var h.n.weaken⁺ fun p => ?_)).rat_mul unit.weaken
  exact Nat.le_of_lt_succ ((List.mem_range'_1.1 p.2.2).2.trans_eq (Nat.add_comm ..))

end QL.MP13
