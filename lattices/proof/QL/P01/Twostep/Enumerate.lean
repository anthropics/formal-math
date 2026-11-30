/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Twostep.Basic
public import QL.P01.Pair.Spec
import QL.Poly.Tactic.Enc.Derive
public import QLStatement.P01.PartFive
public import QL.Data.Basic.Grow
public import QL.LinAlg.Field.BasisOf

/-! # The tasks of Section 41; the classical steps in the proof of Theorem 41.3 (b) -/

public section

namespace QL.Pair

/-! ## The tasks of Theorem 41.3 and of Theorem 31.7 (a), (b) -/

attribute [fields] encTwQuery encIsomQuery encTwoQuery

/-- `X` has rank `n ≥ 2`, and `X^♯ ⊆ L`. -/
structure TwQuery.Valid (q : TwQuery) : Prop extends q.toFormQuery.Valid where
  two : 2 ≤ q.m
  lat : q.L.IsLattice ℚ
  le : sharp (ratM q.G) (integerVectors _) ≤ q.L

/-- `P(L, X)` -/
@[expose] def TwQuery.group (q : TwQuery) : Subgroup (GL (Fin q.m) ℚ) := Tw (ratM q.G) q.L (integerVectors _)

/-- Generators of `P(L, X)`. -/
@[expose] def twTask : Task twSig where
  Valid := TwQuery.Valid
  Ok q l := AllIn l q.group
  Good q l := Generates l q.group
  eps q := q.ε

/-- The hypotheses of Theorem 41.3 (b). -/
structure IsomQuery.Valid (q : IsomQuery) : Prop extends toTw : q.toTwQuery.Valid where
  irr : AbsIrr q.group
  form' : Matrix.PosDef q.G'
  lat' : q.L'.IsLattice ℚ
  le' : sharp (ratM q.G') (integerVectors _) ≤ q.L'

/-- All isometries `X → X'` that map `L` onto `L'`. -/
@[expose] def twIsomTask : Task twIsomSig where
  Valid := IsomQuery.Valid
  Ok q l := ∀ φ ∈ l, q.Wanted φ
  Good q l := ∀ φ, q.Wanted φ → φ ∈ l
  eps q := q.ε

/-- Generators of `O^♯(X)`. -/
@[expose] def oshTask : Task oshSig where
  Valid q := q.Valid ∧ 2 ≤ q.m
  Ok q l := AllIn l (Osh (ratM q.G) (integerVectors _))
  Good q l := Generates l (Osh (ratM q.G) (integerVectors _))
  eps q := q.ε

/-- The hypotheses of Theorem 31.7 (b). -/
structure TwoQuery.Valid (q : TwoQuery) : Prop extends q.toFormQuery.Valid where
  two : 2 ≤ q.m
  irr : AbsIrr (Osh (ratM q.G) (integerVectors _))
  posDef' : q.G'.PosDef

/-- All isometries `X → X'`. -/
@[expose] def oshIsomTask : Task oshIsomSig where
  Valid := TwoQuery.Valid
  Ok q l := ∀ φ ∈ l, q.Wanted φ
  Good q l := ∀ φ, q.Wanted φ → φ ∈ l
  eps q := q.ε

/-! ## The classical steps in the proof of Theorem 41.3 (b), and methods for its tasks -/

open Matrix Alg

section
variable {M : Type} [Monoid M] [DecidableEq M] {c : ℕ} {l : List M}

/-- The elements of the group that `l` generates: products of a generator with an element found so far are added, one
after the other, until more than `c` have been found. -/
@[expose] def enumerate (c : ℕ) (l : List M) : List M :=
  saturate (fun s x => x ∈ s) (fun s => (l ×ˢ s).map fun p => p.1 * p.2) c [1]

/-- The member `x` is added to the chosen ones `s.1` if it is not in the group `s.2` that they generate with `-1`. -/
@[expose] def pickStep [Neg M] (c : ℕ) (s : List M × List M) (x : M) : List M × List M :=
  if x ∈ s.2 then s else (x :: s.1, enumerate c (-1 :: x :: s.1))

/-- Members of `P` whose classes form a basis of `P/{±1}`. -/
@[expose] def classBasis [Neg M] (P : List M) : List M :=
  (P.foldl (pickStep P.length) ([], enumerate P.length [-1])).1

theorem nodup_enumerate : (enumerate c l).Nodup :=
  saturate_induction (List.nodup_singleton 1) fun _ h _ _ new => List.concat_eq_append ▸ h.concat new

/-- If at most `c` elements are found, the list is closed under the generators. -/
private theorem mul_mem_enumerate (hc : (enumerate c l).length ≤ c) :
    ∀ x ∈ (l ×ˢ enumerate c l).map fun p => p.1 * p.2, x ∈ enumerate c l :=
  length_saturate_or.resolve_left fun e => by rw [enumerate, e] at hc; simp at hc

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] {l : List (Matrix ι ι ℚ)} {H : Subgroup (GL ι ℚ)} {c : ℕ}

theorem allIn_enumerate (hl : AllIn l H) : AllIn (enumerate c l) (gen l) := by
  refine forall_mem_saturate (List.forall_mem_singleton.2 ⟨1, one_mem (gen l), rfl⟩) fun s hs => ?_
  refine List.forall_mem_map.2 fun ⟨a, y⟩ mem => ?_
  have ⟨ha, hy⟩ := List.pair_mem_product.1 mem
  obtain ⟨a, -, rfl⟩ := hl a ha
  obtain ⟨y, hy', rfl⟩ := hs y hy
  exact ⟨a * y, mul_mem (Subgroup.subset_closure ha) hy', rfl⟩

private theorem isOfFinOrder_of_mem [Finite H] {g : GL ι ℚ} (hg : g ∈ H) : IsOfFinOrder g :=
  (H.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨g, hg⟩ : H)) :)

theorem gen_le (hl : AllIn l H) : gen l ≤ H :=
  (Subgroup.closure_le _).2 fun _ hg => let ⟨_, h, e⟩ := hl _ hg; Units.ext e ▸ h

private theorem length_eq_ncard {M : Type} {s : List M} (hs : s.Nodup) : s.length = {x | x ∈ s}.ncard := by
  classical
  rw [← List.coe_toFinset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hs]

private theorem card_eq_ncard : Nat.card H = (Units.val '' (H : Set (GL ι ℚ))).ncard := by
  rw [Set.ncard_image_of_injective _ Units.val_injective]; rfl

/-- If at most `c` elements are found, they are all. -/
theorem mem_enumerate [Finite H] (hl : AllIn l H) (hc : (enumerate c l).length ≤ c) {g : GL ι ℚ} (hg : g ∈ gen l) :
    g.1 ∈ enumerate c l := by
  rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid_of_isOfFinOrder fun _ h =>
    isOfFinOrder_of_mem (gen_le hl (Subgroup.subset_closure h))] at hg
  induction hg using Submonoid.closure_induction_left with
  | one => exact prefix_saturate.subset (List.mem_singleton_self 1)
  | mul_left a ha y _ ih => exact mul_mem_enumerate hc _ (List.mem_map_of_mem (List.pair_mem_product.2 ⟨ha, ih⟩))

theorem length_le_order [Finite H] {P : List (Matrix ι ι ℚ)} (hP : P.Nodup) (all : AllIn P H) :
    P.length ≤ Nat.card H := by
  rw [length_eq_ncard hP, card_eq_ncard]
  exact Set.ncard_le_ncard all ((Set.toFinite _).image _)

theorem order_le_length {P : List (Matrix ι ι ℚ)} (hP : P.Nodup) (all : ∀ g ∈ H, g.1 ∈ P) : Nat.card H ≤ P.length := by
  rw [length_eq_ncard hP, card_eq_ncard]
  exact Set.ncard_le_ncard (by rintro _ ⟨g, hg, rfl⟩; exact all g hg) (List.finite_toSet _)

private theorem length_enumerate [Finite H] (hl : AllIn l H) : (enumerate c l).length ≤ Nat.card (gen l) :=
  have : Finite (gen l) := .of_injective _ (Subgroup.inclusion_injective (gen_le hl))
  length_le_order nodup_enumerate (allIn_enumerate hl)

private theorem allIn_gen (hl : ∀ x ∈ l, IsUnit x) : AllIn l (gen l) := fun x hx =>
  have ⟨g, e⟩ := hl x hx; ⟨g, Subgroup.subset_closure (show g.1 ∈ l from e ▸ hx), e⟩

/-- A bound for the order of the group does not change the result. -/
theorem enumerate_eq [Finite H] (hl : AllIn l H) (hc : Nat.card (gen l) ≤ c) :
    enumerate c l = enumerate (Nat.card (gen l)) l := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hc
  obtain ⟨fixed, -⟩ | ⟨x, hx, new, -⟩ := adjoinNew_cases (old := fun s x => x ∈ s)
    (cands := fun s => (l ×ˢ s).map fun p => p.1 * p.2) (L := enumerate (Nat.card (gen l)) l)
  · exact (Function.iterate_add_apply ..).trans (Function.iterate_fixed fixed j)
  · exact (new (mul_mem_enumerate (length_enumerate hl) x hx)).elim

noncomputable instance (n : ℕ) : (elementsTask n).Method where
  out l := enumerate (Nat.card (gen l)) l
  spec _ := fun ⟨units, _⟩ => by
    have all := allIn_gen units
    exact ⟨nodup_enumerate, fun x => ⟨allIn_enumerate all x,
      fun ⟨_, hg, e⟩ => e ▸ mem_enumerate all (length_enumerate all) hg⟩⟩

instance (n : ℕ) : (elementsUpToTask n).Method where
  out p := enumerate p.2 p.1
  spec _ := fun ⟨units, _⟩ => by
    have all := allIn_gen units
    exact ⟨nodup_enumerate, allIn_enumerate all, (lt_or_ge ..).imp_right fun few _ => mem_enumerate all few⟩

section
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {cls : H →* Multiplicative V}
  (ker : ∀ z, cls z = 1 ↔ z.1 = 1 ∨ z.1 = -1) (neg : -1 ∈ H)

variable (cls) in
/-- The span of the classes of the members of `g`. -/
private def classSpan (g : List H) : Submodule (ZMod 2) V := .span _ (Set.range fun i => (cls (g.get i)).toAdd)

include ker neg in
/-- `-1` and `g` generate the elements whose class modulo `±1` lies in the span of the classes of `g`. -/
private theorem mem_gen_iff {g : List H} {x : H} :
    x.1 ∈ gen (-1 :: g.map (·.1.1)) ↔ (cls x).toAdd ∈ classSpan cls g := by
  let K := Subgroup.closure (insert (⟨-1, neg⟩ : H) (Set.range g.get))
  have map_K : K.map H.subtype = gen (-1 :: g.map (·.1.1)) := by
    rw [MonoidHom.map_closure]
    congr 1
    ext y
    simp only [Set.image_insert_eq, Set.range_list_get, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred,
      List.mem_cons, List.mem_map, Subgroup.subtype_apply, ← Units.val_inj]
    rfl
  have ker_le : cls.ker ≤ K := fun z hz => ((ker z).1 hz).elim (fun e => (Subtype.ext e : z = 1) ▸ K.one_mem)
    fun e => Subgroup.subset_closure (.inl (Subtype.ext e))
  have span : K.map cls = (classSpan cls g).toAddSubgroup.toSubgroup := by
    change _ = ((classSpan cls g).restrictScalars ℤ).toAddSubgroup.toSubgroup
    rw [MonoidHom.map_closure, Set.image_insert_eq, (ker _).2 (.inr rfl), Subgroup.closure_insert_one, classSpan,
      Submodule.restrictScalars_span ℤ (ZMod 2) (ZMod.ringHom_surjective _), Submodule.span_int_eq_addSubgroupClosure,
      AddSubgroup.toSubgroup_closure, ← Set.range_comp]
    rfl
  rw [← map_K, ← Subgroup.comap_map_eq_self ker_le, span]
  exact Subgroup.mem_map_iff_mem H.subtype_injective

include ker neg in
/-- The elements that are chosen among `u`, after `g`: their classes stay independent and span those of `u`. -/
private theorem exists_picked [Finite H] (hc : Nat.card H ≤ c) (u g : List H)
    (hg : LinearIndependent (ZMod 2) fun i => (cls (g.get i)).toAdd) :
    ∃ g' : List H, ((u.map (·.1.1)).foldl (pickStep c) (g.map (·.1.1), enumerate c (-1 :: g.map (·.1.1)))).1 =
        g'.map (·.1.1) ∧ LinearIndependent (ZMod 2) (fun i => (cls (g'.get i)).toAdd) ∧
      classSpan cls g ≤ classSpan cls g' ∧ ∀ x ∈ u, (cls x).toAdd ∈ classSpan cls g' := by
  induction u generalizing g with
  | nil => exact ⟨g, rfl, hg, le_rfl, nofun⟩
  | cons x u ih =>
    have all : AllIn (-1 :: g.map (·.1.1)) H :=
      List.forall_mem_cons.2 ⟨⟨-1, neg, rfl⟩, List.forall_mem_map.2 fun y _ => ⟨y, y.2, rfl⟩⟩
    have test : x.1.1 ∈ enumerate c (-1 :: g.map (·.1.1)) ↔ (cls x).toAdd ∈ classSpan cls g := by
      rw [← mem_gen_iff ker neg]
      have few := (length_enumerate (c := c) all).trans ((Subgroup.card_le_of_le (gen_le all)).trans hc)
      refine ⟨fun h => ?_, mem_enumerate all few⟩
      obtain ⟨y, hy, e⟩ := allIn_enumerate all _ h
      exact Units.ext e ▸ hy
    rw [List.map_cons, List.foldl_cons, pickStep]
    split_ifs with h
    · obtain ⟨g', e, indep, le, mem⟩ := ih g hg
      exact ⟨g', e, indep, le, List.forall_mem_cons.2 ⟨le (test.1 h), mem⟩⟩
    · have indep : LinearIndependent (ZMod 2) fun i => (cls ((x :: g).get i)).toAdd :=
        linearIndependent_finSucc.2 ⟨hg, mt test.2 h⟩
      obtain ⟨g', e, indep, le, mem⟩ := ih (x :: g) indep
      have old : classSpan cls g ≤ classSpan cls (x :: g) := Submodule.span_mono fun _ ⟨i, e⟩ => ⟨i.succ, e⟩
      exact ⟨g', e, indep, old.trans le, List.forall_mem_cons.2 ⟨le (Submodule.subset_span ⟨0, rfl⟩), mem⟩⟩

end

/-- The classes of the elements that are chosen are independent and span `H/{±1}`. -/
private theorem classBasis_spec {P : List (Matrix ι ι ℚ)} (hP : P.Nodup) (members : ∀ x, x ∈ P ↔ ∃ g ∈ H, g.1 = x)
    (neg : -1 ∈ H) {t : ℕ} {cls : H →* Multiplicative (Fin t → ZMod 2)} (onto : Function.Surjective cls)
    (ker : ∀ z, cls z = 1 ↔ z.1 = 1 ∨ z.1 = -1) :
    classBasis P ⊆ P ∧ (classBasis P).length = t ∧ gen (-1 :: classBasis P) = H := by
  have : Finite H := Set.Finite.of_finite_image (f := Units.val) ((List.finite_toSet P).subset fun x => (members x).2)
    Units.val_injective.injOn
  have len := order_le_length hP fun g hg => (members _).2 ⟨g, hg, rfl⟩
  obtain ⟨u, rfl⟩ : ∃ u : List H, u.map (·.1.1) = P := by
    choose g hg e using fun x : {x // x ∈ P} => (members x).1 x.2
    exact ⟨P.attach.map fun x => ⟨g x, hg x⟩, by simp [Function.comp_def, e]⟩
  obtain ⟨g, picked, indep, -, mem⟩ := exists_picked ker neg len u [] (linearIndependent_empty_type (ι := Fin 0))
  have all (x : H) : (cls x).toAdd ∈ classSpan cls g := by
    obtain ⟨y, hy, e⟩ := List.mem_map.1 ((members _).2 ⟨x, x.2, rfl⟩)
    exact Subtype.ext (Units.ext e) ▸ mem y hy
  have top : classSpan cls g = ⊤ := top_unique fun v _ => by
    obtain ⟨x, rfl⟩ := onto (.ofAdd v)
    exact all x
  obtain rfl : t = g.length := by simpa using Module.finrank_eq_card_basis (.mk indep top.ge)
  replace picked : classBasis (u.map (·.1.1)) = g.map (·.1.1) := picked
  rw [picked]
  refine ⟨List.forall_mem_map.2 fun y _ => (members _).2 ⟨y, y.2, rfl⟩, List.length_map .., le_antisymm (gen_le ?_)
    fun x hx => (mem_gen_iff ker neg (x := ⟨x, hx⟩)).2 (all _)⟩
  exact List.forall_mem_cons.2 ⟨⟨-1, neg, rfl⟩, List.forall_mem_map.2 fun y _ => ⟨y, y.2, rfl⟩⟩

instance (n : ℕ) : (classBasisTask n).Method where
  out p := classBasis p.1
  spec _ := fun ⟨nodup, members, neg, _, onto, ker⟩ => by exact classBasis_spec nodup members neg onto ker

noncomputable instance (n : ℕ) : (spanningTask n).Method where
  out W := ∑ k, QL.basisOf W k
  spec W rank := ⟨sum_mem fun k _ => basisOf_mem W k, fun zero => by
    have := Fintype.linearIndependent_iff.1 (linearIndependent_basisOf W) 1 (by simpa [row] using zero)
      ⟨0, (rank.ge :)⟩
    simp at this⟩

/-- Every family of `t` members of `P` has a number. -/
theorem exists_family {M : Type} [One M] {P : List M} {t : ℕ} {h : Fin t → M} (hh : ∀ i, h i ∈ P) :
    ∃ j < P.length ^ t, family P t j = h := by
  choose k hk using fun i => List.get_of_mem (hh i)
  refine ⟨_, (finFunctionFinEquiv k).2, funext fun i => ?_⟩
  rw [family, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply, ← hk]
  simp

/-- Proof of 41.3 (b): `(2n²)^t = n^(4 lg n + 2)` for `t = 2 lg n`. -/
theorem count_families {n t : ℕ} (h : 2 ^ t = n ^ 2) :
    (((2 * n ^ 2) ^ t : ℕ) : ℝ) = (n : ℝ) ^ (4 * Real.logb 2 n + 2) := by
  have e : (2 : ℝ) ^ t = n ^ 2 := by exact_mod_cast h
  have ht : 2 * Real.logb 2 n = t := by simpa [Real.logb_pow] using congrArg (Real.logb 2) e.symm
  rw [show 4 * Real.logb 2 n + 2 = (2 * t + 2 : ℕ) by push_cast; linarith, Real.rpow_natCast]
  push_cast
  rw [mul_pow, e]
  ring

theorem eq_two_mul_log2 {n t : ℕ} (h : 2 ^ t = n ^ 2) : t = 2 * n.log2 := by
  obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (h ▸ dvd_pow_self n two_ne_zero)
  rw [Nat.log2_two_pow, mul_comm]
  exact Nat.pow_right_injective le_rfl (h.trans (pow_mul ..).symm)

/-- Proof of Theorem 41.3 (b): a map `T₀ ≠ 0` with `T₀ g_i = h_i T₀` is injective, as `P` preserves its kernel. -/
theorem injective_of_intertwines {S : Matrix ι ι ℚ} {L X : Submodule ℤ (ι → ℚ)} (hG : AbsIrr (Tw S L X)) {κ ι' : Type}
    [Fintype ι'] {g : κ → GL ι ℚ} {h : κ → Matrix ι' ι' ℚ}
    (hg : Subgroup.closure (insert (-1) (Set.range g)) = Tw S L X) [Finite (Tw S L X)] {T : Matrix ι' ι ℚ} (h0 : T ≠ 0)
    (hT : ∀ i, T * (g i).1 = h i * T) : Function.Injective T.mulVec := by
  refine (LinearMap.ker_eq_bot (f := T.mulVecLin)).1 <| (hG.eq_bot_or_top fun k hk => ?_).resolve_right
    fun e => h0 (toLin'.injective ((LinearMap.ker_eq_top.1 e).trans (map_zero _).symm))
  rw [← hg, ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid_of_isOfFinOrder fun _ h =>
    isOfFinOrder_of_mem (hg.le (Subgroup.subset_closure h))] at hk
  induction hk using Submonoid.closure_induction with
  | mem _ h =>
    obtain rfl | ⟨i, rfl⟩ := h
    · exact fun w hw => by simpa [neg_mulVec] using hw
    · exact fun w hw => by simp_all [← mulVec_mulVec w (h i)]
  | one => simp
  | mul a b _ _ ha hb => exact fun w hw => by simpa only [Units.val_mul, ← mulVec_mulVec] using ha _ (hb w hw)

private theorem IsomQuery.Wanted.neg {q : IsomQuery} {φ} (h : q.Wanted φ) : q.Wanted (-φ) := by
  have (N : Submodule ℤ (Fin q.m → ℚ)) : act (-φ) N = act φ N := by
    ext
    exact ⟨fun ⟨x, hx, e⟩ => ⟨-x, neg_mem hx, by simpa [mulVec_neg, neg_mulVec] using e⟩,
      fun ⟨x, hx, e⟩ => ⟨-x, neg_mem hx, by simpa [mulVec_neg, neg_mulVec] using e⟩⟩
  exact ⟨⟨by simpa using h.1.form, (this _).trans h.1.onto⟩, (this _).trans h.2⟩

variable [∀ n, (spanningTask n).Method] {A : Interface} {ans : AllowedAnswers A} {q : IsomQuery} {p : Plan q.m} {j : ℕ}

theorem IsomQuery.sure_retain : (q.retain p j).Sure ans fun l => (∀ φ ∈ l, q.Wanted φ) ∧ l.length ≤ 2 := by
  refine .step_bind (.step_bind (.step_bind ?_))
  split_ifs
  swap
  · exact .pure ⟨nofun, Nat.zero_le _⟩
  refine .step_bind (.step_bind (.step_bind (.step_bind (.step_bind ?_))))
  split_ifs with test
  · classical
    have wanted := (of_decide_eq_true test).2
    exact .pure ⟨List.forall_mem_cons.2 ⟨wanted, List.forall_mem_singleton.2 wanted.neg⟩, le_rfl⟩
  · exact .pure ⟨nofun, Nat.zero_le _⟩

theorem IsomQuery.asks_retain {ok} : (q.retain p j).Asks ans ok := by
  refine .step_bind (.step_bind (.step_bind ?_))
  split_ifs
  · exact .step_bind (.step_bind (.step_bind (.step_bind (.step_bind (by split_ifs <;> exact .pure)))))
  · exact .pure

/-- If the space consists of the multiples of an isometry `φ`, then `φ` is retained. As `T₀` is injective, the divisor
`b'(T₀ x, T₀ x)` is not zero. -/
theorem IsomQuery.sure_mem_retain (hq : q.Valid) {φ} (hφ : q.Wanted φ)
    (hW : ∀ T, T ∈ intertwiners (p.getD ([], [])).1.get (family (p.getD ([], [])).2 _ j) ↔ ∃ c : ℚ,
      Matrix.ofPairs T = c • φ)
    (inj : ∀ T ∈ intertwiners (p.getD ([], [])).1.get (family (p.getD ([], [])).2 _ j), Matrix.ofPairs T ≠ 0 →
      (Matrix.ofPairs T).mulVec.Injective) : (q.retain p j).Sure ans (φ ∈ ·) := by
  refine .step_bind (.step_bind (.step_bind ?_))
  generalize intertwiners _ _ = W at hW inj ⊢
  set x := q.x
  have x_ne : x ≠ 0 := fun e => by simpa [x, IsomQuery.x] using congrFun e ⟨0, hq.toTw.pos⟩
  have pos : 0 < quad (ratM q.G) x := hq.toTw.form.map_intCast.quad_pos x_ne
  have iso : quad (ratM q.G') (φ *ᵥ x) = quad (ratM q.G) x := hφ.1.quad_eq x
  have rk : Module.finrank ℚ W = 1 := by
    refine (finrank_eq_one_iff_of_nonzero' (⟨fun p => φ p.1 p.2, (hW _).2 ⟨1, (one_smul _ _).symm⟩⟩ : W) fun e => ?_).2
      fun T => ((hW _).1 T.2).imp fun c e => Subtype.ext (funext fun p => (congrFun₂ e p.1 p.2).symm)
    obtain rfl : φ = 0 := Matrix.ext fun i j => congrFun (congrArg Subtype.val e) (i, j)
    exact pos.ne' (iso.symm.trans (by simp [quad_apply]))
  obtain ⟨mem, ne⟩ := Common.Search.Method.spec (A := spanningTask q.m) W rk
  obtain ⟨c, e⟩ := (hW ((spanningTask q.m).run W)).1 mem
  have injective := inj _ mem fun zero => ne (funext fun p => congrFun₂ zero p.1 p.2)
  have divisor : 0 < quad (ratM q.G') ((c • φ) *ᵥ x) := hq.form'.map_intCast.quad_pos fun zero =>
    x_ne (injective ((e ▸ zero :).trans (mulVec_zero _).symm))
  rw [smul_mulVec, quad_smul_vec, iso] at divisor
  have hc : c ≠ 0 := fun zero => by simp [zero] at divisor
  have r : quad (ratM q.G) x / quad (ratM q.G') ((c • φ) *ᵥ x) = c⁻¹ * c⁻¹ := by
    rw [smul_mulVec, quad_smul_vec, iso]; field_simp
  rw [ite_eq_left (decide_eq_true rk)]
  refine .step_bind (.step_bind (.step_bind (.step_bind (.step_bind ?_))))
  rw [e, r, Rat.sqrt_eq, abs_mul_abs_self, smul_smul]
  obtain h | h := abs_choice c⁻¹ <;> simp [h, hc, hφ, hφ.neg, Sure]

end QL.Pair
