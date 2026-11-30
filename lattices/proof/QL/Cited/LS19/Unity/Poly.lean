/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LS19.Unity.Gens
import QL.Cited.LS19.PartPoly
import QL.Poly.Tactic.Reuse.Keep

/-! # Generators of the group of roots of unity are computed in polynomial time -/

public section

namespace QL.LS

open Module Unity

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
  [∀ i, CMOrder (K i)] {s : Γ.ι → ℕ}

@[fields] instance {K : Type} [Enc K] : Enc (Cyclic K) := ⟨fun c => enc (c.idem, c.gen, UnaryNumber.mk c.period)⟩

private derive_poly partExp given unary W

/-- A loop that passes to smaller and smaller subgroups, the last of which contains `q ℤ ^ s`. -/
private theorem poly_foldl_le {β : Γ.ι → Type} [∀ i, Enc (β i)] {l : ∀ i, List (β i)} {H : ∀ i, Submodule ℤ (Vec (s i))}
    {f : ∀ i, Submodule ℤ (Vec (s i)) → β i → Submodule ℤ (Vec (s i))} {q : Γ.ι → ℤ}
    (small : Small Γ (fun i => Submodule ℤ (Vec (s i))) fun i X => ∀ z : Vec (s i), q i • z ∈ X)
    (hl : Poly Γ l) (hH : Poly Γ H)
    (le : ∀ i H b, f i H b ≤ H) (last : ∀ i (x : Vec (s i)), q i • x ∈ (l i).foldl (f i) (H i))
    (hf : Poly (Γ.ext (fun i => Submodule ℤ (Vec (s i)) × β i) fun i p => p.2 ∈ l i) fun p => f p.1 p.2.1.1 p.2.1.2) :
    Poly Γ fun i => (l i).foldl (f i) (H i) := by
  have foldl_le (i) (v : List (β i)) (H) : v.foldl (f i) H ≤ H := by
    induction v generalizing H with
    | nil => exact le_rfl
    | cons b v ih => exact (ih _).trans (le i H b)
  refine Poly.foldl hl hH (Poly.extMono₂ (f := f) hf fun _ _ ⟨_, _, e, _⟩ => e ▸ by simp) (small.mono ?_)
  rintro i _ ⟨u, v, split, rfl⟩ x
  exact foldl_le i v _ (List.foldl_append ▸ split ▸ last i x)

section Model

variable {C : ∀ i, Fin (s i) → Cyclic (K i)} (h1 : Poly Γ fun i => (1 : K i)) (hC : Poly Γ C)
  (model : ∀ i, Model (C i))
include h1 hC model

private theorem poly_root {x : ∀ i, Vec (s i)} (hx : Poly Γ x) : Poly Γ fun i => root (C i) (x i) := by
  have exponent : PolyU (Γ.all fun i => Fin (s i)) fun p => (x p.1 p.2.1 % (C p.1 p.2.1).period).toNat :=
    .of_le (by poly) (n := fun p => (C p.1 p.2.1).period) (by poly) fun p => by
      have := Int.emod_lt_of_pos (x p.1 p.2.1) (b := (C p.1 p.2.1).period) (mod_cast (model p.1).pos _)
      omega
  exact .resize_small (by poly [root]) (small_moderate h1) fun i =>
    .of_isOfFinOrder ((model i).disc_mul_root_mem _) ((model i).isOfFinOrder_root _)

private theorem poly_pairLattice {j k : ∀ i, Fin (s i)} (hj : Poly Γ j) (hk : Poly Γ k) :
    Poly Γ fun i => pairLattice (C i) (j i) (k i) := by
  have both : Poly Γ fun i => (C i (j i)).idem + (C i (k i)).idem := by poly
  have multiples := poly_frac_span both
  simp only [pairLattice]
  poly [poly_root, periodVec]

private theorem poly_primePart {p : Γ.ι → ℕ} {x : ∀ i, Vec (s i)} (hp : Poly Γ p) (hx : Poly Γ x) :
    Poly Γ fun i => primePart (C i) (p i) (x i) :=
  poly_root h1 hC model (by poly)

omit hC in
/-- The fractional ideals between `A` and the product of the rings `e A` are small. -/
private theorem small_below_product :
    Small Γ (fun i => Submodule (order (K i)) (K i)) fun i I => 1 ≤ I ∧ I ≤ productFrac (C i) := by
  have digits : PBd Γ fun i => leafCount (disc (tab (basisZ (K i)))).natAbs := by poly
  refine (small_frac h1 (TableAlg.bd_dim h1) (TableAlg.bd_cells h1 digits)).mono fun i I ⟨low, up⟩ => ?_
  refine ⟨_, Int.natAbs_pos.2 disc_ne_zero, (lt_two_pow_leafCount _).le, fun x hx => ?_,
    fun a ha => nsmul_mem (low (mem_one_iff.2 ha)) _⟩
  have mem := (model i).disc_mul_mem_of_productFrac (up hx)
  change _ ∈ order (K i)
  rw [nsmul_eq_mul, ← Int.cast_natCast, Int.natCast_natAbs]
  obtain e | e := abs_choice (disc (tab (basisZ (K i)))) <;> simpa [e] using mem

private theorem poly_levelStep {H : ∀ i, Submodule ℤ (Vec (s i))} {k : Γ.ι → ℕ × ℕ} (hH : Poly Γ H) (hk : Poly Γ k)
    (level : PolyU Γ fun i => (k i).2) (bits : PolyU Γ fun i => discBits (K i))
    (whole : Poly Γ fun i => (1 : Submodule (order (K i)) (K i))) (product : Poly Γ fun i => productFrac (C i)) :
    Poly Γ fun i => levelStep (C i) (H i) (k i) := by
  have parts : Poly (Γ.all fun i => Vec (s i)) fun p => primePart (C p.1) (k p.1).1 p.2.1 := by poly [poly_primePart]
  have values : Poly Γ fun i j => primePart (C i) (k i).1 (zgen (H i) j) := by poly
  have fg (i) : (productFrac (C i)).FG := Submodule.fg_span (Set.finite_range _)
  have frac : Poly Γ fun i => levelFrac (C i) (k i).1 ((k i).2 + 1) := .resize_small (by poly [levelFrac])
    (small_below_product h1 model) fun i => ⟨le_sup_left.trans le_sup_left, (model i).levelFrac_le⟩
  have fg' (i) : (grp (levelFrac (C i) (k i).1 ((k i).2 + 1))).FG :=
    fg_grp ((fg_one.sup (fg_pointwise_smul _ (fg i))).sup (fg_pointwise_smul _ (fg i)))
  poly [levelStep, refine]

private theorem poly_exponents (hs : PolyU Γ s) : Poly Γ fun i => exponents (C i) := by
  have most : Poly Γ fun i => periodBound (K i) := by poly
  have period : Poly Γ fun i => ∏ j, (C i j).period :=
    .resize_small (by poly) (.nat_le_two_pow (most.leafCount.mul hs.bd)) fun i => by
      grw [pow_mul, ← (lt_two_pow_leafCount _).le, Finset.prod_le_pow_card _ _ _ fun j _ => (model i).le j]
      simp
  have small := small_lattice (.fin hs) hs.bd period.int_natCast fun i =>
    mod_cast Finset.prod_pos fun j _ => (model i).pos j
  have pairs : Poly Γ fun i => agreeing (C i) := by
    refine poly_foldl_le small (by poly) (by poly) (fun _ _ _ => inf_le_left)
      (fun i x => exponents_le_agreeing ((model i).smul_mem_exponents x)) (Poly.int_inf (by poly) ?_)
    exact (poly_pairLattice h1.weaken hC.weaken (fun _ => model _) (by poly) (by poly)).resize_small small.weaken
      fun p x => agreeing_le (of_decide_eq_true (List.mem_filter.1 p.2.2).2)
        (exponents_le_agreeing ((model p.1).smul_mem_exponents x))
  have discriminant := poly_disc (poly_tab h1)
  have bits : PolyU Γ fun i => discBits (K i) := by poly
  refine bits.share ?_
  keep bits
  have whole := poly_frac_one h1
  have product : Poly Γ fun i => productFrac (C i) := .resize_small (by poly [productFrac])
    (small_below_product h1 model) fun i => ⟨(model i).one_le_productFrac, le_rfl⟩
  have bound : PolyU Γ fun i => periodBound (K i) * discBits (K i) := by poly
  refine poly_foldl_le small (by poly [levels]) pairs (fun _ _ _ => refine_le)
    (fun i => (model i).smul_mem_exponents) (poly_levelStep h1.weaken hC.weaken (fun _ => model _) (by poly) (by poly)
      (.of_le (by poly) bound.weaken fun p => ?_) bits.weaken whole.weaken product.weaken)
  have range := List.mem_range'_1.1 (List.pair_mem_product.1 p.2.2).2
  exact Nat.lt_one_add_iff.1 range.2

end Model

variable (h1 : Poly Γ fun i => (1 : K i))
include h1

private theorem poly_domainUnity {n : Γ.ι → ℕ} (hn : PBd Γ n) (few : ∀ i, (domainUnity (K i)).length ≤ n i) :
    Poly Γ fun i => domainUnity (K i) := by
  have whole := poly_frac_one h1
  have found : Poly (Γ.ext (fun _ => ℕ) fun i r => r ∈ List.range (periodBound (K i))) fun p =>
      (fieldIdems (cyclicOrder (K p.1) (p.2.1 + 2)).carrier).map fun ε =>
        (p.2.1 + 2 : ℕ) * (cyclicOrder (K p.1) (p.2.1 + 2)).coeff ε 1 := by
    enter r hr range
    have period : PolyU Γ fun i => r i + 2 :=
      .of_le (by poly) (n := fun i => periodBound (K i) + 2) (by poly) fun i => by grw [(List.mem_range.1 (range i)).le]
    have powers : Poly Γ fun i (_ : Fin (r i + 2 + 1)) => (1 : Submodule (order (K i)) (K i)) := by poly
    have valid i : 0 < r i + 2 ∧ (1 : IdealLattice (K i)).Invertible ∧ ((1 : IdealLattice (K i)) ^ (r i + 2)).Short 1 ∧
        ∀ j : Fin (r i + 2 + 1), 1 = (1 : IdealLattice (K i)).ideal ^ (j : ℕ) :=
      ⟨by omega, .one, by simpa using IdealLattice.short_one, by simp⟩
    have one : Poly Γ fun i => (1 : (cyclicOrder (K i) (r i + 2)).carrier) :=
      (poly_gradedOrder_one powers valid h1 (bd_cube h1) period (h1.congr fun _ => by simp) h1 (bd_rank h1) fun i =>
        ⟨by simp, by simpa [IdealLattice.inner, trace_one_eq_rank] using mod_cast Nat.lt_two_pow_self.le⟩ :)
    refine (poly_fieldIdems one).list_map ?_
    enter ε hε listed
    have coeff : Poly Γ fun i => (cyclicOrder (K i) (r i + 2)).coeff (ε i) := poly_gradedOrder_coeff powers valid hε
    exact (h1.ring_natCast period.toPoly).ring_mul (coeff.app ((Poly.const 1).of_enc fun _ => rfl))
  refine .resize_small (by poly [domainUnity]) ((small_moderate h1).list hn) fun i => ⟨few i, fun ζ hζ => ?_⟩
  simp only [domainUnity, List.mem_dedup, List.mem_filter, decide_eq_true_eq] at hζ
  exact ⟨mul_mem (intCast_mem _ _) hζ.2.1, by rw [hζ.2.2, trace_one_eq_rank]⟩

private derive_poly domainGen given (domainUnity K)

private theorem poly_cyclicPart {e : ∀ i, Idem (K i)} [∀ i, IsDomain (order (Corner (e i)))] {n : Γ.ι → ℕ}
    (he : Poly Γ fun i => (e i).1) (hn : PBd Γ n) (few : ∀ i, (domainUnity (Corner (e i))).length ≤ n i) :
        Poly Γ fun i =>
      (⟨e i, Corner.extend (e i) (domainGen (Corner (e i))), (domainUnity (Corner (e i))).length⟩ : Cyclic (K i)) := by
  have basis := poly_partBasis h1 he
  have one := poly_one_part h1 he basis
  have list := poly_domainUnity one hn few
  have gen := poly_extend h1 he basis (domainGen.poly one list)
  poly

private theorem poly_cyclicParts : Poly Γ fun i => cyclicParts (K i) := by
  have idems := poly_fieldIdems h1
  have idem : Poly (Γ.all fun i => Fin (fieldIdems (K i)).length) fun p =>
      (Idem.of ((fieldIdems (K p.1)).get p.2.1)).1 :=
    poly_idem_of (.resize_small (by poly) (small_moderate h1).weaken fun p =>
      .of_idem (isPrimIdem_of_mem (List.get_mem ..)).idem)
  have bound : PBd Γ fun i => periodBound (K i) := by poly
  have computed : Poly Γ fun i => cyclicParts (K i) := .lam (.fin idems.un_length)
    (poly_cyclicPart h1.weaken idem bound.weaken fun p => model_cyclicParts.le p.2.1)
  have periods : Small Γ (fun _ => UnaryNumber) fun i w => w.n ≤ periodBound (K i) := by size
  have moderate := small_moderate h1
  have small : Small Γ (fun i => Cyclic (K i)) fun i c =>
      Moderate c.idem ∧ Moderate c.gen ∧ c.period ≤ periodBound (K i) :=
    (moderate.prod (moderate.prod periods)).of_leafCount_le fun _ c hc => ⟨(c.idem, c.gen, ⟨c.period⟩), hc, le_rfl⟩
  refine computed.resize_small (small.finPi (bd_fields h1)) fun i j => ?_
  have model := model_cyclicParts (K := K i)
  exact ⟨.of_idem (model.idem_sq j), .of_isOfFinOrder (model.disc_mul_gen_mem j)
    (orderOf_pos_iff.1 (model.orderOf_gen j ▸ model.pos j)), model.le j⟩

@[poly] theorem poly_unityGens : Poly Γ fun i => unityGens (K i) := by
  have parts := poly_cyclicParts h1
  have count : PolyU Γ fun i => (fieldIdems (K i)).length := .of_bd parts.enum_of_fun.un.toPoly (bd_fields h1)
  refine (poly_exponents h1 parts (fun _ => model_cyclicParts) count).zgen.share ?_
  keep basis
  have roots : Poly (Γ.all fun i => Vec (fieldIdems (K i)).length) fun p => root (cyclicParts (K p.1)) p.2.1 :=
    poly_root h1.weaken parts.weaken (fun _ => model_cyclicParts) .var
  refine .resize_small (by poly [unityGens]) ((small_moderate_order h1).list count.bd) fun i =>
    ⟨List.length_ofFn.trans_le ((Submodule.finrank_le _).trans_eq (finrank_fin_fun ℤ)),
      List.forall_mem_ofFn_iff.2 fun j => Moderate.toOrder ?_⟩
  exact .of_isOfFinOrder (model_cyclicParts.disc_mul_root_mem _) (model_cyclicParts.isOfFinOrder_root _)

end QL.LS
