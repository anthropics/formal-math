/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Counts.Elementary.Maps
public import QL.P01.Counts.Elementary.Numbers
public import QL.P01.Counts.Elementary.Sketch
public import QL.P01.Counts.Elementary.Normal
public import QL.Algo.Lattice.Rat.Reduce
public import QL.P01.Data.Poly.Form
public import QL.Run.Texts.Sampling
import QL.P01.Data.Checked
import QL.Poly.Tactic.Reuse.Keep
import QL.P01.Maps.Proj
public import QL.P01.Maps.Root
import QL.P01.Data.Input.Place

/-! # Steps and bit lengths in randomized roundings (Proposition D.4 for 19.3, 19.5, 19.6, 21.14; Lemma D.3) -/

public section

set_option linter.unusedSectionVars false

namespace QL

open Matrix Alg

attribute [poly] Feas.coins Feas.sample

variable {Γ : Ctx} {cs : ℕ} {k : Γ.ι → ℕ} {ι κ : Γ.ι → Type}
  [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
  [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)]

section Roundings

variable (hk : PolyU Γ fun i => 2 ^ k i)
include hk

section
variable {lift : ∀ i, (ι i → EN (k i)) →ₗ[EN (k i)] Matrix (κ i) (κ i) (EN (k i))}
  {S : ∀ i, NLat (EN (k i)) (ι i)} {a : ∀ i, MForm (EN (k i)) (ι i)} {A : ∀ i, Matrix (κ i) (κ i) (EN (k i))}
  {ρ : Γ.ι → ℚ} {c : ∀ i, ι i → EN (k i)}

/-- Proposition D.4 for Proposition 19.3. -/
@[poly] theorem Feas.rounding (hι : PolyEnum Γ ι) (hκ : PolyEnum Γ κ) (hS : Poly Γ S) (ha : Poly Γ a)
    (hl : Poly Γ lift) (hA : Poly Γ A) (hρ : Poly Γ ρ) (hc : Poly Γ c)
    (sharp : Poly Γ fun i => QL.sharp (EN (k i))) :
    Feas Γ (fun _ => baseAns cs) fun i => (S i).rounding (a i) (lift i) (A i) (ρ i) (c i) := by
  refine plain_bind (Feas.nlat_inst hk hι hS sharp (by poly) (by poly) hc (.const _))
    (fun _ => Test.plain_instText ..) ?_
  keep prepared
  have bound : Poly Γ fun i => (ρ i : EN (k i)) • A i := by poly
  have call : Poly Γ fun i => (S i).roundInst (a i) (c i) :=
    prepared.sigma_fst.resize (.nlat_inst hk hι hS (by poly) (by poly) hc (.const _))
  refine retry (bind (Feas.sample call) ?_)
  enter y hy sampled
  refine bind (Feas.nlat_functional hk hι hS prepared.sigma_snd hy) ?_
  poly

/-- Lemma C.5: the functionals `χ ∈ Σ^∨` with `±ι(χ - c) ≤ B` for a bounded `c`. -/
theorem Small.absLe {B : ∀ i, Matrix (κ i) (κ i) (EN (k i))} {y : Γ.ι → ℕ} (hι : PolyEnum Γ ι) (hκ : PolyEnum Γ κ)
    (hS : Poly Γ S) (hl : Poly Γ lift)
    (hB : Poly Γ B) (hy : PBd Γ y) (inj : ∀ i, Function.Injective (lift i)) :
    Small Γ (fun i => ι i → EN (k i)) fun i χ => χ ∈ dualModule (S i).carrierModule ∧
      ∃ c, PlaceLe c (2 ^ y i) ∧ AbsLe (lift i (χ - c)) (B i) := by
  have e i u : (Matrix.of fun (p : κ i × κ i) j => lift i (Pi.single j 1) p.1 p.2) *ᵥ u =
      Function.uncurry (lift i u) := by
    ext p
    conv_rhs => rw [pi_eq_sum_univ' u]
    simp [mulVec, dotProduct, Function.uncurry, Matrix.sum_apply, mul_comm]
  have height i : Ht (leafCount (lift i)) (Matrix.of fun (p : κ i × κ i) j => lift i (Pi.single j 1) p.1 p.2) :=
    (HtOn.of_le (HtMaps.single (lift i)) le_rfl).ht fun p j => ⟨(), j, p.1, p.2, rfl⟩
  have generators := (Poly.zb (.data_dual hk hι (NLat.poly_data hS))).bits_bd
  refine (Small.tested hk (hy.add hB.leafCount) hι (hκ.prod hκ).card_bd hl.leafCount height generators fun i u u' h =>
    inj i (Function.uncurry_injective ((e i u).symm.trans (h.trans (e i u'))))).mono ?_
  rintro i χ ⟨hχ, c, hc, test⟩
  have member : χ ∈ dualModule (S i).data.lat.carrierModule := by rwa [(S i).lat_data]
  have center : PlaceLe c (2 ^ (y i + leafCount (B i))) := hc.mono (pow_le_pow_right₀ one_le_two (Nat.le_add_right ..))
  have bound : PlaceLe (Function.uncurry (lift i (χ - c))) (1 * 2 ^ leafCount (B i)) :=
    placeLe_of_abs_le (placeLe_uncurry_leafCount (B i)) zero_le_one fun w => by
      rw [one_smul, ← Matrix.map_neg _ (map_neg w)]
      exact ⟨test.1 w, test.2 w⟩
  exact ⟨(span_int_zb (S i).data.lat.dual.finitelyGenerated).ge member, c, center,
    e i _ ▸ bound.mono ((one_mul _).trans_le (pow_le_pow_right₀ one_le_two (Nat.le_add_left ..)))⟩

/-- The same rule, with the bit length of the output read off its test. -/
theorem Feas.rounding' (hι : PolyEnum Γ ι) (hκ : PolyEnum Γ κ) (hS : Poly Γ S) (ha : Poly Γ a) (hl : Poly Γ lift)
    (hA : Poly Γ A) (hρ : Poly Γ ρ) (hc : Poly Γ c) (inj : ∀ i, Function.Injective (lift i))
    (symm : ∀ i u, (lift i u).IsSymm) (symm' : ∀ i, (A i).IsSymm)
    (sharp : Poly Γ fun i => QL.sharp (EN (k i))) :
    Feas Γ (fun _ => baseAns cs) fun i => (S i).rounding (a i) (lift i) (A i) (ρ i) (c i) :=
  (rounding hk hι hκ hS ha hl hA hρ hc sharp).resize_sure (.absLe hk hι hκ hS hl
    (B := fun i => (ρ i : EN (k i)) • A i)
    (.smul_matrix ((Poly.en_one hk).field_ratCast hρ) hA) hc.leafCount inj)
    fun i => (NLat.rounding_sure _ _ _ _ _ _ (symm i) (symm' i)).of_top.mono fun _ h =>
      ⟨h.mem, _, placeLe_leafCount _, h.le⟩

end

variable {𝒜 : Γ.ι → Type} [∀ i, Fintype (𝒜 i)] [∀ i, LinearOrder (𝒜 i)] [∀ i, Enumeration (𝒜 i)] [∀ i, Enc (𝒜 i)]
  [∀ i, Enc.Injective (𝒜 i)] {κ : ∀ i, 𝒜 i → Type} [∀ i α, Fintype (κ i α)] [∀ i α, DecidableEq (κ i α)]
  [∀ i α, Enumeration (κ i α)] [∀ i α, Enc (κ i α)] [∀ i α, Enc.Injective (κ i α)]
  {C : ∀ i, Filtered (EN (k i)) (ι i) (𝒜 i) (κ i)} {F T : ∀ i, Matrix (ι i) (ι i) (EN (k i))} {α : ∀ i, 𝒜 i}
  {B : ∀ i, Finset (𝒜 i)} {χ : ∀ i α, κ i α → EN (k i)} {a : ∀ i α, MForm (EN (k i)) (κ i α)} {ρ : ∀ i, 𝒜 i → ℚ}
  {M : ∀ i, HermitianLattice (EN (k i)) (ι i)}

namespace Poly

omit [∀ i, DecidableEq (ι i)]

omit [∀ i, Fintype (𝒜 i)] [∀ i, LinearOrder (𝒜 i)] in
@[poly] theorem filtered_comp (hz : PolyIdx Γ ι κ) (hC : Poly Γ C) (hα : Poly Γ α) (hF : Poly Γ F) :
    Poly Γ fun i => (C i).comp (α i) (F i) :=
  Poly.vecMul (.en_one hk) (hz.idx_κ hα) (lam (f := fun i => (F i).uncurry) (hz.idx_ι.prod hz.idx_ι)
    (hF.weaken.mapp var.fst var.snd)) ((Filtered.poly_compMat hC).app hα)

private theorem dilation (hι : PolyEnum Γ ι) (hF : Poly Γ F) : Poly Γ fun i => (F i).dilation := by
  poly [Matrix.dilation]

omit [∀ i, Fintype (𝒜 i)] [∀ i, LinearOrder (𝒜 i)] in
@[poly] theorem filtered_hatLift (hz : PolyIdx Γ ι κ) (hC : Poly Γ C) (hα : Poly Γ α) :
    Poly Γ fun i => (C i).hatLift (α i) :=
  have lifted : Poly (Γ.all fun i => κ i (α i) → EN (k i)) fun p => (C p.1).lift (α p.1) p.2.1 := by poly
  matMap_of hk (hz.idx_κ hα) (dilation hk.weaken hz.idx_ι.weaken lifted)

omit hk [∀ i, LinearOrder (𝒜 i)] in
theorem card_fibre (i α) : Fintype.card (κ i α) ≤ 2 ^ Fintype.card (Σ α, κ i α) :=
  (Fintype.card_le_of_injective _ sigma_mk_injective).trans Nat.lt_two_pow_self.le

omit hk [∀ i, LinearOrder (𝒜 i)] in
theorem card_all (hz : PolyIdx Γ ι κ) : PBd Γ fun i => Fintype.card (Σ α, κ i α) :=
  hz.snd.leafCount.of_le fun i => by
    rw [Fintype.card_sigma, leafCount_fun, Enumeration.sum_map_list]
    exact le_add_left (Finset.sum_le_sum fun α _ => (Enumeration.card_eq _).ge.trans (length_lt_leafCount _).le)

omit [∀ i, LinearOrder (𝒜 i)] in
@[poly] theorem filtered_rounded (hz : PolyIdx Γ ι κ) (hC : Poly Γ C) (hB : Poly Γ B) (hχ : Poly Γ χ) :
    Poly Γ fun i => (C i).rounded (B i) (χ i) := by
  have fibres := hz.idx_fibres
  refine resize_ht (en_one hk) hz.idx_ι hz.idx_ι
    (hz.idx_𝒜.card_bd.add ((card_all hz).add (hχ.leafCount.add (Filtered.poly_theta hC).leafCount)))
    (fun i => ((HtMaps.of_leafCount _).sum (.family (χ i)) (card_fibre i)).ht fun a b =>
      ⟨_, _, a, b, fun α j => ⟨α, j, rfl⟩, rfl⟩) (by poly [Filtered.rounded])

omit hk in
private theorem exists_htOn_center (hz : PolyIdx Γ ι κ) (hC : Poly Γ C) (hF : Poly Γ F) (hχ : Poly Γ χ) :
    ∃ m, PBd Γ m ∧ ∀ i, HtOn (m i) fun x => ∃ α j, x = (C i).center (B i) (F i) (χ i) α j :=
  ⟨_, ((Filtered.poly_compMat hC).leafCount.add
    ((hF.leafCount.add (hz.idx_𝒜.card_bd.add ((card_all hz).add (hχ.leafCount.add
    (Filtered.poly_theta hC).leafCount)))).add (.const 1))).add (hz.idx_ι.prod hz.idx_ι).card_bd,
    fun i => Filtered.htOn_center Filtered.htComp (card_fibre i) (.of_leafCount _) (.of_leafCount _) (.family _) (B i)⟩

@[poly] theorem filtered_center (hz : PolyIdx Γ ι κ) (hle : PolyLe Γ 𝒜) (hC : Poly Γ C) (hB : Poly Γ B) (hF : Poly Γ F)
    (hχ : Poly Γ χ) (hα : Poly Γ α) : Poly Γ fun i => (C i).center (B i) (F i) (χ i) (α i) := by
  have fibres := hz.idx_fibres
  obtain ⟨m, hm, center⟩ := exists_htOn_center (B := B) hz hC hF hχ
  exact resize_htVec (en_one hk) (hz.idx_κ hα) hm (fun i => (center i).mono fun _ ⟨j, e⟩ => ⟨_, j, e⟩)
    (by poly [Filtered.center])

/-- A partial sum of `F_e`; its size is bounded through the heights of the terms. -/
private theorem filtered_terms {A : ∀ i, Finset (𝒜 i)} (hz : PolyIdx Γ ι κ) (hle : PolyLe Γ 𝒜) (hC : Poly Γ C)
    (hA : Poly Γ A) (hB : Poly Γ B) (hF : Poly Γ F) (hχ : Poly Γ χ) :
    Poly Γ fun i => ∑ β ∈ A i, (C i).lift β ((2 : EN (k i)) • χ i β - (C i).center (B i) (F i) (χ i) β) := by
  have fibres := hz.idx_fibres
  obtain ⟨m, hm, center⟩ := exists_htOn_center (B := B) hz hC hF hχ
  have two (i) : HtOn 1 fun x : EN (k i) => ∃ n : ℕ, n ≤ 2 ∧ x = n := .natCast (n := 2) le_rfl
  exact resize_ht (en_one hk) hz.idx_ι hz.idx_ι (hz.idx_𝒜.card_bd.add ((card_all hz).add
    (((((PBd.const 1).add hχ.leafCount).add hm).add (.const 1)).add (Filtered.poly_lift hC).leafCount)))
    (fun i => ((HtMaps.of_leafCount _).sum (((two i).mul (.family (χ i))).sub (center i)) (card_fibre i)).ht fun a b =>
      ⟨_, _, a, b, fun α j => ⟨_, _, ⟨_, _, ⟨2, le_rfl, rfl⟩, ⟨α, j, rfl⟩, rfl⟩, ⟨α, j, rfl⟩, rfl⟩, rfl⟩)
    (by poly)

private theorem filtered_half (hz : PolyIdx Γ ι κ) (hle : PolyLe Γ 𝒜) (hC : Poly Γ C) (hB : Poly Γ B) (hF : Poly Γ F)
    (hχ : Poly Γ χ) (hα : Poly Γ α) : Poly Γ fun i => (2⁻¹ : EN (k i)) • (C i).center (B i) (F i) (χ i) (α i) := by
  obtain ⟨m, hm, center⟩ := exists_htOn_center (B := B) hz hC hF hχ
  have half : Poly Γ fun i => (2⁻¹ : EN (k i)) := by poly
  exact resize_htVec (en_one hk) (hz.idx_κ hα) (half.leafCount.add hm)
    (fun i => ((HtOn.elem _).mul (center i)).mono fun _ ⟨j, e⟩ => ⟨_, _, rfl, ⟨_, j, rfl⟩, e⟩) (by poly)

private theorem filtered_record (hz : PolyIdx Γ ι κ) (hle : PolyLe Γ 𝒜) (hC : Poly Γ C) (hF : Poly Γ F)
    (hχ : Poly Γ χ) : Poly Γ fun i => (C i).record .univ (F i) (χ i) :=
  have index := hz.idx_𝒜
  lam index (mk (filtered_half hk.weaken hz.weaken hle.weaken hC.weaken (by poly) hF.weaken hχ.weaken var)
    (mk (by poly) (filtered_terms hk.weaken hz.weaken hle.weaken hC.weaken (by poly) (by poly) hF.weaken hχ.weaken)))

variable (hz : PolyIdx Γ ι κ) (hC : Poly Γ C) (hB : Poly Γ B)
include hz hC hB
omit [∀ i, Enc.Injective (ι i)]

omit [∀ i, Fintype (ι i)] [∀ i, Fintype (𝒜 i)] [∀ i, LinearOrder (𝒜 i)] [∀ i α, Fintype (κ i α)]
  [∀ i α, DecidableEq (κ i α)] [∀ i α, Enc.Injective (κ i α)] hk hC in
private theorem enum_mem : PolyEnum Γ fun i => B i := .subtype hz.idx_𝒜 (finset_mem var hB.weaken)

omit [∀ i, Fintype (ι i)] [∀ i, Fintype (𝒜 i)] [∀ i, LinearOrder (𝒜 i)] [∀ i α, DecidableEq (κ i α)] hk hC in
private theorem curry {w : ∀ i, (Σ α : B i, κ i α) → EN (k i)} (hw : Poly Γ w) :
    Poly Γ fun i (α : B i) j => w i ⟨α, j⟩ := by
  refine resize (lam (enum_mem hz hB) (lam (hz.weaken.idx_κ var.val)
    (app (f := fun p : ((Γ.all fun i => B i).all fun p => κ p.1 p.2.1).ι => w p.1.1) hw.weaken.weaken
      (sigma_mk (τ := fun (p : ((Γ.all fun i => B i).all fun p => κ p.1 p.2.1).ι) (α : B p.1.1) => κ p.1.1 α)
        var.weaken var)))) ((hz.snd.leafCount.add hw.leafCount).of_le fun i => ?_)
  grw [← leafCount_restrict_le (· ∈ B i), ← sum_leafCount_le (w i)]
  simp only [leafCount_fun (δ := fun α : B i => κ i α → EN (k i)), leafCount_fun (δ := fun α : B i => List (κ i α)),
    leafCount_fun (δ := fun _ => EN (k i)), Enumeration.sum_map_list, Finset.sum_add_distrib, Fintype.sum_sigma,
      add_assoc,
      le_refl]

omit [∀ i, Fintype (𝒜 i)] [∀ i, LinearOrder (𝒜 i)] in
/-- The group `⨁ Σ_α^∨` in the proof of Lemma D.3, by Lemma C.6 (a). -/
private theorem duals [∀ i, DecidableEq (Σ α : B i, κ i α)] :
    Poly Γ fun i => QL.directSumOfIdeals fun q : Σ α : B i, κ i α => (((C i).L q.1).ideal q.2)⁻¹ :=
  have hκ : PolyEnum Γ fun i => Σ α : B i, κ i α := .sigma (enum_mem hz hB) (hz.weaken.idx_κ var.val)
  have hq : Poly (Γ.all fun i => Σ α : B i, κ i α) fun p => p.2.1 := var
  idealPi hk hκ (lam hκ (Poly.ideal_inv hk.weaken ((LatData.poly_ideal (NLat.poly_data
    ((Filtered.poly_L hC).weaken.app hq.sigma_fst.val))).app hq.sigma_snd))) fun _ _ => inv_ne_zero (NLat.ne _ _)

omit [∀ i, Fintype (ι i)] [∀ i α, Fintype (κ i α)] [∀ i α, DecidableEq (κ i α)] [∀ i α, Enc.Injective (κ i α)] hC in
private theorem extend {w : ∀ i (α : B i), κ i α → EN (k i)} (hw : Poly Γ w) :
    Poly Γ fun i => Filtered.extend (B i) (w i) := by
  have zero := pi_zero hz.idx_fibres (en_one hk).ring_zero.weaken
  refine resize (lam hz.idx_𝒜 (dite (finset_mem var hB.weaken)
    (hw.weaken.weakenSub.app (Poly.weakenSub var).subtypeMk) zero.weakenSub))
    (((lam (f := fun i α => (0 : κ i α → EN (k i))) hz.idx_𝒜 zero).leafCount.add hw.leafCount).of_le fun i => ?_)
  have term α : QL.leafCount (Filtered.extend (B i) (w i) α) ≤
      QL.leafCount (0 : κ i α → EN (k i)) + if h : α ∈ B i then QL.leafCount (w i ⟨α, h⟩) else 0 := by
    unfold Filtered.extend
    split <;> simp
  rw [leafCount_fun, leafCount_fun, leafCount_fun (w i), Enumeration.sum_map_list, Enumeration.sum_map_list,
    Enumeration.sum_map_list, add_assoc]
  grw [Finset.sum_le_sum fun α _ => term α, Finset.sum_add_distrib,
    ← Finset.sum_attach_eq_sum_dite (B i) fun α => QL.leafCount (w i α)]
  gcongr
  exact le_add_left le_rfl

omit [∀ i, Fintype (𝒜 i)] [∀ i, LinearOrder (𝒜 i)] [∀ i α, Enc.Injective (κ i α)] hk in
private theorem filtered_restrict : Poly Γ fun i => (C i).restrict (B i) :=
  have part {δ : ∀ i, 𝒜 i → Type} [∀ i α, Enc (δ i α)] {f : ∀ i α, δ i α} (hf : Poly Γ f) :
      Poly Γ fun i (α : B i) => f i α :=
    (lam (f := fun i (α : B i) => f i α) (enum_mem hz hB) (hf.weaken.app var.val)).resize
      (hf.leafCount.of_le fun i => leafCount_restrict_le _ (f i))
  Filtered.poly_of (part (Filtered.poly_L hC)) (part (Filtered.poly_lift hC)) (part (Filtered.poly_theta hC))
    (part (Filtered.poly_compMat hC))

end Poly

/-- Proof of D.3: Lemma C.5, for the map `L` on the indices in `B`, the group `⨁ Σ_α^∨` and `c = 0`, bounds the
functionals that have passed their tests. -/
private theorem small_passed (hz : PolyIdx Γ ι κ) (hC : Poly Γ C) (hT : Poly Γ T) (hρ : Poly Γ ρ) (hF : Poly Γ F)
    (tri : ∀ i, (C i).Triangular) : Small Γ (fun i => ∀ α, κ i α → EN (k i)) fun i χ =>
      ∃ B, (C i).Passed (T i) B (ρ i) (F i) χ ∧ ∀ α ∉ B, χ α = 0 := by
  have all := Poly.card_all hz
  have comp := (Filtered.poly_compMat hC).leafCount
  have pairs := (hz.idx_ι.prod hz.idx_ι).card_bd
  have lift := (Filtered.poly_lift hC).leafCount
  have ht_forms := all.add (((comp.add hF.leafCount).add pairs).add lift)
  have ht_passL :=
    all.add (((comp.add (hz.idx_𝒜.card_bd.add (all.add (Filtered.poly_theta hC).leafCount))).add pairs).add lift)
  let Δ := Γ.all fun i => Finset (𝒜 i)
  have hB : Poly Δ fun p => p.2.1 := .var
  have hκ : PolyEnum Δ fun p => Σ α : p.2.1, κ p.1 α :=
    .sigma (Poly.enum_mem hz.weaken hB) (hz.weaken.weaken.idx_κ Poly.var.val)
  have eq (p : Δ.ι) (x) : LinearMap.toMatrix' ((C p.1).passL p.2.1) *ᵥ x = _ := LinearMap.toMatrix'_mulVec ..
  have tested := Small.tested hk.weaken ((ht_forms.add (hρ.leafCount.add hT.leafCount)).add (.const 2)).weaken hκ
    ((Poly.enum_mem hz.weaken hB).prod ((hz.idx_ι.sum hz.idx_ι).prod (hz.idx_ι.sum hz.idx_ι)).weaken).card_bd
      ht_passL.weaken
    (fun p => Filtered.ht_passL (.of_leafCount _) Filtered.htComp (Poly.card_fibre p.1) (.of_leafCount _) p.2.1)
    (Poly.zb (.duals hk.weaken hz.weaken hC.weaken hB)).bits_bd
    fun p => funext (eq p) ▸ (tri p.1).passL_injective
  have families := tested.image (f := fun (p : Δ.ι) w => Filtered.extend p.2.1 fun α j => w ⟨α, j⟩)
    (.extend hk.weaken⁺ hz.weaken⁺ hB.weaken (.curry hz.weaken⁺ hB.weaken .var))
  refine (Small.bind (.of_le hz.idx_𝒜.leafCount fun _ _ _ => leafCount_finset_le_enum _) families).mono ?_
  rintro i χ ⟨B, h, zero⟩
  have extended : χ = Filtered.extend B fun α j => χ α j := funext fun α => by
    unfold Filtered.extend
    split <;> simp [*]
  have member (q : Σ α : B, κ i α) : χ q.1 q.2 ∈ (((C i).L q.1).ideal q.2)⁻¹ := by
    simpa [NLat.data] using ((C i).L q.1).data.mem_dualMod_iff.1 (((C i).L q.1).lat_data ▸ (h q.1 q.1.2).mem) q.2
  refine ⟨B, trivial, fun q => χ q.1 q.2,
    ⟨(span_int_zb (fg_directSumOfIdeals _)).ge (mem_directSumOfIdeals.2 member), 0, fun _ _ => by simp, ?_⟩, extended⟩
  · have forms := Filtered.htOn_hatLift_comp (C := C i) (.of_leafCount _) Filtered.htComp (Poly.card_fibre i)
      (Ht.of_leafCount (F i))
    rw [sub_zero, eq]
    refine (h.placeLe_passL (a :=
      2 ^ leafCount (ρ i)) (tri i) (by positivity) (placeLe_uncurry_leafCount _) (fun β => ?_)
      fun w q => forms.abs_le ⟨_, _, _, _, fun a b => ⟨a, b, rfl⟩, rfl⟩ w).mono ?_
    · exact_mod_cast rat_abs_le_of_leafCount (leafCount_apply_le (ρ i) β)
    · have sum (a b : ℕ) : (2 ^ a + 2 * 2 ^ b : ℝ) ≤ 2 ^ (a + b + 2) := by
        rw [pow_add, pow_add]
        nlinarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := a), one_le_pow₀ (one_le_two (α := ℝ)) (n := b)]
      rw [mul_assoc 2, ← pow_add]
      exact sum ..

omit [∀ i, Enumeration (𝒜 i)] [∀ i, Enc (𝒜 i)] [∀ i, Enc.Injective (𝒜 i)] in
/-- Lemma D.3, for families of situations in which `F*`, `T` and the data for the `α ∈ ℬ` are given. After the
randomized roundings at the members of any initial segment `u` of `ℬ` (`Filtered.Carried.step`), the `χ_α` have
polynomially many bits, and so have the centers (`Filtered.center_restrict`) and the partial sums. The lists `hz` of the
indices follow from `hT` and `hC` (`Poly.filtered_idx`); they are named apart from the sizes. -/
theorem Small.record [∀ i, Enumeration (B i)] [∀ i, Enc (B i)] [∀ i, Enc.Injective (B i)]
    (hz : PolyIdx Γ ι fun i (α : B i) => κ i α) (hle : PolyLe Γ fun i => B i) (hF : Poly Γ F) (hT : Poly Γ T)
    (hC : Poly Γ fun i => (C i).restrict (B i))
    (hρ : Poly Γ fun i (α : B i) => ρ i α) (valid : ∀ i, (C i).Valid (M i)) :
    let P i (s : ∀ α : B i, κ i α → EN (k i)) := ∃ u v χ, (B i).sort (· ≤ ·) = u ++ v ∧
      (C i).Inv (T i) (ρ i) (B i) (F i) u χ ∧ s = fun α : B i => χ α
    Small Γ _ P ∧ Small Γ _ fun i r => ∃ s, P i s ∧ r = ((C i).restrict (B i)).record .univ (F i) s :=
  have h := (small_passed hk hz hC hT hρ hF fun i => (valid i).triangular.restrict).mono
    fun _ _ ⟨_, _, _, e, h, r⟩ => r ▸ ⟨_, h.passed e, fun α hα => h.2 α (by simpa using hα)⟩
  ⟨h, h.image (.filtered_record hk.weaken hz.weaken hle.weaken hC.weaken hF.weaken .var)⟩

variable (hz : PolyIdx Γ ι κ) (hle : PolyLe Γ 𝒜) (hC : Poly Γ C) (hT : Poly Γ T) (hρ : Poly Γ ρ)
  (valid : ∀ i, (C i).Valid (M i))
include hz hle hC hT hρ valid

/-- Proof of D.4, Step 2: the bit lengths of the `χ_α` and of the partial sums are bounded in Lemma D.3. -/
theorem Small.carried (hB : Poly Γ B) (hF : Poly Γ F) :
    Small Γ (fun i => (∀ α, κ i α → EN (k i)) × Matrix (ι i) (ι i) (EN (k i)) × Matrix (ι i) (ι i) (EN (k i)))
      fun i s => ∃ u v, (B i).sort (· ≤ ·) = u ++ v ∧ (C i).Carried (T i) (ρ i) (B i) (F i) u s := by
  have h := Poly.enum_mem hz hB
  have order : PolyLe Γ fun i => B i :=
    have pair : PolyLe ((Γ.all fun i => B i).all fun p => B p.1) fun p => 𝒜 p.1.1 := hle.weaken⁺
    .lam h (.lam h.weaken (Poly.enum_le pair Poly.var.weaken.val Poly.var.val :))
  have lists : PolyIdx Γ ι fun i (α : B i) => κ i α := hz.fst.mk
    ((Poly.lam (f := fun i (α : B i) => (Enumeration.list : List (κ i α))) h (hz.weaken.idx_κ Poly.var.val)).resize
      (hz.snd.leafCount.of_le fun i => leafCount_restrict_le _ fun α => (Enumeration.list : List (κ i α))))
  obtain ⟨functionals, sums⟩ := record hk lists order hF hT (.filtered_restrict hz hC hB) (hρ.restrict h) valid
  have families := functionals.image (f := fun i => Filtered.extend (B i)) (.extend hk.weaken hz.weaken hB.weaken .var)
  have zero : Poly Γ fun i => (0 : Matrix (ι i) (ι i) (EN (k i))) := by poly
  have terms := sums.of_leafCount_le (P := fun i X => ∃ u v χ α,
    (B i).sort (· ≤ ·) = u ++ v ∧ (C i).Inv (T i) (ρ i) (B i) (F i) u χ ∧
      X = (((C i).restrict (B i)).record .univ (F i) (fun α => χ α) α).2)
    fun i _ ⟨u, v, χ, α, e, inv, eq⟩ => ⟨_, ⟨_, ⟨u, v, χ, e, inv, rfl⟩, rfl⟩,
      le_trans (eq ▸ Nat.le_add_left ..) (leafCount_apply_le _ α)⟩
  refine (families.prod ((zero.mk zero).small.or terms)).mono ?_
  rintro i s ⟨u, v, e, inv, form, sum⟩
  refine ⟨⟨_, ⟨u, v, s.1, e, inv, rfl⟩, funext fun α => ?_⟩, ?_⟩
  · unfold Filtered.extend
    split
    · rfl
    · exact inv.2 α fun hα => ‹¬_› ((Finset.mem_sort (· ≤ ·)).1 (e ▸ List.mem_append_left _ hα))
  · obtain rfl | ⟨u, α, rfl⟩ := u.eq_nil_or_concat'
    · exact .inl (Prod.ext (by simpa [Filtered.rounded] using form) (by simpa using sum))
    · exact .inr ⟨_, v, s.1, _, e, inv, (Prod.ext form sum).trans (Filtered.sum_prefix (by simpa using e))⟩

variable (ha : Poly Γ a) (symm : ∀ i, (T i).IsSymm) (sharp : Poly Γ fun i => QL.sharp (EN (k i)))
include ha symm sharp

/-- Proposition D.4 for Lemma 19.5. -/
@[poly] theorem Feas.roundAlong (hB : Poly Γ B) (hF : Poly Γ F) :
    Feas Γ (fun _ => baseAns cs) fun i => (C i).roundAlong (T i) (a i) (ρ i) (B i) (F i) := by
  have index := hz.idx_𝒜
  have fibres := hz.idx_fibres
  have double : Poly Γ fun i => fromBlocks (T i) 0 0 (T i) := by poly
  have half : Poly Γ fun i => (2⁻¹ : EN (k i)) := by poly
  refine .forEach (fun i => (C i).Carried (T i) (ρ i) (B i) (F i)) (fun i => (C i).carried_nil ..)
    (fun i _ _ _ _ e h => (h.step _ _ (a i) _ _ _ (symm i) e).sure.of_top) (.carried hk hz hle hC hT hρ valid hB hF) ?_
    (.mk (.lam ?_ (.pi_zero hz.idx_fibres ?_)) (.mk ?_ ?_)) ?_
  all_goals poly [Filtered.roundStep]

@[poly] theorem Feas.orders (hB : Poly Γ B) (hF : Poly Γ F) :
    Feas Γ (fun _ => baseAns cs) fun i => (C i).orders (T i) (a i) (ρ i) (B i) (F i) := by poly [Filtered.orders]

/-- Proposition D.4 for Corollary 19.6. -/
@[poly] theorem Feas.sqrtStep {X : Γ.ι → ℚ} (hX : Poly Γ X) :
    Feas Γ (fun _ => baseAns cs) fun i => (C i).sqrtStep (T i) (a i) (ρ i) (X i) := by
  have index := hz.idx_𝒜
  poly [Filtered.sqrtStep]

end Roundings

/-! ## The square-root step on `L_ν` -/

open Shape Square Maps

/-- The output is a form of the kind that loops pass on; its bound is `5 rk L_ν` times a power of two. -/
theorem Square.root_tidy {k δ : ℕ} {U : LatData (EN k) (Fin δ)} {ν : Shape δ}
    {c : ∀ α : Path ν ν, MForm (EN k) (SST α.shape)} : Sure ⊤ (root U ν c) (U.weylN ν).Tidy := by
  refine (plain_rootText U).sure_bind
    (.step_bind (.step_bind (.step_bind (.bind (P := ⊤) (fun _ _ => trivial) fun F _ => .step ?_))))
  refine ⟨⟨5 * Fintype.card (SST ν), simExp (16 * (∑ α, rootRho c α : ℚ)) - 2, by omega, ?_⟩,
    .inl rfl⟩
  delta rootRho
  simp only [MForm.ofForm, nearX, simeq, zpow_sub₀ (two_ne_zero (α := ℚ))]
  push_cast; ring

derive_poly mRoot given unary δ

variable {δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))}
  {c : ∀ i, ∀ α : Path (ν i) (ν i), MForm (EN (k i)) (SST α.shape)} (hν : Poly Γ ν) (hk : PolyU Γ fun i => 2 ^ k i)
include hν hk

theorem Poly.rootRho (family : Family Γ fun i => Path.R (ν := ν i) (ν' := ν i)) (h0 : ∀ i, ν i ≠ 0)
    (eps : Poly Γ fun i => Square.epsRootSq (ν := ν i)) (hc : Poly Γ c) (pos : ∀ i α, 0 < (c i α).s) :
    Poly Γ fun i => rootRho (c i) :=
  have rank := PolyU.shape_rank hν
  have logs : PLog (Γ.all fun i => Path (ν i) (ν i)) fun p => √(Square.epsRootSq p.2.1) :=
    (PBdR.log_epsRoot family.base.bd_rank.weaken (fun p => h0 p.1) family.base.bd_cols.weaken fun p => p.2.1).congr
      fun _ => by simp only [sqrt_epsRootSq]
  Poly.lam family.index (Poly.nearRho (by poly) (by poly) (fun _ => ⟨Nat.one_le_two_pow, one_le_mRoot ..⟩)
    (eps.weaken.app var) logs (by poly) fun _ => ⟨epsRootSq_pos _, pos ..⟩)

omit hν in
/-- The square-root step and the output, from the data of D.1 and the numbers `ϱ_α`. -/
private theorem Feas.root_step (family : Family Γ fun i => Path.R (ν := ν i) (ν' := ν i))
    (space : Poly Γ fun i => rootFiltered (U i) (varpi (Path.R (ν := ν i) (ν' := ν i)) (EN (k i))))
    (hT : Poly Γ fun i => ssForm (ν i) (U i).T) (hc : Poly Γ c) (hρ : Poly Γ fun i => rootRho (c i))
    (sharp : Poly Γ fun i => QL.sharp (EN (k i))) :
    Feas Γ (fun _ => baseAns cs) fun i => (Alg.step [21, 14, 2] (nearX (∑ α, rootRho (c i) α))).bind fun X =>
      ((rootFiltered (U i) (varpi Path.R _)).sqrtStep (ssForm (ν i) (U i).T) (c i) (rootRho (c i)) X).bind fun F =>
        .step [21, 14, 3] (MForm.ofForm F (ssForm (ν i) (U i).T) (5 / 4 * X * Fintype.card (SST (ν i)))) := by
  have hι := family.base.enum
  have index : PolyIdx Γ (fun i => SST (ν i)) fun i (α : Path (ν i) (ν i)) => SST α.shape :=
    hι.mk (family.idx.lam family.shape.enum)
  refine step_share (Poly.nearX (by poly) fun _ => Finset.sum_pos (fun α _ => simeq_pos _) Finset.univ_nonempty)
    fun hx => ?_
  exact (Feas.sqrtStep hk.weaken index.weaken family.table.weaken space.weaken hT.weaken hρ.weaken
    (fun _ => valid_rootFiltered _ (isProj_varpi (decompHyp_path _ _).hom _)) hc.weaken
    (fun p => ((U _).weyl _).pos.isSymm) sharp.weaken hx).bind (by poly)

omit hν hk in
/-- The paths and the tableaux are read off the data of D.1 and the given forms. -/
private theorem Maps.Family.ofData (family : Family Γ fun i => Path.R (ν := ν i) (ν' := ν i))
    (space : Poly Γ fun i => rootFiltered (U i) (varpi (Path.R (ν := ν i) (ν' := ν i)) (EN (k i))))
    (hT : Poly Γ fun i => ssForm (ν i) (U i).T) (hc : Poly Γ c) : Family Γ fun i => Path.R (ν := ν i) (ν' := ν i) :=
  family.relist (family.idx.indexing (Filtered.poly_L space)) (family.base.indexing hT)
    (family.shape.indexing (MForm.poly_φ hc.member))

omit hk in
private theorem Poly.epsRootSq_all (paths : Idx Γ fun i => Path (ν i) (ν i)) :
    Poly Γ fun i => Square.epsRootSq (ν := ν i) := paths.lam (Poly.epsRootSq hν.weaken .var)

/-- The lines after the data of D.1: the forms are listed along the paths, then the numbers `ε_α²` and `ϱ_α`. -/
private theorem Feas.root_numbers (family : Family Γ fun i => Path.R (ν := ν i) (ν' := ν i))
    (space : Poly Γ fun i => rootFiltered (U i) (varpi (Path.R (ν := ν i) (ν' := ν i)) (EN (k i))))
    (hT : Poly Γ fun i => ssForm (ν i) (U i).T) (forms : Poly (Γ.all fun i => Path (ν i) (ν i)) fun p => c p.1 p.2.1)
    (h0 : ∀ i, ν i ≠ 0) (maj : ∀ i α, ((U i).weylN α.shape).IsMajorized (c i α))
    (sharp : Poly Γ fun i => QL.sharp (EN (k i))) :
    Feas Γ (fun _ => baseAns cs) fun i => (Alg.step [104, 1, 1, 7] Square.epsRootSq).bind fun e =>
      (Alg.step [21, 14, 1] fun α => nearRho (2 ^ k i) (mRoot (δ i) (ν i).cols) (e α) (c i α).s).bind fun ρ =>
        (Alg.step [21, 14, 2] (nearX (∑ α, ρ α))).bind fun X =>
          ((rootFiltered (U i) (varpi Path.R _)).sqrtStep (ssForm (ν i) (U i).T) (c i) ρ X).bind fun F =>
            .step [21, 14, 3] (MForm.ofForm F (ssForm (ν i) (U i).T) (5 / 4 * X * Fintype.card (SST (ν i)))) := by
  have hc : Poly Γ c := (family.idx.indexing (Filtered.poly_L space)).lam forms
  replace family := family.ofData space hT hc
  kept eps := Computed.step (Poly.epsRootSq_all hν family.idx)
  kept hρ := Computed.step (Poly.rootRho hν hk family h0 eps hc fun _ α => (maj _ α).s_pos)
  exact root_step hk family space hT hc hρ sharp

/-- Proposition D.4 for Proposition 21.14. -/
theorem Feas.root (hX : PBd Γ fun i => room (δ i) (2 * (ν i).cols)) (hU : Poly Γ U)
    (forms : Poly (Γ.all fun i => Path (ν i) (ν i)) fun p => c p.1 p.2.1) (h0 : ∀ i, ν i ≠ 0)
    (maj : ∀ i α, ((U i).weylN α.shape).IsMajorized (c i α))
    (sharp : Poly Γ fun i => QL.sharp (EN (k i))) :
    Feas Γ (fun _ => baseAns cs) fun i => root (U i) (ν i) (c i) := by
  have family := Maps.Family.path hν hX
  kept data := Computed.rootText hν hk hX hU
  exact root_numbers hν hk family data.fst data.snd forms h0 maj sharp

end QL
