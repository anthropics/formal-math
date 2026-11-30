/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LS19.Order.ModulesPoly
public import QL.Cited.LS19.Lattice.Spectrum
import QL.Algebra.Ring.Integers
import QL.NumberField.Order.Embeddings

/-! # Ideals of a CM-order and their prime ideals: polynomial time -/

public section

namespace QL.LS

open Module Submodule TableAlg

section One

variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] {𝔞 : Ideal (order K)} {p : ℕ}

/-- The ideal `𝔞` contains a positive integer of at most `ν` bits. -/
@[expose] def Contains (ν : ℕ) (𝔞 : Ideal (order K)) : Prop := ∃ q : ℕ, q ∈ Set.Ioc 0 (2 ^ ν) ∧ (q : order K) ∈ 𝔞

theorem Contains.mono {ν ν' : ℕ} {𝔞 : Ideal (order K)} (h : Contains ν 𝔞) (le : ν ≤ ν') : Contains ν' 𝔞 :=
  h.imp fun _ hq => ⟨⟨hq.1.1, hq.1.2.trans (Nat.pow_le_pow_right two_pos le)⟩, hq.2⟩

theorem contains_twoIdeal : Contains (rank K + 1) (twoIdeal K) :=
  ⟨_, ⟨Nat.two_pow_pos _, le_rfl⟩, Ideal.subset_span (by simp)⟩

/-- The element with the given coordinates in the basis of the order. -/
private noncomputable def point : Vec (rank K) →ₗ[ℤ] K :=
  (order K).subtype.toAddMonoidHom.toIntLinearMap ∘ₗ (el (basisZ K)).toLinearMap

private theorem grp_radical (hp : p.Prime) (mem : (p : order K) ∈ 𝔞) : grp (toFrac 𝔞.radical) =
    (radLat (tab (basisZ K)) p ((grp (toFrac 𝔞)).comap point)).map point := by
  have radical {x} : x ∈ radLat (tab (basisZ K)) p ((grp (toFrac 𝔞)).comap point) ↔ el (basisZ K) x ∈ 𝔞.radical :=
    (mem_radLat hp mem fun _ => coe_mem_toFrac).trans (mem_radical_iff_pow (basisZ K) hp mem).symm
  ext x
  refine ⟨fun ⟨a, ha, eq⟩ => ?_, fun ⟨y, hy, eq⟩ => ⟨_, radical.1 hy, eq⟩⟩
  obtain ⟨y, rfl⟩ := (el (basisZ K)).surjective a
  exact ⟨y, radical.2 ha, eq⟩

private theorem colon_toFrac (𝔞 𝔟 : Ideal (order K)) : (toFrac 𝔞).colon (toFrac 𝔟) = 𝔞.colon 𝔟 := by
  ext a
  simp only [mem_colon, SetLike.mem_coe]
  refine ⟨fun h b hb => coe_mem_toFrac.1 (h b (coe_mem_toFrac.2 hb)), ?_⟩
  rintro h _ ⟨b, hb, rfl⟩
  exact coe_mem_toFrac.2 (h b hb)

private theorem grp_torsionOf (η : order K) : grp (toFrac (Ideal.torsionOf (order K) (order K) η)) =
    grp (1 : Submodule (order K) K) ⊓ LinearMap.ker (LinearMap.mulLeft ℤ (η : K)) := by
  ext x
  refine ⟨?_, fun ⟨integral, h⟩ => ⟨⟨x, mem_one_iff.1 integral⟩, Subtype.ext ((mul_comm ..).trans h), rfl⟩⟩
  rintro ⟨a, ha, rfl⟩
  exact ⟨mem_one_iff.2 a.2, (mul_comm ..).trans (congrArg Subtype.val ha)⟩

/-- The annihilator of `η` consists of the integer points of the kernel of the multiplication by `η`. -/
private theorem abs_zBasis_torsionOf_le (η : order K) (j l) :
    |qcoord (zBasis (grp (toFrac (Ideal.torsionOf (order K) (order K) η))) j) l| ≤
      2 ^ (0 + 2 * kerHt (rank K) (3 * leafCount (η : K)) + rank K) := by
  refine ZNear.refl.abs_zBasis_le_of_ker (fg_grp (fg_toFrac _)) (TableAlg.ht_leftMulMatrix (η : K)) (fun x => ?_) j l
  rw [grp_torsionOf]
  refine and_congr (mem_one_iff.trans mem_order_iff) ?_
  rw [show qcoord x = coordQ x from rfl, ← QL.equivFun_mul, map_eq_zero_iff _ (LinearEquiv.injective _)]
  rfl

/-- `n²` entries of this height take at most `B (36 a + 9)` bits if `n³ ≤ B`. -/
private theorem cells_mul_kerHt_le {n a B : ℕ} (cube : n ^ 3 ≤ B) (le : n ≤ a) :
    n ^ 2 * (0 + (0 + 2 * kerHt n (3 * a) + n) + 2) ≤ B * (36 * a + 9) := by
  have square : n ^ 2 ≤ n ^ 3 := n.eq_zero_or_pos.elim (by simp [·]) (Nat.pow_le_pow_right · (by decide))
  unfold kerHt
  nlinarith [Nat.mul_le_mul_right a cube, Nat.mul_le_mul cube le, Nat.mul_le_mul_right a (square.trans cube)]

private theorem ringChar_le (𝔞 : Ideal (order K)) : ringChar (order K ⧸ 𝔞) ≤ cardQuot 𝔞 := by
  have mem {q : ℕ} : (q : order K) ∈ 𝔞 ↔ ringChar (order K ⧸ 𝔞) ∣ q := by
    rw [← ringChar.spec, ← map_natCast (Ideal.Quotient.mk 𝔞), Ideal.Quotient.eq_zero_iff_mem]
  obtain zero | pos := (ringChar (order K ⧸ 𝔞)).eq_zero_or_pos
  · exact zero.trans_le (Nat.zero_le _)
  · exact Nat.le_of_dvd (cardQuot_ne_zero pos (mem.2 dvd_rfl)).pos (mem.1 (natCast_cardQuot_mem 𝔞))

private theorem finrank_quotient_eq (𝔞 : Ideal (order K)) :
    finrank ℤ (order K ⧸ 𝔞) = rank K - finrank ℤ (grp (toFrac 𝔞)) := by
  have same : finrank ℤ (𝔞.restrictScalars ℤ) = finrank ℤ (grp (toFrac 𝔞)) :=
    (equivMapOfInjective (order K).subtype.toAddMonoidHom.toIntLinearMap Subtype.val_injective _).finrank_eq
  exact Nat.eq_sub_of_add_eq (same ▸ quotRank_add 𝔞)

private theorem ringChar_quotient_eq (𝔞 : Ideal (order K)) : ringChar (order K ⧸ 𝔞) =
    (grp (toFrac 𝔞)).toAddSubgroup.relIndex (span ℤ {(1 : K)}).toAddSubgroup := by
  have multiples : (span ℤ {(1 : K)}).toAddSubgroup =
      (AddSubgroup.zmultiples (1 : order K)).map (order K).subtype.toAddMonoidHom := by
    rw [AddMonoidHom.map_zmultiples, span_singleton_toAddSubgroup_eq_zmultiples]
    rfl
  have kernel : 𝔞.toAddSubgroup = (Ideal.Quotient.mk 𝔞).toAddMonoidHom.ker := by
    ext a
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  rw [multiples]
  refine .trans ?_ (AddSubgroup.relIndex_map_map_of_injective (f := (order K).subtype.toAddMonoidHom) 𝔞.toAddSubgroup _
    Subtype.val_injective).symm
  rw [kernel, AddSubgroup.relIndex_ker, AddMonoidHom.map_zmultiples, Nat.card_zmultiples]
  exact CharP.eq _ (ringChar.charP _) (CharP.addOrderOf_one _)

end One

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
  [∀ i, CMOrder (K i)] {𝔞 𝔟 : ∀ i, Ideal (order (K i))} {a : ∀ i, order (K i)} {p k : Γ.ι → ℕ}

/-- An ideal that contains a small positive integer is small. -/
theorem small_ideal (h1 : Poly Γ fun i => (1 : K i)) {m : Γ.ι → ℕ} (hm : PBd Γ m) :
    Small Γ (fun i => Ideal (order (K i))) fun i => Contains (m i) := by
  refine (small_frac h1 (bd_dim h1) (bd_cells h1 hm)).of_leafCount_le fun i 𝔞 ⟨q, hq, mem⟩ =>
    ⟨toFrac 𝔞, ⟨q, hq.1, hq.2, ?_, fun a ha => ?_⟩, le_rfl⟩
  · rintro _ ⟨a, -, rfl⟩
    exact nsmul_mem (S := orderGrp (K i)) a.2 q
  · simpa using coe_mem_toFrac.2 (𝔞.mul_mem_right ⟨a, ha⟩ mem)

/-- The ideals above an ideal of finite index are small. -/
theorem small_ideal_above (h𝔞 : Poly Γ 𝔞) (finite : ∀ i, cardQuot (𝔞 i) ≠ 0) :
    Small Γ (fun i => Ideal (order (K i))) fun i 𝔟 => 𝔞 i ≤ 𝔟 :=
  (small_ideal (poly_one_of_ideal h𝔞) (poly_cardQuot h𝔞).leafCount).mono fun i _ le =>
    ⟨_, ⟨Nat.pos_of_ne_zero (finite i), (lt_two_pow_leafCount _).le⟩, le (natCast_cardQuot_mem _)⟩

@[poly] theorem poly_ideal_top (h1 : Poly Γ fun i => (1 : K i)) : Poly Γ fun i => (⊤ : Ideal (order (K i))) :=
  poly_of_toFrac ((poly_frac_one h1).congr fun _ => (IsLocalization.coeSubmodule_top _).symm)

@[poly] theorem poly_ideal_span (ha : Poly Γ a) : Poly Γ fun i => Ideal.span {a i} :=
  poly_of_toFrac ((poly_frac_span (poly_coe ha)).congr
    fun _ => (IsLocalization.coeSubmodule_span_singleton ..).symm)

@[poly] theorem poly_ideal_sup (h𝔞 : Poly Γ 𝔞) (h𝔟 : Poly Γ 𝔟) : Poly Γ fun i => 𝔞 i ⊔ 𝔟 i :=
  poly_of_toFrac ((poly_module_sup (poly_toFrac h𝔞) (poly_toFrac h𝔟) (fun _ => fg_toFrac _) fun _ => fg_toFrac _).congr
    fun _ => (IsLocalization.coeSubmodule_sup ..).symm)

@[poly] theorem poly_ideal_mul (h𝔞 : Poly Γ 𝔞) (h𝔟 : Poly Γ 𝔟) : Poly Γ fun i => 𝔞 i * 𝔟 i :=
  poly_of_toFrac ((poly_frac_mul (poly_toFrac h𝔞) (poly_toFrac h𝔟) (fun _ => fg_toFrac _) fun _ => fg_toFrac _).congr
    fun _ => (IsLocalization.coeSubmodule_mul ..).symm)

@[poly] theorem poly_ideal_colon (h𝔞 : Poly Γ 𝔞) (h𝔟 : Poly Γ 𝔟) : Poly Γ fun i => (𝔞 i).colon (𝔟 i) :=
  have h1 := poly_one_of_ideal h𝔞
  (poly_colon (V := K) .self h1 (poly_toFrac h𝔞) (poly_toFrac h𝔟) (fun _ => fg_toFrac _)
    fun _ => fg_toFrac _).congr fun _ => colon_toFrac ..

@[poly] theorem poly_ideal_le (h𝔞 : Poly Γ 𝔞) (h𝔟 : Poly Γ 𝔟) : Poly Γ fun i => 𝔞 i ≤ 𝔟 i :=
  (poly_module_le (poly_toFrac h𝔞) (poly_toFrac h𝔟) (fun _ => fg_toFrac _) fun _ => fg_toFrac _).congr_iff
    fun _ => toFrac_le_toFrac

@[poly] theorem poly_ideal_mem (ha : Poly Γ a) (h𝔞 : Poly Γ 𝔞) : Poly Γ fun i => a i ∈ 𝔞 i :=
  (poly_module_mem (poly_coe ha) (poly_toFrac h𝔞) fun _ => fg_toFrac _).congr_iff fun _ => coe_mem_toFrac

@[poly] theorem poly_ideal_list_prod {l : ∀ i, List (Ideal (order (K i)))} (h1 : Poly Γ fun i => (1 : K i))
    (hl : Poly Γ l) (finite : ∀ i, ∀ 𝔞 ∈ l i, cardQuot 𝔞 ≠ 0) : Poly Γ fun i => (l i).prod := by
  have norms : Poly Γ fun i => ((l i).map cardQuot).prod := by poly
  have product : Poly Γ fun i => (l i).foldr (· * ·) ⊤ := by
    refine hl.foldr (poly_ideal_top h1) (by poly) ((small_ideal h1 norms.leafCount).mono ?_)
    rintro i _ ⟨u, v, split, rfl⟩
    have pos : 0 < ((l i).map cardQuot).prod :=
      List.prod_pos (List.forall_mem_map.2 fun 𝔞 h => Nat.pos_of_ne_zero (finite i 𝔞 h))
    have le : (l i).prod ≤ v.foldr (· * ·) ⊤ := by
      rw [split, List.prod_append, ← Ideal.one_eq_top, ← List.prod_eq_foldr]
      exact Ideal.mul_le_right
    exact ⟨_, ⟨pos, (lt_two_pow_leafCount _).le⟩,
      le (by simpa using natCast_prod_mem (I := id) fun 𝔞 (_ : 𝔞 ∈ l i) => natCast_cardQuot_mem 𝔞)⟩
  exact product.congr fun _ => by rw [← Ideal.one_eq_top, ← List.prod_eq_foldr]

@[poly] theorem poly_ideal_pow (h𝔞 : Poly Γ 𝔞) (hk : PolyU Γ k) (finite : ∀ i, cardQuot (𝔞 i) ≠ 0) :
    Poly Γ fun i => 𝔞 i ^ k i :=
  (poly_ideal_list_prod (l := fun i => List.replicate (k i) (𝔞 i)) (poly_one_of_ideal h𝔞) (by poly)
    fun i _ h => List.eq_of_mem_replicate h ▸ finite i).congr fun _ => List.prod_replicate ..

@[poly] theorem polyU_finrank_quotient (h𝔞 : Poly Γ 𝔞) : PolyU Γ fun i => finrank ℤ (order (K i) ⧸ 𝔞 i) := by
  have rank_order : PolyU Γ fun i => rank (K i) := (enum_rank (poly_one_of_ideal h𝔞)).un
  simp only [finrank_quotient_eq]
  poly

@[poly] theorem poly_ringChar_quotient (h𝔞 : Poly Γ 𝔞) : Poly Γ fun i => ringChar (order (K i) ⧸ 𝔞 i) :=
  have h1 := poly_one_of_ideal h𝔞
  ((Poly.zrelIndex (poly_grp (poly_toFrac h𝔞)) ((Poly.zspan_list h1.ring_zero (h1.cons .nil)).congr
    fun _ => by simp) (fun _ => fg_grp (fg_toFrac _)) fun _ => fg_span_singleton _).congr
    fun _ => (ringChar_quotient_eq _).symm).resize_small (.nat_le (poly_cardQuot h𝔞)) fun _ => ringChar_le _

section
variable (h1 : Poly Γ fun i => (1 : K i)) (whole : Poly Γ fun i => (1 : Submodule (order (K i)) (K i)))
include h1 whole

private theorem poly_torsionOf (ha : Poly Γ a) : Poly Γ fun i => Ideal.torsionOf (order (K i)) (order (K i)) (a i) := by
  have kernel := Poly.zinf_ker h1.ring_zero (poly_grp whole)
    (f := fun i => LinearMap.mulLeft ℤ (a i : K i)) ((poly_coe ha).weaken.ring_mul .var) fun _ => fg_grp fg_one
  have entries := (h1.leafCount.mul (by poly)).of_le fun i =>
    cells_mul_kerHt_le (TableAlg.dim_pow_le (1 : K i) le_rfl) (TableAlg.dim_le_leafCount (a i : K i))
  exact poly_of_toFrac (poly_of_grp ((kernel.congr fun i => (grp_torsionOf _).symm).resize_small
    (small_basis h1 (bd_dim h1) entries) fun i =>
      ⟨fg_grp (fg_toFrac _), (zDen_toFrac _).le, abs_zBasis_torsionOf_le _⟩))

omit whole in
private theorem poly_radical (h𝔞 : Poly Γ 𝔞) (hp : Poly Γ p) (prime : ∀ i, (p i).Prime)
    (mem : ∀ i, (p i : order (K i)) ∈ 𝔞 i) : Poly Γ fun i => (𝔞 i).radical := by
  have value : Poly (Γ.all fun i => Vec (rank (K i))) fun x => point (K := K x.1) x.2.1 :=
    poly_coe (poly_el h1.weaken .var)
  have lattice : Poly Γ fun i => (grp (toFrac (𝔞 i))).comap point :=
    .zcomap_int (enum_rank h1) (poly_grp (poly_toFrac h𝔞)) value (fun _ => fg_grp (fg_toFrac _)) h1.ring_zero
  have radical := poly_radLat (poly_tab h1) (poly_oneV (poly_tab h1)) hp (fun i => (prime i).ne_zero) lattice
  have image := Poly.int_map (f := fun i => point (K := K i)) h1.ring_zero radical value
  exact (poly_of_toFrac (poly_of_grp (image.congr
    fun i => (grp_radical (prime i) (mem i)).symm))).resize_small (small_ideal h1 hp.leafCount)
    fun i => ⟨_, ⟨(prime i).pos, (lt_two_pow_leafCount _).le⟩, Ideal.le_radical (mem i)⟩

end

@[poly] theorem poly_minSpecOfAtoms (h1 : Poly Γ fun i => (1 : K i)) : Poly Γ fun i => minSpecOfAtoms (K i) := by
  have whole := poly_frac_one h1
  poly [poly_torsionOf, minSpecOfAtoms]

@[poly] theorem poly_maximalOfIdems (h1 : Poly Γ fun i => (1 : K i)) (hp : PolyU Γ p) (prime : ∀ i, (p i).Prime) :
    Poly Γ fun i => maximalOfIdems (K i) (p i) := by
  have whole := poly_frac_one h1
  have multiples : Poly Γ fun i => Ideal.span {(p i : order (K i))} := by poly
  have pair : Poly (Γ.all fun i => Vec (rank (K i))) fun j =>
      Ideal.span {(p j.1 : order (K j.1)), 1 - el (basisZ (K j.1)) j.2.1} :=
    (poly_ideal_sup multiples.weaken (poly_ideal_span (by poly))).congr fun _ => (Ideal.span_insert ..).symm
  have idems_known : Poly Γ fun i => idems (tab (basisZ (K i))) (p i) :=
    poly_idems (poly_tab h1) (poly_oneV (poly_tab h1)) hp fun i => (prime i).ne_zero
  have ideals : Poly Γ fun i => (idems (tab (basisZ (K i))) (p i)).map fun e =>
      (Ideal.span {(p i : order (K i)), 1 - el (basisZ (K i)) e}).radical :=
    idems_known.list_map (poly_radical h1.weaken pair.ofAll hp.toPoly.weaken
      (fun j => prime j.1) fun _ => Ideal.subset_span (by simp))
  poly [maximalOfIdems]

end QL.LS
