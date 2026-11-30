/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Ball.Decoder.Circuit
public import QL.P01.Ball.Decoder.Samples
import QL.P01.Sampler.Dual
import Mathlib.Data.Set.Card.Arithmetic
import QL.P01.Sampler.Sizes

/-! # Theorem 26.1: the numbers in its proof, close points, the inputs of its circuits -/

public section

namespace QL.Ball

open Matrix Crypto QL.Ket QL.Regev QL.Decoder QL.Sampler QL.Sieve

/-! ## The numbers in the proof of part (a) -/

/-- PAPER. Proof of Theorem 26.1 (a): `R = max(10 m, 144 m² + 5m/2) ≤ 147 m²`. -/
theorem listBound_le {m : ℕ} (hm : 1 ≤ m) :
    listBound (1 / (10 * m)) ((12 * m) ^ 2) = max (10 * m : ℚ) (144 * m ^ 2 + 5 / 2 * m) ∧
      listBound (1 / (10 * m)) ((12 * m) ^ 2) ≤ 147 * m ^ 2 := by
  have h : (1 : ℚ) ≤ m := Nat.one_le_cast.2 hm
  have e : listBound (1 / (10 * m)) ((12 * m) ^ 2) = max (10 * m : ℚ) (144 * m ^ 2 + 5 / 2 * m) := by
    unfold listBound
    congr 1 <;> field_simp
    ring
  exact ⟨e, e ▸ max_le (by nlinarith) (by nlinarith)⟩

/-- PAPER. Proof of Theorem 26.1 (a): `q = ⌈240 m^(5/2)⌉`. -/
theorem listDen_eq_ceil {m : ℕ} (hm : 1 ≤ m) :
    listDen m (1 / (10 * m)) ((12 * m) ^ 2) = ⌈240 * (m : ℝ) ^ (5 / 2 : ℝ)⌉₊ := by
  have pos : (0 : ℝ) < m := mod_cast hm
  rw [listDen_eq hm (by positivity) (by positivity), show (5 / 2 : ℝ) = 1 / 2 + (2 : ℕ) by norm_num,
    Real.rpow_add_natCast pos.ne', ← Real.sqrt_eq_rpow]
  push_cast
  rw [Real.sqrt_sq (by positivity)]
  congr 1
  field

/-- This `q` is at most `240 m³`. -/
theorem listDen_le {m : ℕ} (hm : 1 ≤ m) : listDen m (1 / (10 * m)) ((12 * m) ^ 2) ≤ 240 * m ^ 3 := by
  have one : (1 : ℝ) ≤ m := mod_cast hm
  rw [listDen_eq_ceil hm, Nat.ceil_le]
  exact_mod_cast mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (show (5 / 2 : ℝ) ≤ 3 by norm_num))
    (by norm_num : (0 : ℝ) ≤ 240)

/-- PAPER. Proof of Theorem 26.1 (a): `N(r, R)` is nondecreasing in `R`. -/
theorem parN_mono (r : ℕ) {R R' : ℚ} (h₀ : 0 ≤ R) (h : R ≤ R') : parN r R ≤ parN r R' := by
  have hd : (parD r R : ℚ) ≤ parD r R' := by
    have : parLam r R ≤ parLam r R' := Nat.clog_mono_right _ (Nat.ceil_mono (by gcongr))
    unfold parD
    gcongr
  have : parKappa r R ≤ parKappa r R' := Nat.clog_mono_right _ (Nat.ceil_mono (by gcongr))
  have : Nat.clog 2 (16 * parKappa r R * (r + 1)) ≤ Nat.clog 2 (16 * parKappa r R' * (r + 1)) :=
    Nat.clog_mono_right _ (by gcongr)
  unfold parN copies outcomes
  gcongr

variable {m : ℕ}

/-- The hypotheses of Theorem 26.1 on `b`, `(χ_i)` and `ε`. -/
@[sign] structure Given (G X : Matrix (Fin m) (Fin m) ℤ) (ε : ℚ) : Prop where
  pos : 1 ≤ m
  form : Matrix.PosDef G
  short : IsShortDual G X ((12 * m) ^ 2)
  eps_pos : 0 < ε
  eps_le : ε ≤ 1 / 2

theorem _root_.QL.Poly.un_closeBits {Γ : Ctx} {β : Γ.ι → ℕ} (hβ : PolyU Γ β) : PolyU Γ fun i => closeBits (β i) :=
  ((Poly.un_const 4).un_mul hβ).un_add (.un_const 24)

/-! ## Close points -/

section
variable {G W : Matrix (Fin m) (Fin m) ℤ} {ϱ : ℚ} {t : Fin m → ℚ}

/-- There are at most `(2 m + 1) (m + 1) q ≤ 1440 m⁵` points of norm at most one in a coset. -/
private theorem encard_errors_one_le (hm : 1 ≤ m) (hG : Matrix.PosDef G) (hW : IsGsDual G W ((12 * m) ^ 2))
    (t : Fin m → ℚ) :
    (errors G 1 t).encard ≤ (1440 * m ^ 5 : ℕ) := by
  have hτ := slack_oneBits hm le_rfl
  calc _ ≤ (⋃ k ∈ (Finset.univ : Finset (Fin (2 * m + 1))), (· - shifts G k) ''
        errors G (1 - 1 / (10 * m)) (t + shifts G k)).encard := Set.encard_le_encard fun z hz =>
          have ⟨k, hk⟩ := exists_shift hG hm hz
          Set.mem_biUnion (Finset.mem_univ k) ⟨_, hk, add_sub_cancel_right ..⟩
    _ ≤ _ := Finset.set_encard_biUnion_le ..
    _ ≤ _ := Finset.sum_le_card_nsmul _ _ _ fun k _ => (Set.encard_image_le ..).trans
        (encard_errors_le hG hW hτ.pos hτ.le _)
    _ ≤ _ := by
      rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.cast_le, Finset.card_fin]
      exact (Nat.mul_le_mul (by omega : _ ≤ 3 * m) (Nat.mul_le_mul (by omega : _ ≤ 2 * m) (listDen_le hm))).trans_eq
        (by ring)

theorem _root_.QL.Poly.toPoints {Γ : Ctx} {m : Γ.ι → ℕ} {t : ∀ i, Fin (m i) → ℚ} {l : ∀ i, List (Fin (m i) → ℚ)}
    (ht : Poly Γ t) (hl : Poly Γ l) : Poly Γ fun i => toPoints (t i) (l i) :=
  hl.list_map (ht.weaken.fun_map₂ (φ := fun _ (x y : ℚ) => (x - y).num) .var
    (Poly.var.fst.rat_sub Poly.var.snd).rat_num)

private theorem mem_within {v : Fin m → ℤ} : v ∈ within G ϱ t ↔ t - ratV v ∈ errors G ϱ t := by
  have e : quad (ratM G) (t - ratV v) = quad (ratM G) (ratV v - t) := by
    rw [← neg_sub, ← neg_one_smul ℚ, quad_smul_vec, neg_one_sq, one_mul]
  exact ⟨fun h => ⟨⟨-v, by ext; simp [ratV, sub_eq_add_neg]⟩, by rwa [e]⟩, fun h => e.ge.trans h.2⟩

private theorem sub_num {z : Fin m → ℚ} (h : z ∈ errors G ϱ t) : t - ratV (fun i => (t i - z i).num) = z := by
  obtain ⟨⟨y, rfl⟩, -⟩ := h
  ext
  simp [ratV]

private theorem num_sub (v : Fin m → ℤ) : (fun i => (t i - (t - ratV v) i).num) = v := by
  ext
  simp [ratV]

/-- A list decoder yields the close points. -/
theorem Lists.toPoints {μ : PMF (List (Fin m → ℚ))} {ε : ℝ} (L : Lists μ (errors G ϱ t) ε) :
    (∀ l ∈ (μ.map (toPoints t)).support, l.Nodup ∧ ∀ v ∈ l, v ∈ within G ϱ t) ∧
      1 - ε ≤ (μ.map (toPoints t)).prob {l | ∀ v, v ∈ l ↔ v ∈ within G ϱ t} := by
  have close {z} (hz : z ∈ errors G ϱ t) : (fun i => (t i - z i).num) ∈ within G ϱ t :=
    mem_within.2 ((sub_num hz).symm ▸ hz)
  refine ⟨fun l hl => ?_, L.all.trans ?_⟩
  · obtain ⟨l, hl', rfl⟩ := (PMF.mem_support_map_iff ..).1 hl
    have sub := L.subset l hl'
    exact ⟨(L.sorted l hl').1.map_on fun z hz z' hz' e => by rw [← sub_num (sub z hz), e, sub_num (sub z' hz')],
      List.forall_mem_map.2 fun z hz => close (sub z hz)⟩
  · rw [PMF.pr_map]
    refine PMF.pr_mono _ fun l hl v => List.mem_map.trans ⟨?_, fun hv => ⟨_, (hl _).2 (mem_within.1 hv), num_sub v⟩⟩
    rintro ⟨z, hz, rfl⟩
    exact close ((hl z).1 hz)

end

/-! ## Part (a) -/

/-- PAPER. Proof of Theorem 26.1 (a) and (b): the number in the place of `β` in Corollary 27.2 is at least `β` and
bounds the bit length of `R₁² = (12 m)²`. -/
theorem closeBits_spec {m β : ℕ} (le : m ≤ β) : β ≤ closeBits β ∧ leafCount ((12 * m) ^ 2 : ℚ) ≤ closeBits β := by
  have rank : (m : ℚ) ≤ 2 ^ β := by exact_mod_cast le.trans Nat.lt_two_pow_self.le
  unfold closeBits
  refine ⟨by omega, (leafCount_rat_le_of_le (j := 0) (k := (4 + β) * 2) (by norm_cast) ?_).trans_eq (by ring)⟩
  rw [abs_of_nonneg (by positivity), pow_mul, pow_add]
  gcongr
  norm_num

/-- Proof of 26.1 (a): Corollary 27.2 applies with `R₁ = 12 m` and `β'`. -/
theorem Given.input {β : ℕ} {ε : ℚ} {G X : Matrix (Fin m) (Fin m) ℤ} {t : Fin m → ℚ} (h : Given G X ε)
    (bits : leafCount (G, X, t) ≤ β) : Input (closeBits β) ((12 * m) ^ 2) G X t :=
  have le : m ≤ β := (rows_le_leafCount G).trans (le_of_add_le_left bits)
  have ⟨room, radius⟩ := closeBits_spec le
  ⟨h.pos, le.trans room, by have := h.pos; positivity, radius, bits.trans room, h.form, h.short⟩

/-- There are at most `1440 m⁵` lattice points within distance one of `t`. -/
theorem Given.encard_within_le {ε : ℚ} {G X : Matrix (Fin m) (Fin m) ℤ} (h : Given G X ε) (t : Fin m → ℚ) :
    (within G 1 t).encard ≤ (1440 * m ^ 5 : ℕ) :=
  calc _ ≤ ((fun z i => (t i - z i).num) '' errors G 1 t).encard :=
        Set.encard_le_encard fun v hv => ⟨_, mem_within.1 hv, num_sub v⟩
    _ ≤ _ := Set.encard_image_le ..
    _ ≤ _ := encard_errors_one_le h.pos h.form (h.short.isGsDual h.form) t

/-! ## Part (b) -/

/-- `D_{Λ♯,√Σ,c}` on the integers `b(y, e_i)`. -/
@[expose] noncomputable def gaussInts (G : Matrix (Fin m) (Fin m) ℤ) (Sg : Matrix (Fin m) (Fin m) ℚ) (c : Fin m → ℚ) :
    PMF (Fin m → ℤ) := (sharpLaw (realM G) (Sg.map (↑)) fun i => c i).map ints

namespace WideInput

variable {y : WideInput m} {ϱ ε : ℚ} {β : ℕ}

theorem leafCount_parts : leafCount y = leafCount y.G + (leafCount y.X + (leafCount y.H + leafCount y.u)) := rfl

theorem rank_lt (y : WideInput m) : m < leafCount y :=
  ((Enumeration.card_fin m).ge.trans_lt (card_lt_leafCount y.u)).trans_le (by rw [leafCount_parts]; omega)

/-- Three matrices and a vector have at least `14` bits, the least `β` for which `exists_family` lists circuits. -/
theorem le_leafCount (y : WideInput m) (pos : 1 ≤ m) : 14 ≤ leafCount y := by
  have rank := length_lt_leafCount (Enumeration.list : List (Fin m))
  rw [← Enumeration.card, Enumeration.card_fin] at rank
  have square {α : Type} [Enc α] (A : Matrix (Fin m) (Fin m) α) : 4 ≤ leafCount A := by
    rw [leafCount_matrix, Enumeration.card_fin]
    have := Nat.le_mul_of_pos_left (leafCount (Enumeration.list : List (Fin m))) pos
    omega
  linarith [square y.G, square y.X, square y.H, leafCount_enum_le y.u, leafCount_parts (y := y)]

theorem mul_Sg (hG : Matrix.PosDef y.G) : ratM y.G * y.Sg = y.H :=
  mul_nonsing_inv_cancel_left _ _ hG.map_intCast.isUnit_det

theorem mulVec_c (hG : Matrix.PosDef y.G) : ratM y.G *ᵥ y.c = y.u := by
  rw [c, mulVec_inv_cancel _ hG.map_intCast.isUnit_det]

section
variable {G X : Matrix (Fin m) (Fin m) ℤ} {Sg : Matrix (Fin m) (Fin m) ℚ} {c : Fin m → ℚ} (hG : Matrix.PosDef G)
include hG

theorem of_Sg : (of G X Sg c).Sg = Sg := nonsing_inv_mul_cancel_left _ _ hG.map_intCast.isUnit_det

theorem of_c : (of G X Sg c).c = c := by
  rw [WideInput.c, of, inv_mulVec_cancel _ hG.map_intCast.isUnit_det]

end

/-- Proofs of 26.1 (b) and 38.3 (c): Proposition 28.4 applies with `A = Σ⁻¹` and `s = 1`; for `ϱ = 1` its condition is
(Width for radius `1`). -/
theorem valid_draw (hm : 1 ≤ m) (hG : Matrix.PosDef y.G) (h₀ : 1 / 2 ≤ ϱ) (h₁ : ϱ ≤ 1) (hε : SmallEps ε)
    (wide : IntLat.IsWideFor y.G y.Sg ε (ϱ * √(8 * Real.pi))) (bits : leafCount y + leafCount ε ≤ β) :
    (y.draw ϱ ε β).Valid := by
  rw [leafCount_parts] at bits
  have data : leafCount ((1 : ℚ) • y.H) + (leafCount y.u + leafCount ε) ≤ β := by rw [one_smul]; omega
  refine ⟨⟨hm, hG, (mul_Sg hG ▸ wide.posDef : y.H.PosDef), one_pos, ⟨h₀, h₁⟩, hε, data, (Wide.widthFor_iff _).1 ?_⟩,
    Nat.add_le_add_right (Nat.mul_le_mul_left m (le_of_add_le_left (le_of_add_le_left bits))) 2⟩
  dsimp only
  rw [WidthFor, ← mul_Sg hG, cast_mul, topEigen, inv_mul_mul (posDef_realM hG), Rat.cast_one, Real.sqrt_one, mul_one,
    ← mul_assoc 2, show (2 * 14 : ℝ) = 28 by norm_num]
  exact wide.width

/-- Proof of 26.1 (b): `D_{Λ*,1,Σ⁻¹c}(y) = D_{Λ♯,√Σ,c}(y')`, by Lemma 7.1 (a). -/
theorem law_draw (hG : Matrix.PosDef y.G) (hS : (ratM y.G * y.Sg).PosDef) :
    (y.draw ϱ ε β).step.law = gaussInts y.G y.Sg y.c := by
  rw [mul_Sg hG] at hS
  have hG' := posDef_realM hG
  have hH : (y.H.map (Rat.cast : ℚ → ℝ)).PosDef := posDef_map_ratCast_iff.2 hS
  have gram : y.H.map (↑) = realM y.G * y.Sg.map (↑) := by rw [← mul_Sg hG, cast_mul]
  have unit : IsUnit (y.Sg.map (Rat.cast : ℚ → ℝ)).det :=
    isUnit_of_mul_isUnit_right ((det_mul (realM y.G) _).symm ▸ gram ▸ hH.isUnit_det :)
  have operator : ((y.H.map (↑))⁻¹ * realM y.G)⁻¹ = y.Sg.map (↑) := by
    rw [gram, inv_mul_mul hG', nonsing_inv_nonsing_inv _ unit]
  have center : y.H.map (↑) *ᵥ ((y.H.map (↑))⁻¹ * realM y.G) *ᵥ (fun i => (y.c i : ℝ)) = fun i => (y.u i : ℝ) := by
    rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ hH.isUnit_det, ← mulVec_c hG]
    ext
    simp [mulVec, dotProduct]
  rw [Wide.law_eq _ hS one_pos center, Rat.cast_one, Real.sqrt_one,
    ← ((isQuot_iff hH).2 rfl).map_ints hG' hH one_pos, one_pow, one_smul, operator, gaussInts]

/-- PAPER. Proofs of Theorem 26.1 (b), and of 38.3 (c): the input of `𝒞₀`, with the element `t` of the given coset whose
coordinates lie in `[0, 1)`, has at most `decBits β = poly(β)` bits. -/
theorem bitlen_target_le {m β : ℕ} {ε : ℚ} {y : WideInput m} (bits : leafCount y ≤ β)
    (t : Words m (wideSize m β ε).log) :
    leafCount (y.G, y.X, (wideSize m β ε).target t) ≤ (wideSize m β ε).decBits β := by
  refine (wideSize m β ε).bitlen_target_le (le_trans ?_ bits) t
  rw [leafCount_parts]
  exact Nat.add_le_add_left (Nat.le_add_right ..) _

end WideInput

/-- The Gram matrix of `⟨·,·⟩` and the numbers `b(c, e_i)` are computed. -/
theorem WideInput.poly_of {Γ : Ctx} {m : Γ.ι → ℕ} {G X : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ}
    {Sg : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ} {c : ∀ i, Fin (m i) → ℚ} (hm : PolyU Γ m) (hG : Poly Γ G)
    (hX : Poly Γ X) (hS : Poly Γ Sg) (hc : Poly Γ c) : Poly Γ fun i => of (G i) (X i) (Sg i) (c i) :=
  have gram := (Poly.const 1).matrix_mul (.fin hm) hG.matrix_intCast hS
  (hG.mk (hX.mk (gram.mk ((Poly.const 1).mulVec hG.matrix_intCast hc)))).of_enc fun _ => rfl

variable {Γ : Ctx} {m β : Γ.ι → ℕ} {ϱ ε : Γ.ι → ℚ} {y : ∀ i, WideInput (m i)} (hm : PolyU Γ m) (hβ : PolyU Γ β)
  (hε : Poly Γ ε)

theorem WideInput.poly_fields (h : Poly Γ y) : Poly Γ fun i => ((y i).G, (y i).X, (y i).H, (y i).u) :=
  h.of_enc fun _ => rfl

include hm hβ hε

theorem polys_wideSize : Size.Polys Γ fun i => wideSize (m i) (β i) (ε i) :=
  .of_bits hm hε hβ ((hm.un_mul hβ).un_add (.un_const 2))

/-- The data of Construction B.1 are read from the input. -/
theorem WideInput.polys_draw (hy : Poly Γ y) : Step.Polys Γ fun i => ((y i).draw (ϱ i) (ε i) (β i)).step :=
  have data := poly_fields hy
  ⟨polys_wideSize hm hβ hε, data.snd.snd.fst.congr fun _ => (one_smul ..).symm, data.snd.snd.snd⟩

end QL.Ball
