/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Counts.Elementary.Normal
public import QL.P01.DescentSetup.Sketch
import QL.P01.Data.Poly.Form
import QL.P01.Data.Input.Place
import QL.P01.Data.Input.Entries
import QL.P01.DescentSetup.Forms
public import QL.P01.Data.Low

/-! # The computations of Lemma 22.1 and Lemma 22.18 in polynomial time -/

public section

set_option linter.unusedSectionVars false

namespace QL

open Matrix Descent

section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J] {B : Matrix J J K}

private theorem exists_stage (h : B.IsSymm) (u : List J) : ∃ (S : Finset J) (U : Matrix J J K),
    (u.foldl elim B).IsSymm ∧ u.foldl elim B = B * U ∧ (∀ a ∈ S, u.foldl elim B a = 0) ∧
      ∀ a ∉ S, U a = (1 : Matrix J J K) a := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨∅, 1, h, by simp, by simp, by simp⟩
  | append_singleton u a ih =>
    obtain ⟨S, U, hs, e, h0, h1⟩ := ih
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize u.foldl elim B = X at *
    rcases eq_or_ne (X a a) 0 with z | z
    · exact ⟨S, U, by simpa [elim, z] using And.intro hs (And.intro e (And.intro h0 h1))⟩
    refine ⟨insert a S, U - (X a a)⁻¹ • vecMulVec (U.col a) (X a), ?_, ?_, fun r hr => funext fun c => ?_,
      fun r hr => funext fun c => ?_⟩
    · exact hs.sub (.smul (transpose_vecMulVec ..) _)
    · rw [Matrix.mul_sub, Matrix.mul_smul, mul_vecMulVec, ← e, elim, show B *ᵥ U.col a = X a from
        funext fun r => (congrFun₂ e r a).symm.trans (hs.apply ..)]
    · rcases Finset.mem_insert.1 hr with rfl | hr
      · simp [elim, vecMulVec_apply, z]
      · simp [elim, vecMulVec_apply, hs.apply r a, h0 r hr]
    · obtain ⟨hr, hr'⟩ : r ≠ a ∧ r ∉ S := by simpa using hr
      simp [vecMulVec_apply, h1 r hr', hr]

/-- The Schur complement for the rows and columns in `S`. -/
private noncomputable def schurAt [IsFormallyReal K] (B : Matrix J J K) (S : Finset J) : Matrix J J K :=
  let D := diagonal fun a => if a ∈ S then (1 : K) else 0
  B - B * D * pinv (D * B * D) * (D * B)

private theorem exists_schurAt [IsFormallyReal K] (h : B.IsSymm) (u : List J) : ∃ S, u.foldl elim B = schurAt B S := by
  obtain ⟨S, U, -, e, h0, h1⟩ := exists_stage h u
  refine ⟨S, ?_⟩
  rw [schurAt]
  set D := diagonal fun a => if a ∈ S then (1 : K) else 0
  have z : D * (1 - U) = 1 - U := by ext a c; by_cases ha : a ∈ S <;> simp [D, ha, h1]
  have z' : D * (B * U) = 0 := by ext a c; by_cases ha : a ∈ S <;> simp [D, ← e, ha, h0]
  have l : D * B = D * B * D * (1 - U) := by
    rw [Matrix.mul_assoc _ D, z, Matrix.mul_sub, Matrix.mul_assoc _ B U, z', sub_zero, Matrix.mul_one]
  have r : B * D = (1 - U)ᵀ * (D * B * D) := by
    simpa only [transpose_mul, h.eq, diagonal_transpose, D, Matrix.mul_assoc] using congrArg transpose l
  have : B * D * pinv (D * B * D) * (D * B) = B * D * (1 - U) := by
    conv_lhs => rw [r]; enter [2]; rw [l]
    conv_rhs => rw [r, ← mul_pinv_mul (D * B * D)]
    simp only [Matrix.mul_assoc]
  rw [this, Matrix.mul_assoc, z, e, Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel]

end

theorem htOn_meanSq {k y : ℕ} {ι : Type} {S : EN k → Prop} (n : ℕ) (h : HtOn y S) :
    HtOn (n.size + (n.size + (y + y))) fun x =>
      ∃ (f : Fin n → ι → EN k) (a b : ι), (∀ j c, S (f j c)) ∧ x = meanSq f a b := by
  have weight : HtOn n.size (· = (n : ℚ)⁻¹) := by
    refine ⟨(n : ℚ)⁻¹.den, Rat.pos _, ?_, forall_eq.2 (tame_rat.2 ⟨⟨_, Rat.den_mul_eq_num _⟩, ?_⟩)⟩
    · rw [Rat.inv_natCast_den]
      split
      exacts [Nat.one_le_two_pow, n.lt_size_self.le]
    · rw [abs_of_nonneg (by positivity)]
      exact (Nat.cast_inv_le_one n).trans (Nat.one_le_cast.2 Nat.one_le_two_pow)
  refine (weight.ratCast'.mul ((h.mul h).sum n.size)).mono ?_
  rintro _ ⟨f, a, b, hf, rfl⟩
  exact ⟨_, _, ⟨_, rfl, rfl⟩, ⟨List.ofFn fun j => f j a * f j b, by simpa using n.lt_size_self.le,
    List.forall_mem_ofFn_iff.2 fun j => ⟨_, _, hf j a, hf j b, rfl⟩, rfl⟩,
    by simp [meanSq, sqf, Matrix.sum_apply, vecMulVec_apply, List.sum_ofFn]⟩

/-- The height of a Schur complement of a matrix of order `r` and height `m ≥ r` over a field of degree `N`. -/
private def schurBits (N r m : ℕ) : ℕ := 4 * N * (r * (16 * N * (r * (3 * m)) + 8 * (3 * m) + 2)) + 13 * m + 1

private theorem ht_schurAt {k m : ℕ} {J : Type} [Fintype J] [DecidableEq J] [Enumeration J] {B : Matrix J J (EN k)}
    (h : Ht m B) (order : Fintype.card J ≤ m) (S : Finset J) :
    Ht (schurBits (2 ^ k) (Fintype.card J) m) (schurAt B S) := by
  have D : Ht 0 (diagonal fun a => if a ∈ S then (1 : EN k) else 0) :=
    HtOn.one.or_one_or_zero.ht fun a b => ⟨1, rfl, by rw [diagonal_apply]; split_ifs <;> simp⟩
  have inner : Ht (3 * m) _ := ((D.mul h).mul D).mono (by omega)
  have inverse := inner.pinv' (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))) (by omega)
  rw [schurAt, sub_eq_add_neg]
  exact (h.add (((h.mul D).mul inverse).mul (D.mul h)).neg).mono (by rw [schurBits]; omega)

derive_poly elim given enum ι, (1 : F)
derive_poly mesh

derive_poly roundParam given unary (2 ^ k)

variable {Γ : Ctx} {k : Γ.ι → ℕ} {ι ι' υ 𝒜 : Γ.ι → Type} {κ : ∀ i, 𝒜 i → Type}
  [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
  [∀ i, Fintype (ι' i)] [∀ i, DecidableEq (ι' i)] [∀ i, Enumeration (ι' i)] [∀ i, Enc (ι' i)]
  [∀ i, Enc.Injective (ι' i)] [∀ i, Fintype (υ i)] [∀ i, Fintype (𝒜 i)] [∀ i, Enumeration (𝒜 i)]
  [∀ i, Enc (𝒜 i)] [∀ i, Enc.Injective (𝒜 i)] [∀ i α, Fintype (κ i α)] [∀ i α, DecidableEq (κ i α)]
  [∀ i α, Enumeration (κ i α)] [∀ i α, Enc (κ i α)] [∀ i α, Enc.Injective (κ i α)]
  {C : ∀ i, Calculus (EN (k i)) (ι i) (ι' i) (υ i) (𝒜 i) (κ i)} {X B : ∀ i, Matrix (ι i) (ι i) (EN (k i))} {n : Γ.ι → ℕ}
  {χ : ∀ i, ι i → EN (k i)}

/-- The index sets of the data of the improvement procedure can be listed. -/
abbrev PolyIdx₂ (Γ : Ctx) (ι ι' : Γ.ι → Type) {𝒜 : Γ.ι → Type} (κ : ∀ i, 𝒜 i → Type) [∀ i, Enumeration (ι i)]
    [∀ i, Enc (ι i)] [∀ i, Enumeration (ι' i)] [∀ i, Enc (ι' i)] [∀ i, Enumeration (𝒜 i)] [∀ i, Enc (𝒜 i)]
    [∀ i α, Enumeration (κ i α)] [∀ i α, Enc (κ i α)] :
    Prop :=
  Poly Γ fun i => ((Enumeration.list : List (ι' i)), (Enumeration.list : List (ι i)),
    fun α => (Enumeration.list : List (κ i α)))

/-! ### Heights -/

omit [∀ i, Fintype (ι' i)] [∀ i, DecidableEq (ι' i)] in
@[poly] theorem Low.matMap_apply {lift : ∀ i, (ι i → EN (k i)) →ₗ[EN (k i)] Matrix (ι' i) (ι' i) (EN (k i))}
    (hι : PolyEnum Γ ι) (hl : Poly Γ lift) (hχ : LowVec Γ χ) : Low Γ fun i => lift i (χ i) :=
  have ⟨_, hm, ht⟩ := hχ
  ⟨_, hι.card_bd.add (hm.add hl.leafCount), fun i =>
    ((HtMaps.single (α := ()) (κ := fun _ => ι i) (lift i)).apply (ht i) fun _ => Nat.lt_two_pow_self.le).ht
      fun a b => ⟨(), _, a, b, fun j => ⟨j, rfl⟩, rfl⟩⟩

@[poly] theorem Low.meanSq {f : ∀ i, Fin (n i) → ι i → EN (k i)} (hn : PolyU Γ n) (hf : Poly Γ f) :
    Low Γ fun i => meanSq (f i) :=
  have size := hn.bd.lg
  ⟨_, size.add (size.add (hf.leafCount.add hf.leafCount)), fun i => (htOn_meanSq (n i) (Ht.of_leafCount (of (f i)))).ht
    fun a b => ⟨f i, a, b, fun j c => ⟨j, c, rfl⟩, rfl⟩⟩

@[poly] theorem Low.calculus_proj (hz : PolyIdx₂ Γ ι ι' κ) (hC : Poly Γ C) (hX : Low Γ X) :
    Low Γ fun i => (C i).proj (X i) :=
  (LowOn.dot hX (Low.of_poly (Calculus.poly_projMat hC)) (hz.snd.idx_ι.prod hz.snd.idx_ι).card_bd).mono
    fun i _ ⟨a, b, e⟩ => ⟨(X i).uncurry, fun p => (C i).projMat p (a, b), fun p => ⟨p.1, p.2, rfl⟩,
      fun p => ⟨p, (a, b), rfl⟩, e⟩

variable (hk : PolyU Γ fun i => 2 ^ k i)
include hk

namespace Poly

@[poly] theorem meanSq {f : ∀ i, Fin (n i) → ι i → EN (k i)} (hι : PolyEnum Γ ι) (hn : PolyU Γ n) (hf : Poly Γ f) :
    Poly Γ fun i => meanSq (f i) :=
  have h1 := en_one hk
  have squares := hf.values.list_map (f := fun _ u => sqf u) (vecMulVec (en_one hk).weaken var var)
  have sum : Poly Γ fun i => ∑ j, sqf (f i j) :=
    (matrix_list_sum h1 hι hι squares).congr fun _ =>
      (congrArg _ List.map_map).trans (Enumeration.sum_map_list _)
  (Low.meanSq hn hf).resize h1 hι hι (by poly [Descent.meanSq])

@[poly] theorem calculus_proj (hz : PolyIdx₂ Γ ι ι' κ) (hC : Poly Γ C) (low : Low Γ X) (hX : Poly Γ X) :
    Poly Γ fun i => (C i).proj (X i) := by
  have hι := hz.snd.idx_ι
  have entries : Poly Γ fun i => (X i).uncurry := lam (hι.prod hι) (hX.weaken.mapp var.fst var.snd)
  have image := vecMul (en_one hk) (hι.prod hι) entries (Calculus.poly_projMat hC)
  exact matrix_ext hι hι (image.weaken.app var)

end Poly

/-! ### The diagonal form of `B` -/

/-- The stages of the symmetric elimination, in one pass; they are Schur complements. -/
private theorem Poly.elimStages {l : ∀ i, List (ι i)} (hι : PolyEnum Γ ι) (hl : Poly Γ l) (hB : Poly Γ B)
    (symm : ∀ i, (B i).IsSymm) : Poly Γ fun i => (l i).scanl elim (B i) := by
  have order := hι.card_bd
  refine scanl hl (.length hl) hB (by poly) ((Small.ht (en_one hk) hι hι
    (m := fun i => schurBits (2 ^ k i) (Fintype.card (ι i)) (QL.leafCount (B i) + Fintype.card (ι i)))
    (by poly [schurBits])).mono ?_)
  rintro i _ ⟨u, -, -, rfl⟩
  obtain ⟨S, e⟩ := exists_schurAt (symm i) u
  exact e ▸ ht_schurAt ((Ht.of_leafCount (B i)).mono (Nat.le_add_right ..)) (Nat.le_add_left ..) S

/-- Proof of Lemma 22.18, Step 1: the numbers `h_l` and the functionals `u_l` with `B = ∑ h_l u_l²`. -/
theorem Poly.diagPairs (hι : PolyEnum Γ ι) (hB : Poly Γ B) (symm : ∀ i, (B i).IsSymm) :
    Poly Γ fun i j => diagPairs (B i) j := by
  classical
  have stages := elimStages hk hι hι hB symm
  have index : PolyEnum Γ fun i => Fin (Enumeration.list : List (ι i)).length := .fin hι.un_length
  have pivot :
      Poly (Γ.all fun i => Fin (Enumeration.list : List (ι i)).length) fun p =>
        (Enumeration.list : List (ι p.1))[p.2.1] :=
    hι.weaken.list_get_apply var
  have functionals : Poly Γ fun i j => diagFun Enumeration.list (B i) j :=
    lam index (((stages.weaken.list_getD var.fin_val hB.weaken).matrix_app pivot).congr fun p => by
      simp [diagFun, elimStage])
  have functional : Poly (Γ.all fun i => Fin (Enumeration.list : List (ι i)).length) fun p =>
      diagFun Enumeration.list (B p.1) p.2.1 := functionals.weaken.app var
  have entry := functional.app pivot
  have one := (en_one hk).weaken (α := fun i => Fin (Enumeration.list : List (ι i)).length) (P := fun _ _ => True)
  exact lam index ((ite' (entry.eq one.ring_zero) one (field_inv entry)).mk functional)

/-! ### The functionals of an iteration -/

section
variable {ℓ p : Γ.ι → ℕ} {d : ∀ i, Fin (n i) → EN (k i) × (ι i → EN (k i))} {s : ∀ i, Fin (n i) → Bool}
  {t : ∀ i, Matrix (Fin (2 ^ k i)) (Fin (2 ^ k i)) ℚ} {r : ∀ i, Fin (n i) → Fin (2 ^ k i) → ℚ}
  {g : ∀ i, Fin (n i) → ι i → Fin (2 ^ k i) → ℚ} {x : ∀ i, ι i → Fin (2 ^ k i) → ℚ}

omit hk in
/-- The place with a given number. -/
private theorem Poly.placeEquiv {m : ∀ i, Fin (2 ^ k i)} (hm : Poly Γ m) : Poly Γ fun i => placeEquiv (k i) (m i) :=
  hm.of_enc fun _ => congrArg enc (Equiv.symm_apply_apply ..).symm

theorem PolyU.digits (hι : PolyEnum Γ ι) (hℓ : PolyU Γ ℓ) (hd : Poly Γ d) : PolyU Γ fun i => digits (ℓ i) (d i) := by
  have index := hd.enum_of_fun
  have number : Poly Γ n := index.enumCard.toPoly.congr fun _ => Enumeration.card_fin _
  poly [Descent.digits]

/-- Second remark after Definition D.2: the approximations of the numbers `θ_(j,v)`. -/
theorem Poly.basisTable (hp : PolyU Γ p) : Poly Γ fun i => basisTable (k i) (p i) :=
  matrix_ext (.fin hk) (.fin hk)
    (approx (PolyA.theta hk.toPoly.weaken (placeEquiv var.snd) var.fst.fin_val) hp.weaken)

/-- The same remark: the approximations of the numbers `h_(l,v)^(1/2)`. -/
theorem Poly.rootRows (hp : PolyU Γ p) (hd : Poly Γ d) : Poly Γ fun i l => rootRow (p i) (d i l).1 := by
  let Δ := Γ.all fun i => Fin (n i)
  have number : Poly Δ fun q => (d q.1 q.2.1).1 := (hd.weaken.app var).fst
  have value : PolyA (Δ.all fun q => Fin (2 ^ k q.1)) fun q =>
      QL.app √(QL.placeEquiv (k q.1.1) q.2.1 (d q.1.1 q.1.2.1).1) := (PolyA.place (placeEquiv var) number.weaken).sqrt
  have row : Poly Δ fun q => rootRow (p q.1) (d q.1 q.2.1).1 := lam (.fin hk.weaken) (approx value hp.weaken.weaken)
  exact lam hd.enum_of_fun row

theorem Poly.terms (hι : PolyEnum Γ ι) (scale : Poly Γ fun i => (2 : ℚ) ^ ℓ i) (hd : Poly Γ d) (ht : Poly Γ t)
    (hr : Poly Γ r) : Poly Γ fun i => terms (ℓ i) (d i) (t i) (r i) := by
  have index := hd.enum_of_fun
  exact (by poly [Descent.terms] : Poly Γ fun i l a v => Descent.terms (ℓ i) (d i) (t i) (r i) l a v)

@[poly] theorem Poly.signedSum (hι : PolyEnum Γ ι) (hg : Poly Γ g) (hs : Poly Γ s) :
    Poly Γ fun i => signedSum (g i) (s i) := by
  have index := hs.enum_of_fun
  exact (by poly [Descent.signedSum] : Poly Γ fun i a v => Descent.signedSum (g i) (s i) a v)

/-- The coordinates are divided by the number `2^ℓ`, which is given. -/
@[poly] theorem Poly.rounded (hι : PolyEnum Γ ι) (scale : Poly Γ fun i => (2 : ℚ) ^ ℓ i) (ht : Poly Γ t)
    (hx : Poly Γ x) : Poly Γ fun i => rounded (ℓ i) (t i) (x i) := by
  have values : Poly Γ fun i a => ofCoord fun j : Fin (2 ^ k i) =>
      (round (t i j ⬝ᵥ x i a / (2 ^ k i * QL.thetaSq j)) : ℚ) / 2 ^ ℓ i := by poly
  refine values.congr fun i => funext fun a => ?_
  simp only [Descent.rounded, ofCoord, Finset.mul_sum, Algebra.smul_def]
  exact Finset.sum_congr rfl fun j _ => by simp [div_eq_inv_mul, mul_assoc]

/-- A functional `f_i`; the tables are formed once. -/
theorem Poly.sketchFun (hι : PolyEnum Γ ι) (hℓ : PolyU Γ ℓ) (hd : Poly Γ d) (hs : Poly Γ s) :
    Poly Γ fun i => sketchFun (ℓ i) (d i) (s i) := by
  have places : Poly Γ fun i => UnaryNumber.mk (digits (ℓ i) (d i)) := PolyU.digits hk hι hℓ hd
  have basis := basisTable hk places
  have roots := rootRows hk places hd
  have scale : Poly Γ fun i => (2 : ℚ) ^ ℓ i := by poly
  have table := terms hk hι scale hd basis roots
  have sums := signedSum hk hι table hs
  exact rounded hk hι scale basis sums

end

end QL
