/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Matrix.Format
import QL.P01.Pair.Poly
import QL.Poly.Tactic.Reuse.Keep
public import QL.P01.Pair.Reduced
import QL.Num.Special.Exp
import QL.LinAlg.Matrix.Dot
public import QL.Data.Arith.Digits
import QL.Algo.Lattice.Rat.Sizes
public import QL.Algo.Lattice.Near
public import QL.Algo.Lattice.Rat.Plane
import QL.LinAlg.Form.Schwarz
import QL.LinAlg.Matrix.Inverse
import QL.Poly.Tactic.Size.Search
public import QLStatement.P01.Text.One.Group

/-! # Short bases and reduced representatives are computed in polynomial time (Lemma A.1; after Definition 34.1) -/

public section

namespace QL.Pair

open Matrix

/-! ## Bounds for coordinates -/

section
variable {ι : Type} [Fintype ι] {r : ℕ} {S : Matrix ι ι ℚ} {y : ι → ℚ} {A : ℚ}

/-- The matrix that takes a vector to its coordinates with respect to `e`. -/
noncomputable abbrev coordMap (S : Matrix ι ι ℚ) (e : Fin r → ι → ℚ) : Matrix (Fin r) ι ℚ :=
  (gramOn S.bilin e)⁻¹ * (of e * S)

theorem _root_.QL.IsBasis.coordMap_mulVec {L : Submodule ℤ (ι → ℚ)} {e : Fin r → ι → ℚ} (he : IsBasis e L ℚ)
    (hS : S.PosDef) (hy : y ∈ L) : coordMap S e *ᵥ y = ratV (intSolve e y) := by
  obtain ⟨z, rfl⟩ := he.mem_iff.1 hy
  have products : (of e * S) *ᵥ latticePoint e z = gramOn S.bilin e *ᵥ ratV z := by
    rw [latPoint_eq_vecMul, ← mulVec_transpose, mulVec_mulVec, ← gramQ_eq]
    rfl
  rw [he.intSolve_latticePoint, ← mulVec_mulVec, products, inv_mulVec_cancel _ (hS.isInner.posDef he.indep).isUnit_det]

/-- The products with the members of a family, in terms of a bound for the coordinates. -/
theorem abs_pair_le_sum_mul {g : Fin r → ι → ℚ} (h : ∀ c, |y c| ≤ A) (hA : 0 ≤ A) (k : Fin r) :
    |S.bilin y (g k)| ≤ (∑ k, ∑ c, |(S *ᵥ g k) c|) * A :=
  calc |S.bilin y (g k)| = |(S *ᵥ g k) ⬝ᵥ y| := by rw [bilin_apply, dotProduct_comm]
    _ ≤ (∑ c, |(S *ᵥ g k) c|) * A := abs_dotProduct_le _ h
    _ ≤ (∑ k, ∑ c, |(S *ᵥ g k) c|) * A := by
      gcongr
      exact Finset.single_le_sum (f := fun k => ∑ c, |(S *ᵥ g k) c|) (fun _ _ => by positivity) (Finset.mem_univ k)

theorem abs_ceil_sub_half_le (t : ℚ) : |(⌈t - 1 / 2⌉ : ℚ)| ≤ |t| + 1 / 2 :=
  abs_le.2 ⟨by linarith [Int.le_ceil (t - 1 / 2), neg_abs_le t],
    by linarith [Int.ceil_lt_add_one (t - 1 / 2), le_abs_self t]⟩

/-- The multiples that the nearest plane algorithm subtracts grow at most linearly with the vector. -/
private theorem abs_multiple_le {g : Fin r → ι → ℚ} (c : ι → ℚ) (h : ∀ l, |y l| ≤ A) (hA : 1 ≤ A) (k : Fin r) :
    |(⌈S.bilin (y - c) (g k) - 1 / 2⌉ : ℚ)| ≤ ((∑ k, ∑ l, |(S *ᵥ g k) l|) * (1 + ∑ l, |c l|) + 1) * A := by
  have coord_le (l) : |(y - c) l| ≤ (1 + ∑ l, |c l|) * A :=
    calc |y l - c l| ≤ |y l| + |c l| * 1 := by simpa using abs_sub (y l) (c l)
      _ ≤ A + (∑ l, |c l|) * A := by
        gcongr
        · exact h l
        · exact Finset.single_le_sum (f := fun l => |c l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
      _ = (1 + ∑ l, |c l|) * A := by ring
  calc |(⌈S.bilin (y - c) (g k) - 1 / 2⌉ : ℚ)| ≤ |S.bilin (y - c) (g k)| + 1 / 2 := abs_ceil_sub_half_le _
    _ ≤ (∑ k, ∑ l, |(S *ᵥ g k) l|) * ((1 + ∑ l, |c l|) * A) + A := by
      gcongr
      · exact abs_pair_le_sum_mul coord_le (by positivity) k
      · linarith
    _ = ((∑ k, ∑ l, |(S *ᵥ g k) l|) * (1 + ∑ l, |c l|) + 1) * A := by ring

end

/-! ## Heights -/

private theorem sum_le_two_pow {J : Type} [Fintype J] {f : J → ℚ} {m : ℕ} (h : ∀ j, f j ≤ 2 ^ m) :
    ∑ j, f j ≤ 2 ^ (Fintype.card J + m) := by
  have card : (Fintype.card J : ℚ) ≤ 2 ^ Fintype.card J := mod_cast Nat.lt_two_pow_self.le
  grw [pow_add, ← card]
  simpa using Finset.sum_le_card_nsmul .univ _ _ fun j _ => h j

theorem sum_sum_abs_le {J K : Type} [Fintype J] [Fintype K] {f : J → K → ℚ} {m : ℕ} (h : ∀ j k, |f j k| ≤ 2 ^ m) :
    ∑ j, ∑ k, |f j k| ≤ 2 ^ (Fintype.card J + (Fintype.card K + m)) :=
  sum_le_two_pow fun j => sum_le_two_pow (h j)

section
variable {ι J : Type} [Fintype ι] {r a b c : ℕ} {S : Matrix ι ι ℚ} {L : Submodule ℤ (ι → ℚ)}
  {v e : Fin r → ι → ℚ}

/-- The short vectors of a lattice: the denominator comes from the lattice, the absolute values from the form. -/
theorem ht_of_quad_le [DecidableEq ι] {v : J → ι → ℚ} (hS : S.PosDef) (near : ZNear a L (integerVectors ι))
    (inv : Ht b S⁻¹) (mem : ∀ j, v j ∈ L) (short : ∀ j, quad S (v j) ≤ 2 ^ c) :
    Ht (a + (b + c)) (of v) :=
  near.ht mem fun j => inv.abs_le_of_quad_le hS (short j)

/-- A size-reduced basis is not much longer than the full-rank set from which it is computed. -/
theorem IsShortBasis.quad_le {R : ℝ} (h : IsShortBasis S L v R e) (hS : S.PosDef) (hv : Ht c (gramOn S.bilin v))
    (k : Fin r) : quad S (e k) ≤ 2 ^ (r + c) := by
  have pos : (gramOn S.bilin e).PosDef := hS.isInner.posDef h.basis.indep
  have gs_le (i) : gsSq (gramOn S.bilin e) i ≤ 2 ^ c :=
    calc gsSq (gramOn S.bilin e) i = quad S (S.bilin.gramSchmidt e i) := (quad_gs_eq hS.isSymm e i).symm
      _ ≤ quad S (v i) := (h.gs_le i).trans (quad_gs_le hS v i)
      _ ≤ 2 ^ c := hv.quad_le i
  calc quad S (e k) ≤ ∑ i, gsSq (gramOn S.bilin e) i :=
        diag_le_sum_gsSq pos h.reduced k
    _ ≤ 2 ^ (r + c) := by simpa using sum_le_two_pow gs_le

/-- The dual family is `Gram(e)⁻¹ e`; the inverse costs the factor `r`. -/
theorem _root_.QL.Ht.dualFam (hS : Ht a S) (he : Ht b (of e)) :
    Ht (r * (2 * (a + 2 * (b + Fintype.card ι)) + r) + b + r) (of (S.bilin.dualFamily e)) := by
  simpa [LinearMap.BilinForm.dualFamily_bilin] using! (hS.gram he).inv.mul' he

/-- `1 = b(n_l, ẽ_l)² ≤ ‖n_l‖² ‖ẽ_l‖²` -/
private theorem sum_inv_le (pos : S.PosDef) (indep : LinearIndependent ℚ e)
    (h : Ht c (gramOn S.bilin (S.bilin.dualFamily e))) :
    ∑ l, (quad S (S.bilin.gramSchmidt e l))⁻¹ ≤ 2 ^ (r + c) := by
  have term (l) : (quad S (S.bilin.gramSchmidt e l))⁻¹ ≤ 2 ^ c := by
    have one := bilin_sq_le pos.posSemidef (S.bilin.dualFamily e l) (S.bilin.gramSchmidt e l)
    rw [pair_dualFam_gs pos indep le_rfl, ite_eq_left rfl, one_pow] at one
    refine inv_le_of_inv_le₀ (by positivity) ((inv_le_iff_one_le_mul₀' (by positivity)).2 (one.trans ?_))
    exact mul_le_mul_of_nonneg_right (h.quad_le l) (pos.quad_nonneg _)
  simpa using sum_le_two_pow term

end

/-! ## Adding integer multiples of given vectors -/

section
variable {ι J K : Type} {s y : J → ι → ℚ} {n : K → ι → ℚ} {m : ℕ}

/-- The entries of `y` have `m` bits before the point, and every common denominator of `s` and `n` serves for them. -/
private structure Shifted (s : J → ι → ℚ) (n : K → ι → ℚ) (m : ℕ) (y : J → ι → ℚ) : Prop where
  den : ∀ d, (∀ j c, Den d (s j c)) → (∀ k c, Den d (n k c)) → ∀ j c, Den d (y j c)
  abs_le : ∀ j c, |y j c| ≤ 2 ^ m

private theorem Shifted.add_smul (h : Shifted s n m y) {α : J → ℤ} {k : K} {a b : ℕ}
    (hα : ∀ j, |(α j : ℚ)| ≤ 2 ^ a * 2 ^ m) (hn : ∀ c, |n k c| ≤ 2 ^ b) :
    Shifted s n (m + (a + b + 1)) fun j => y j + α j • n k where
  den d hs hn j c := by simpa using (h.den d hs hn j c).add (one_mul d ▸ (Den.intCast (α j)).mul (hn k c))
  abs_le j c :=
    calc |(y j + α j • n k) c| ≤ |y j c| * 1 + |(α j : ℚ)| * |n k c| := by
          simpa [abs_mul] using abs_add_le (y j c) (α j * n k c)
      _ ≤ 2 ^ m * 2 ^ (a + b) + 2 ^ a * 2 ^ m * 2 ^ b := by
        gcongr
        exacts [h.abs_le j c, one_le_pow₀ one_le_two, hα j, hn c]
      _ = 2 ^ (m + (a + b + 1)) := by ring

private theorem Shifted.ht {a b : ℕ} (h : Shifted s n m y) (hs : Ht a (of s)) (hn : Ht b (of n)) :
    Ht (a + b + m) (of y) := by
  obtain ⟨d, pos, le, tame⟩ := HtOn.union hs hn
  have den := h.den d (fun j c => (tame _ (.inl ⟨j, c, rfl⟩)).den) fun k c => (tame _ (.inr ⟨k, c, rfl⟩)).den
  refine ht_rat.2 ⟨d, pos, le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)), fun j c => ⟨den j c, ?_⟩⟩
  exact (h.abs_le j c).trans (pow_le_pow_right₀ one_le_two (Nat.le_add_left ..))

end

private theorem map_scanl {α σ τ : Type} (φ : σ → τ) {f : σ → α → σ} {g : τ → α → τ}
    (h : ∀ s a, φ (f s a) = g (φ s) a) (l : List α) (s : σ) : (l.scanl f s).map φ = l.scanl g (φ s) := by
  induction l generalizing s <;> simp [*]

/-! ## The rules -/

variable {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] {r : Γ.ι → ℕ}
  {S : ∀ i, Matrix (ι i) (ι i) ℚ} {L : ∀ i, Submodule ℤ (ι i → ℚ)} {e v : ∀ i, Fin (r i) → ι i → ℚ}

section
variable {J : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] {s : ∀ i, J i → ι i → ℚ}
  {n : ∀ i, Fin (r i) → ι i → ℚ} {α : ∀ i, (J i → ι i → ℚ) → Fin (r i) → J i → ℤ} {b : Γ.ι → ℕ}
  (hr : PolyEnum Γ fun i => Fin (r i)) (hJ : PolyEnum Γ J) (hι : PolyEnum Γ ι) (hs : Poly Γ s)
  (lowS : Low Γ fun i => of (s i)) (lowN : Low Γ fun i => of (n i)) (hb : PBd Γ b)
  (hf : Poly (Γ.all fun i => (J i → ι i → ℚ) × Fin (r i)) fun p j =>
    p.2.1.1 j + α p.1 p.2.1.1 p.2.1.2 j • n p.1 p.2.1.2)
  (le : ∀ i y k (A : ℚ), 1 ≤ A → (∀ j c, |y j c| ≤ A) → ∀ j, |(α i y k j : ℚ)| ≤ 2 ^ b i * A)
include hr hJ hι lowS lowN hb le

/-- A loop that adds integer multiples of given vectors `n_k`; the multiples grow at most linearly with the state. -/
private theorem small_shift : Small Γ (fun i => J i → ι i → ℚ) fun i y =>
    ∃ u v, List.finRange (r i) = u ++ v ∧ y = u.foldl (fun y k j => y j + α i y k j • n i k) (s i) := by
  obtain ⟨a, ha, start⟩ := lowS
  obtain ⟨c, hc, shifts⟩ := lowN
  have states : PBd Γ fun i => a i + c i + (a i + r i * (b i + c i + 1)) := by poly
  have shifted i (u : List (Fin (r i))) : Shifted (s i) (n i) (a i + u.length * (b i + c i + 1))
      (u.foldl (fun y k j => y j + α i y k j • n i k) (s i)) := by
    induction u using List.reverseRecOn with
    | nil => exact ⟨fun _ hs _ => hs, by simpa using (start i).abs_le⟩
    | append_singleton u k h =>
      simpa [add_mul, add_assoc] using
        h.add_smul (le i _ k _ (one_le_pow₀ one_le_two) h.abs_le) ((shifts i).abs_le k)
  refine (Small.pi hJ (.pi hι (.rat states states))).mono ?_
  rintro i _ ⟨u, v, split, rfl⟩ j l
  have short : u.length ≤ r i := by simpa using (congrArg List.length split).ge.trans' (by simp)
  have height := ((shifted i u).ht (start i) (shifts i)).mono
    (show _ ≤ a i + c i + (a i + r i * (b i + c i + 1)) by gcongr)
  exact ⟨height.den_le j l, height.abs_le j l⟩

include hs hf in
/-- All states of such a loop. -/
private theorem poly_states_shift :
    Poly Γ fun i => (List.finRange (r i)).scanl (fun y k j => y j + α i y k j • n i k) (s i) :=
  .scanl hr (.length hr) hs hf.ofAll (small_shift hr hJ hι lowS lowN hb le)

include hs in
/-- The same, each state with the values `w i y k` from which the multiples have been read. -/
theorem poly_scanl_shift {W : Γ.ι → Type} [∀ i, Enc (W i)] {w₀ : ∀ i, W i}
    {w : ∀ i, (J i → ι i → ℚ) → Fin (r i) → W i} (start : Poly Γ w₀)
    (values : Poly (Γ.all fun i => (J i → ι i → ℚ) × Fin (r i)) fun p => w p.1 p.2.1.1 p.2.1.2)
    (step : Poly (Γ.all fun i => (W i × (J i → ι i → ℚ)) × Fin (r i)) fun p =>
      (w p.1 p.2.1.1.2 p.2.1.2, fun j => p.2.1.1.2 j + α p.1 p.2.1.1.2 p.2.1.2 j • n p.1 p.2.1.2)) :
    Poly Γ fun i => (List.finRange (r i)).scanl (fun y k => (w i y.2 k, fun j => y.2 j + α i y.2 k j • n i k))
      (w₀ i, s i) := by
  have states := small_shift (s := s) hr hJ hι lowS lowN hb le
  obtain ⟨m, hm, value_le⟩ := (values.ofAll.leafCount).of_ext (states.prod hr.small)
  have second i (u : List (Fin (r i))) := List.foldl_hom (l := u) (init := (w₀ i, s i)) Prod.snd
    (g₁ := fun y k => (w i y.2 k, fun j => y.2 j + α i y.2 k j • n i k))
    (g₂ := fun y k j => y j + α i y k j • n i k) fun _ _ => rfl
  refine .scanl hr (.length hr) (start.mk hs) step.ofAll
    (((Small.of_le (start.leafCount.add hm) fun _ _ => id).prod states).mono ?_)
  rintro i _ ⟨u, v, split, rfl⟩
  refine ⟨?_, u, v, split, (second i u).symm⟩
  induction u using List.reverseRecOn with
  | nil => exact Nat.le_add_right ..
  | append_singleton u k =>
    rw [List.foldl_append]
    exact le_add_left (value_le i (_, k) ⟨⟨u, k :: v, by simpa using split, (second i u).symm⟩, trivial⟩)

end

theorem _root_.QL.ZNear.ht_rankBasis {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι]
    {L : Submodule ℤ (ι → ℚ)} {a : ℕ} (h : ZNear a L (integerVectors ι)) (r : ℕ) : Ht (a + a) (of (rankBasis r L)) := by
  have cases (i : Fin r) : (∃ j, zBasis L j = rankBasis r L i) ∨ rankBasis r L i = 0 :=
    (List.mem_cons.1 (List.getD_mem_cons ..)).symm.imp_left List.mem_ofFn.1
  refine h.ht (fun i => ?_) fun i j => ?_ <;> obtain ⟨k, e⟩ | e := cases i
  exacts [e ▸ (isBasis_zBasis (h.fg (Submodule.IsLattice.fg (A := ℚ)))).mem k, e ▸ zero_mem _,
    e ▸ h.ht_zBasis.abs_le k j, by simp [e]]

variable [∀ i, Fintype (ι i)]

omit [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] in
/-- The coordinates of the short vectors of a lattice. -/
theorem exists_coord_le {q : Γ.ι → ℚ} (inv : Low Γ fun i => (gramOn (S i).bilin (e i))⁻¹) (hq : Brief Γ q)
    (pos : ∀ i, (S i).PosDef) (ind : ∀ i, LinearIndependent ℚ (e i)) :
    Γ.Bdd fun i a => ∀ z, quad (S i) (latticePoint (e i) z) ≤ q i → ∀ k, |z k| ≤ 2 ^ a := by
  simp only [← quad_gram]
  exact inv.exists_abs_int_le (fun i => (pos i).isInner.posDef (ind i)) hq

/-- The Gram matrix and the matrix for coordinates. -/
theorem poly_forms [∀ i, Enc.Injective (ι i)] (hS : Poly Γ S) (he : Poly Γ e)
    (hr : Known he.enum_of_fun := by poly) (wide : Format Γ (fun i => Fin (r i)) ι := he.matrix_of.format)
    (low : Low Γ fun i => of (e i) := .of_poly he.matrix_of) : Poly Γ fun i => forms (S i) (e i) :=
  have hι := hS.enum_of_matrix
  have square := Format.of_enum (Γ := Γ) hr hr
  have lowP := low.mul (.of_poly hS) hι.card_bd
  have lowG := low_gram hι.card_bd (.of_poly hS) low
  have inv := lowG.inv (PolyEnum.card_bd hr)
  have form := lowG.sized (.const 1) square (gram.poly hS he hr)
  form.mk ((inv.mul lowP (PolyEnum.card_bd hr)).sized (.const 1) wide ((Poly.const 1).matrix_mul hι
    (inv.sized (.const 1) square form.matrix_inv)
    (lowP.sized (.const 1) wide ((Poly.const 1).matrix_mul hι he.matrix_of hS))))

/-- The coordinates of a vector of the lattice in a basis. -/
theorem poly_intSolve {y : ∀ i, ι i → ℚ} (hD : Poly Γ fun i => coordMap (S i) (e i)) (hy : Poly Γ y)
    (pos : ∀ i, (S i).PosDef) (basis : ∀ i, IsBasis (e i) (L i) ℚ) (mem : ∀ i, y i ∈ L i) :
    Poly Γ fun i => intSolve (e i) (y i) :=
  (((Poly.const 1).mulVec hD hy).fun_map (φ := fun _ => Rat.num) Poly.var.rat_num).congr fun i =>
    (basis i).coordMap_mulVec (pos i) (mem i) ▸ rfl

omit [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] in
/-- The height of the coordinates. -/
theorem low_intSolve {J : Γ.ι → Type} {y : ∀ i, J i → ι i → ℚ} (hι : PBd Γ fun i => Fintype.card (ι i))
    (map : Low Γ fun i => coordMap (S i) (e i)) (low : Low Γ fun i => of (y i)) (pos : ∀ i, (S i).PosDef)
    (basis : ∀ i, IsBasis (e i) (L i) ℚ) (mem : ∀ i j, y i j ∈ L i) :
    Low Γ fun i => of fun j => intSolve (e i) (y i j) := by
  obtain ⟨_, hm, ht⟩ := low.mul map.transpose hι
  refine .of_int hm fun i j k => Int.cast_le (R := ℚ).1 ?_
  have entry : (of (y i) * (coordMap (S i) (e i))ᵀ) j k = intSolve (e i) (y i j) k :=
    (dotProduct_comm ..).trans (congrFun ((basis i).coordMap_mulVec (pos i) (mem i j)) k)
  simpa using entry ▸ (ht i).abs_le j k

section
variable (hS : Poly Γ S) (hr : PolyEnum Γ fun i => Fin (r i)) (low : Low Γ fun i => of (e i))
include hS hr low

theorem low_dualFam : Low Γ fun i => of ((S i).bilin.dualFamily (e i)) := by
  obtain ⟨_, hm, ht⟩ := low
  exact ⟨_, by poly, fun i => (Ht.of_leafCount (S i)).dualFam (ht i)⟩

/-- The bound for the norms of reduced representatives. -/
theorem exists_sum_inv_le (pos : ∀ i, (S i).PosDef) (indep : ∀ i, LinearIndependent ℚ (e i)) :
    ∃ c, PBd Γ c ∧ ∀ i, ∑ l, (quad (S i) ((S i).bilin.gramSchmidt (e i) l))⁻¹ ≤ 2 ^ c i :=
  have ⟨_, hm, ht⟩ := low_gram hS.enum_of_matrix.card_bd (.of_poly hS) (low_dualFam hS hr low)
  ⟨_, hr.un.bd.add hm, fun i => sum_inv_le (pos i) (indep i) (ht i)⟩

end

section
variable (hS : Poly Γ S)
include hS

theorem poly_dualFam [∀ i, Enc.Injective (ι i)] (he : Poly Γ e)
    (wide : Format Γ (fun i => Fin (r i)) ι := he.matrix_of.format)
    (low : Low Γ fun i => of (e i) := .of_poly he.matrix_of) : Poly Γ fun i => (S i).bilin.dualFamily (e i) :=
  have hι := hS.enum_of_matrix
  have hr := wide.places he.matrix_of
  have square := Format.of_enum hr hr
  have lowG := low_gram hι.card_bd (.of_poly hS) low
  have inv := lowG.inv hr.card_bd
  ((inv.mul low hr.card_bd).sized (.const 1) wide ((Poly.const 1).matrix_mul hι (inv.sized (.const 1) square
    (lowG.sized (.const 1) square (gram.poly hS he hr)).matrix_inv) he.matrix_of)).rows.congr fun i =>
      (LinearMap.BilinForm.dualFamily_bilin (S i) (e i)).symm

/-- The Gram-Schmidt vectors and the dual family. -/
theorem poly_planes [∀ i, Enc.Injective (ι i)] (he : Poly Γ e) (pos : ∀ i, (S i).PosDef)
    (wide : Format Γ (fun i => Fin (r i)) ι := he.matrix_of.format)
    (low : Low Γ fun i => of (e i) := .of_poly he.matrix_of) : Poly Γ fun i => planes (S i) (e i) :=
  (poly_gs hS he pos wide low).mk (poly_dualFam hS he wide low)

variable (hv : Poly Γ v) (low : Low Γ fun i => of (e i)) (pos : ∀ i, (S i).PosDef)
include hv low pos

/-- The growth of the products with the Gram-Schmidt vectors. -/
theorem exists_sum_abs_le : ∃ b, PBd Γ b ∧ ∀ i, ∑ k, ∑ l, |(S i *ᵥ (S i).bilin.gramSchmidt (e i) k) l| ≤ 2 ^ b i := by
  obtain ⟨_, hm, ht⟩ := low
  have hr := hv.enum_of_fun
  exact ⟨_, by poly, fun i => sum_sum_abs_le fun k l =>
    ((Ht.of_leafCount (S i)).mul (Ht.gs (pos i) (.of_leafCount (S i)) (ht i) k).transpose).abs_le l ()⟩

/-- After Definition 34.1: the nearest plane algorithm takes polynomial time, given the Gram-Schmidt vectors and the
dual family. The family `v` gives the index set. -/
theorem poly_planeRounds [∀ i, Enc.Injective (ι i)] (hp : Poly Γ fun i => planes (S i) (e i)) {c y : ∀ i, ι i → ℚ}
    (hc : Poly Γ c) (hy : Poly Γ y) : Poly Γ fun i => planeRounds (S i) (planes (S i) (e i)) (c i) (y i) := by
  have hg : Poly Γ fun i => (S i).bilin.gramSchmidt (e i) := hp.fst
  have hn : Poly Γ fun i => (S i).bilin.dualFamily (e i) := hp.snd
  have hι := hS.enum_of_matrix
  obtain ⟨b, hb, growth⟩ := exists_sum_abs_le hS hv low pos
  have loop := poly_states_shift (s := fun i (_ : Unit) => y i)
    (α := fun i y k j => -⌈(S i).bilin (y j - c i) ((S i).bilin.gramSchmidt (e i) k) - 1 / 2⌉)
    (b := fun i => b i + (Fintype.card (ι i) + leafCount (c i) + 1) + 1) hv.enum_of_fun .const hι (by poly)
    ⟨_, hy.leafCount, fun i => (HtOn.values (y i)).ht fun _ l => ⟨l, rfl⟩⟩ (low_dualFam hS hv.enum_of_fun low) (by poly)
    (by poly) fun i y k A hA h j => by
      rw [Int.cast_neg, abs_neg]
      refine (abs_multiple_le (c i) (h j) hA k).trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hA))
      have center : ∑ l, |c i l| ≤ 2 ^ (Fintype.card (ι i) + leafCount (c i)) :=
        sum_le_two_pow fun l => rat_abs_le_of_leafCount (leafCount_apply_le (c i) l)
      have one (n : ℕ) : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ one_le_two
      grw [growth i, center, pow_succ, pow_add 2 (b i), pow_succ]
      nlinarith [one (b i), one (Fintype.card (ι i) + leafCount (c i))]
  refine (loop.list_map (f := fun _ y => y ()) (by poly)).congr fun i => ?_
  exact map_scanl _ (fun _ _ => by simp [planes, sub_eq_add_neg]) ..

end

section
variable [∀ i, DecidableEq (ι i)] {a : Γ.ι → ℕ} (hS : Poly Γ S) (pos : ∀ i, (S i).PosDef) (ha : PBd Γ a)
  (near : ∀ i, ZNear (a i) (L i) (integerVectors (ι i)))
include hS pos ha near

/-- The short vectors of a lattice have small height. -/
theorem low_of_quad_le {J : Γ.ι → Type} {y : ∀ i, J i → ι i → ℚ} {c : Γ.ι → ℕ} (hc : PBd Γ c)
    (mem : ∀ i j, y i j ∈ L i) (short : ∀ i j, quad (S i) (y i j) ≤ 2 ^ c i) : Low Γ fun i => of (y i) :=
  ⟨_, by poly, fun i => ht_of_quad_le (pos i) (near i) (.inv_of_leafCount (S i)) (mem i) (short i)⟩

omit ha near in
/-- The automorphisms of a lattice have small height. -/
theorem small_isometry (hL : PBd Γ fun i => leafCount (L i)) (lat : ∀ i, (L i).IsLattice ℚ) :
    Small Γ (fun i => Matrix (ι i) (ι i) ℚ) fun i g => IsIsometry (S i) (L i) (S i) (L i) g :=
  have height i {g} (h : IsIsometry (S i) (L i) (S i) (L i) g) := h.ht (pos i) (near_std _) (near_std _)
  (Small.like hS (.rat (by poly) (by poly))).mono fun i _ h j k =>
    ⟨(height i h).den_le j k, (height i h).abs_le j k⟩

variable (hv : Poly Γ v) (basis : ∀ i, IsBasis (e i) (L i) ℚ) {R : Γ.ι → ℝ}
  (frame : ∀ i, IsFrame (S i) (L i) (v i) (R i))
include hv basis frame

theorem low_shortFrom : Low Γ fun i => of (shortFrom (S i) (e i) (v i)) :=
  have ⟨_, hm, ht⟩ := low_gram hS.enum_of_matrix.card_bd (.of_poly hS) (.of_poly hv.matrix_of)
  have short i := (frame i).shortFrom (pos i) (basis i)
  low_of_quad_le hS pos ha near (hv.enum_of_fun.un.bd.add hm) (short · |>.basis.mem)
    fun i => (short i).quad_le (pos i) (ht i)

/-- Lemma A.1: the two steps take polynomial time. -/
theorem poly_shortFrom [∀ i, Enc.Injective (ι i)] (he : Poly Γ e)
    (low : Low Γ fun i => of (e i) := .of_poly he.matrix_of) :
    (Poly Γ fun i => flagFrom (e i) (v i)) ∧ ((Poly Γ fun i => flagFrom (e i) (v i)) → Reducing Γ
      (fun i => rowsGram (gramOn (S i).bilin (e i)) (flagFrom (e i) (v i))) fun i => shortFrom (S i) (e i) (v i)) := by
  have hr := hv.enum_of_fun
  have hι := hS.enum_of_matrix.card_bd
  have matrices := poly_forms hS he hr hv.matrix_of.format low
  have map := ((low_gram hι (.of_poly hS) low).inv hr.card_bd).mul (low.mul (.of_poly hS) hι) hr.card_bd
  have coords : Poly Γ fun i => of fun k => intSolve (e i) (v i k) :=
    (low_intSolve hι map (.of_poly hv.matrix_of) pos basis fun i => (frame i).mem).sized (.const 1) (.of_enum hr hr)
      (.lam hr (poly_intSolve matrices.snd.weaken (hv.weaken.app .var) (fun _ => pos _) (fun _ => basis _)
        fun _ => (frame _).mem _))
  have full i := (frame i).det_coords_ne (pos i) (basis i)
  refine ⟨coords.flagBasis full hr, fun flag => ?_⟩
  have steps := matrices.fst.reducing flag (fun _ => rfl) (fun i => (pos i).isInner.posDef (basis i).indep)
    full coords.leafCount hr
  have zero := Poly.pi_zero hS.enum_of_matrix (.const (0 : ℚ))
  exact { steps with
    result rows := ((low_shortFrom hS pos ha near hv basis frame).resize (.const 1) hr hS.enum_of_matrix (.matrix_of
      (.lam hr (zero.weaken.latPoint_fin he.weaken ((steps.result rows).rows.weaken.app .var))))
      (.cells hv.matrix_of) :) }

end

theorem poly_dualRows_of_inv {r n : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}
    {W : ∀ i, Matrix (Fin (n i)) (Fin (r i)) ℤ} (inverse : Poly Γ fun i => (ratM (G i))⁻¹) (hW : Poly Γ W) :
    Poly Γ fun i => dualRows (G i) (W i) :=
  hW.rows.fun_map (φ := fun i y => (ratM (G i))⁻¹ *ᵥ ratV y) (.mulVec (.const 1) inverse.weaken Poly.var.ratV)

theorem poly_dualRows {r n : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}
    {W : ∀ i, Matrix (Fin (n i)) (Fin (r i)) ℤ} (hG : Poly Γ G) (hW : Poly Γ W) :
    Poly Γ fun i => dualRows (G i) (W i) := poly_dualRows_of_inv (hG.matrix_map Poly.var.rat_intCast).matrix_inv hW

end QL.Pair
