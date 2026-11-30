/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Enum
public import QLStatement.Base.Math.Vectors

/-! TRUSTED. Shapes and the sets of partitions of Part 3 of paper 1 (Definitions 15.10, 16.1, 16.3), the numbers of
Definition 21.10 with (16.5), and lists of shapes. -/

public section

namespace QL

/-! ## Shapes (Definition 15.10) -/

section

open Finset

/-- Definition 15.10: a shape is a partition with at most δ parts. -/
structure Shape (δ : ℕ) where
  /-- The parts ν_1 ≥ … ≥ ν_δ ≥ 0. -/
  part : Fin δ → ℕ
  antitone' : Antitone part

namespace Shape

variable {δ : ℕ}

instance : FunLike (Shape δ) (Fin δ) ℕ where
  coe := part
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ h; congr

@[ext] theorem ext {ν ν' : Shape δ} (h : ∀ a, ν a = ν' a) : ν = ν' := DFunLike.ext _ _ h

theorem antitone (ν : Shape δ) : Antitone ν := ν.antitone'

instance : DecidableEq (Shape δ) := DFunLike.coe_injective.decidableEq

instance : Zero (Shape δ) := ⟨⟨0, antitone_const⟩⟩

instance : Add (Shape δ) := ⟨fun ν ν' => ⟨ν + ν', ν.antitone.add ν'.antitone⟩⟩

instance : SMul ℕ (Shape δ) :=
  ⟨fun k ν => ⟨k • ν, fun _ _ h => Nat.mul_le_mul_left k (ν.antitone h)⟩⟩

@[simp] theorem coe_zero : ⇑(0 : Shape δ) = 0 := rfl

@[simp] theorem coe_add (ν ν' : Shape δ) : ⇑(ν + ν') = ν + ν' := rfl

@[simp] theorem coe_smul (k : ℕ) (ν : Shape δ) : ⇑(k • ν) = k • ⇑ν := rfl

instance : AddCommMonoid (Shape δ) :=
  DFunLike.coe_injective.addCommMonoid _ coe_zero coe_add fun _ _ => coe_smul _ _

/-- The length of row a (from 0), zero for a ≥ δ. -/
@[expose] def row (ν : Shape δ) (a : ℕ) : ℕ := extendByZero ν a

@[simp] theorem row_coe (ν : Shape δ) (a : Fin δ) : ν.row a = ν a := extendByZero_fin _ _

theorem row_of_lt (ν : Shape δ) {a : ℕ} (h : a < δ) : ν.row a = ν ⟨a, h⟩ := extendByZero_of_lt _ h

theorem row_of_le (ν : Shape δ) {a : ℕ} (h : δ ≤ a) : ν.row a = 0 := extendByZero_of_le _ h

theorem ext_row {ν ν' : Shape δ} (h : ∀ a < δ, ν.row a = ν'.row a) : ν = ν' :=
  ext fun a => by simpa using h a a.2

theorem row_antitone (ν : Shape δ) : Antitone ν.row := fun a b hab => by
  rcases lt_or_ge b δ with hb | hb
  · rw [ν.row_of_lt hb, ν.row_of_lt (hab.trans_lt hb)]; exact ν.antitone hab
  · simp [ν.row_of_le hb]

@[simp] theorem row_zero (a : ℕ) : (0 : Shape δ).row a = 0 := by simp [row, extendByZero]

@[simp] theorem row_add (ν ν' : Shape δ) (a : ℕ) : (ν + ν').row a = ν.row a + ν'.row a := by
  unfold row extendByZero; split <;> simp

@[simp] theorem row_smul (k : ℕ) (ν : Shape δ) (a : ℕ) : (k • ν).row a = k * ν.row a := by
  unfold row extendByZero; split <;> simp

@[simp] theorem row_sum {ι : Type*} (s : Finset ι) (f : ι → Shape δ) (a : ℕ) :
    (∑ i ∈ s, f i).row a = ∑ i ∈ s, (f i).row a :=
  map_sum (⟨⟨fun ν => ν.row a, row_zero a⟩, fun _ _ => row_add _ _ a⟩ : Shape δ →+ ℕ) f s

/-- The fundamental weight ω_g = (1^g, 0^{δ-g}); ω_0 = 0. -/
@[expose] def ω (δ g : ℕ) : Shape δ :=
  ⟨fun a => if (a : ℕ) < g then 1 else 0, fun a b h => by
    have : (a : ℕ) ≤ b := h
    dsimp only; split_ifs <;> omega⟩

@[simp] theorem ω_apply (g : ℕ) (a : Fin δ) : ω δ g a = if (a : ℕ) < g then 1 else 0 := rfl

theorem row_ω {g : ℕ} (hg : g ≤ δ) (a : ℕ) : (ω δ g).row a = if a < g then 1 else 0 := by
  rcases lt_or_ge a δ with h | h
  · rw [row_of_lt _ h, ω_apply]
  · simp [row_of_le _ h]; omega

@[simp] theorem ω_zero : ω δ 0 = 0 := by ext; simp

/-- Definition 15.10: the number ν_1 of columns. -/
@[expose] def cols (ν : Shape δ) : ℕ := ν.row 0

/-- Definition 15.10: the number a_g of columns of length g (zero for g = 0 and for g > δ). -/
@[expose] def mult (ν : Shape δ) (g : ℕ) : ℕ := ν.row (g - 1) - ν.row g

/-- The length of the k-th column from the left (from 0); these lengths decrease, and vanish for k ≥ ν_1. -/
@[expose] def colLen (ν : Shape δ) (k : ℕ) : ℕ := #{a | k < ν a}

/-- The number |ν| of boxes. -/
@[expose] def size (ν : Shape δ) : ℕ := ∑ a, ν a

@[simp] theorem cols_zero : (0 : Shape δ).cols = 0 := row_zero 0

@[simp] theorem cols_smul (k : ℕ) (ν : Shape δ) : (k • ν).cols = k * ν.cols := row_smul _ _ 0

theorem cols_ω {g : ℕ} (h0 : 0 < g) (hg : g ≤ δ) : (ω δ g).cols = 1 := by
  simp [cols, row_ω hg, h0]

theorem cols_ω_le (g : ℕ) : (ω δ g).cols ≤ 1 := by
  unfold cols row extendByZero
  split <;> simp only [ω_apply, Nat.zero_le]
  split <;> simp

theorem row_le_cols (ν : Shape δ) (a : ℕ) : ν.row a ≤ ν.cols := ν.row_antitone a.zero_le

theorem le_cols (ν : Shape δ) (a : Fin δ) : ν a ≤ ν.cols := by simpa using ν.row_le_cols a

@[simp] theorem cols_eq_zero {ν : Shape δ} : ν.cols = 0 ↔ ν = 0 :=
  ⟨fun h => ext fun a => by have := ν.le_cols a; simp; omega, fun h => by simp [h]⟩

@[simp] theorem mult_zero (g : ℕ) : (0 : Shape δ).mult g = 0 := by simp [mult]

@[simp] theorem mult_add (ν ν' : Shape δ) (g : ℕ) : (ν + ν').mult g = ν.mult g + ν'.mult g := by
  have := ν.row_antitone (Nat.sub_le g 1); have := ν'.row_antitone (Nat.sub_le g 1)
  simp only [mult, row_add]; omega

@[simp] theorem mult_smul (k : ℕ) (ν : Shape δ) (g : ℕ) : (k • ν).mult g = k * ν.mult g := by
  simp [mult, Nat.mul_sub]

@[simp] theorem mult_sum {ι : Type*} (s : Finset ι) (f : ι → Shape δ) (g : ℕ) :
    (∑ i ∈ s, f i).mult g = ∑ i ∈ s, (f i).mult g :=
  map_sum (⟨⟨fun ν => ν.mult g, mult_zero g⟩, fun _ _ => mult_add _ _ g⟩ : Shape δ →+ ℕ) f s

theorem mult_ω {g : ℕ} (h0 : 0 < g) (hg : g ≤ δ) (g' : ℕ) :
    (ω δ g).mult g' = if g' = g then 1 else 0 := by
  simp only [mult, row_ω hg]; split_ifs <;> omega

theorem colLen_le (ν : Shape δ) (k : ℕ) : ν.colLen k ≤ δ := by
  simpa [colLen] using card_le_univ ({a | k < ν a} : Finset (Fin δ))

/-- The box in row a and column k lies in the diagram. -/
theorem lt_colLen_iff (ν : Shape δ) {a k : ℕ} : a < ν.colLen k ↔ k < ν.row a := by
  constructor
  · intro h
    by_contra hk
    refine absurd h (not_lt.2 ?_)
    rw [colLen, ← card_range a]
    refine card_le_card_of_injOn Fin.val (fun b hb => ?_) Fin.val_injective.injOn
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at hb ⊢
    by_contra hab
    have := ν.row_antitone (not_lt.1 hab)
    rw [row_coe] at this
    omega
  · intro h
    have ha : a < δ := by by_contra ha; simp [ν.row_of_le (not_lt.1 ha)] at h
    have : Iic (⟨a, ha⟩ : Fin δ) ⊆ ({b | k < ν b} : Finset (Fin δ)) := fun b hb => by
      rw [ν.row_of_lt ha] at h
      simpa using h.trans_le (ν.antitone (mem_Iic.1 hb))
    simpa [colLen] using card_le_card this

theorem colLen_antitone (ν : Shape δ) : Antitone ν.colLen := fun _ _ h =>
  card_le_card fun a => by simp only [mem_filter, mem_univ, true_and]; omega

theorem colLen_pos {ν : Shape δ} {k : ℕ} : 0 < ν.colLen k ↔ k < ν.cols := ν.lt_colLen_iff

theorem colLen_eq_zero {ν : Shape δ} {k : ℕ} : ν.colLen k = 0 ↔ ν.cols ≤ k := by
  have := colLen_pos (ν := ν) (k := k); omega

theorem colLen_le_iff (ν : Shape δ) {r k : ℕ} : ν.colLen k ≤ r ↔ ν.row r ≤ k := by
  have := ν.lt_colLen_iff (a := r) (k := k); omega

theorem card_lt_colLen (ν : Shape δ) {l : ℕ} (hl : ν.cols ≤ l) (a : ℕ) :
    #{k ∈ range l | a < ν.colLen k} = ν.row a := by
  have := ν.row_le_cols a
  rw [← card_range (ν.row a)]
  congr 1
  ext k
  simp [lt_colLen_iff]
  omega

theorem card_colLen_eq (ν : Shape δ) {l g : ℕ} (hl : ν.cols ≤ l) (hg : 0 < g) :
    #{k ∈ range l | ν.colLen k = g} = ν.mult g := by
  have := ν.row_le_cols (g - 1)
  rw [mult, ← Nat.card_Ico]
  congr 1
  ext k
  have h1 := ν.lt_colLen_iff (a := g) (k := k); have h2 := ν.lt_colLen_iff (a := g - 1) (k := k)
  simp only [mem_filter, mem_range, mem_Ico]; omega

/-- A shape is the sum of its columns. -/
theorem sum_ω_colLen (ν : Shape δ) {l : ℕ} (hl : ν.cols ≤ l) :
    ∑ k ∈ range l, ω δ (ν.colLen k) = ν :=
  ext_row fun a _ => by simp [row_ω (ν.colLen_le _), ← ν.card_lt_colLen hl a]

theorem colLen_smul_ω {g : ℕ} (hg : g ≤ δ) (m k : ℕ) :
    (m • ω δ g).colLen k = if k < m then g else 0 := by
  refine eq_of_forall_lt_iff fun a => ?_
  rw [lt_colLen_iff, row_smul, row_ω hg]; split_ifs <;> omega

@[simp] theorem size_zero : (0 : Shape δ).size = 0 := by simp [size]

@[simp] theorem size_add (ν ν' : Shape δ) : (ν + ν').size = ν.size + ν'.size := by
  simp [size, sum_add_distrib]

@[simp] theorem size_sum {ι : Type*} (s : Finset ι) (f : ι → Shape δ) :
    (∑ i ∈ s, f i).size = ∑ i ∈ s, (f i).size :=
  map_sum (⟨⟨size, size_zero⟩, size_add⟩ : Shape δ →+ ℕ) f s

theorem size_eq_sum_row (ν : Shape δ) : ν.size = ∑ a ∈ range δ, ν.row a := (sum_range_extendByZero _).symm

theorem size_ω {g : ℕ} (hg : g ≤ δ) : (ω δ g).size = g := by
  rw [size_eq_sum_row, sum_congr rfl fun a _ => row_ω hg a, ← card_filter]
  conv_rhs => rw [← card_range g]
  congr 1
  ext
  simp
  omega

/-- |ν| is the sum of the lengths of the columns. -/
theorem size_eq_sum_colLen (ν : Shape δ) {l : ℕ} (hl : ν.cols ≤ l) :
    ν.size = ∑ k ∈ range l, ν.colLen k := by
  conv_lhs => rw [← ν.sum_ω_colLen hl, size_sum]
  exact sum_congr rfl fun k _ => size_ω (ν.colLen_le k)

theorem cols_le_size (ν : Shape δ) : ν.cols ≤ ν.size := by
  rw [ν.size_eq_sum_colLen le_rfl]
  simpa using card_nsmul_le_sum (range ν.cols) ν.colLen 1 fun k hk => colLen_pos.2 (mem_range.1 hk)

@[simp] theorem size_eq_zero {ν : Shape δ} : ν.size = 0 ↔ ν = 0 :=
  ⟨fun h => cols_eq_zero.1 (by have := ν.cols_le_size; omega), fun h => by simp [h]⟩

/-- The shapes with at most D columns. -/
@[expose] noncomputable def upTo (δ D : ℕ) : Finset (Shape δ) :=
  (Fintype.piFinset fun _ : Fin δ => range (D + 1)).preimage (⇑) DFunLike.coe_injective.injOn

@[simp] theorem mem_upTo {D : ℕ} {ν : Shape δ} : ν ∈ upTo δ D ↔ ν.cols ≤ D := by
  simp only [upTo, mem_preimage, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]
  refine ⟨fun h => ?_, fun h a => (ν.le_cols a).trans h⟩
  unfold cols row extendByZero; split <;> simp [h]

end Shape

/-- Section 14.1: t_g = g (δ - g). -/
@[expose] def tg (δ g : ℕ) : ℕ := g * (δ - g)

/-- Section 14.1: τ = ⌊δ²/4⌋. -/
@[expose] def tau (δ : ℕ) : ℕ := δ ^ 2 / 4

/-- Section 14.1: δ₀ = ⌊δ/2⌋. -/
@[expose] def delta0 (δ : ℕ) : ℕ := δ / 2

end

/-! ## Shapes with a_δ = 0 and the dominance order (Definition 16.1) -/

section

open Finset

variable {δ : ℕ}

section Dom

variable {R : Type*} [AddCommMonoid R]

/-- The sum of the first g coordinates. -/
@[expose] def psum (x : Fin δ → R) (g : ℕ) : R := ∑ a : Fin δ with a.val < g, x a

theorem psum_eq_sum_range (x : Fin δ → R) (g : ℕ) : psum x g = ∑ a ∈ range g, extendByZero x a := by
  refine sum_of_injOn Fin.val Fin.val_injective.injOn (fun a ha => by simpa using ha)
    (fun a ha h => extendByZero_of_le _ (not_lt.1 fun h' => h ⟨⟨a, h'⟩, by simpa using ha, rfl⟩)) (by simp)

theorem psum_succ (x : Fin δ → R) (g : ℕ) : psum x (g + 1) = psum x g + extendByZero x g := by
  simp [psum_eq_sum_range, sum_range_succ]

variable [PartialOrder R]

/-- Definition 16.1 (b): the dominance order x ≤ x'. -/
@[expose] def Dom (x x' : Fin δ → R) : Prop := (∀ g, psum x g ≤ psum x' g) ∧ psum x δ = psum x' δ

theorem Dom.refl (x : Fin δ → R) : Dom x x := ⟨fun _ => le_rfl, rfl⟩

theorem Dom.trans {x y z : Fin δ → R} (h : Dom x y) (h' : Dom y z) : Dom x z :=
  ⟨fun g => (h.1 g).trans (h'.1 g), h.2.trans h'.2⟩

theorem Dom.antisymm [IsCancelAdd R] {x y : Fin δ → R} (h : Dom x y) (h' : Dom y x) : x = y := by
  funext a
  have e : ∀ g, psum x g = psum y g := fun g => (h.1 g).antisymm (h'.1 g)
  have := e (a + 1)
  rw [psum_succ, psum_succ, e a] at this
  simpa using this

end Dom

/-- Definition 16.1 (c): u(x) = Σ_{g ≤ δ} (x_g - x_{g+1}) u(g), where x_{δ+1} = 0. -/
@[expose] def extend (u : ℕ → ℝ) (x : Fin δ → ℝ) : ℝ := ∑ g ∈ Icc 1 δ, (extendByZero x (g - 1) - extendByZero x g) * u g

namespace Shape

/-- The dominance order on shapes. -/
instance : PartialOrder (Shape δ) where
  le ν ν' := Dom ⇑ν ⇑ν'
  le_refl _ := Dom.refl _
  le_trans _ _ _ := Dom.trans
  le_antisymm _ _ h h' := DFunLike.coe_injective (h.antisymm h')

/-- Definition 16.1 (a): λ° = λ - a_δ ω_δ. -/
@[expose] def reduced (ν : Shape δ) : Shape δ :=
  ⟨fun a => ν a - ν.mult δ, fun _ _ h => Nat.sub_le_sub_right (ν.antitone h) _⟩

/-- Definition 16.1 (a): a shape is reduced if a_δ = 0. -/
@[expose] def IsReduced (ν : Shape δ) : Prop := ν.mult δ = 0

instance : DecidablePred (IsReduced (δ := δ)) := fun _ => inferInstanceAs (Decidable (_ = 0))

/-- u(ν) for a shape ν; the number p_U(ν) of Definition 15.10 is ν.eval p_U. -/
@[expose] def eval (ν : Shape δ) (u : ℕ → ℝ) : ℝ := extend u fun a => ν a

/-- Definition 16.1 (c): f(ν) is u(ν) for u(g) = t_g. -/
@[expose] def f (ν : Shape δ) : ℝ := ν.eval fun g => tg δ g

end Shape

end

/-! ## The shapes ν(α) (Definition 16.3) -/

section

open Finset

section

open Shape

variable {δ g m j : ℕ}

/-- Definition 16.3: 𝒜_m, the partitions with at most min{g, δ - g} parts and α_1 ≤ m. -/
@[expose] noncomputable def Aset (δ g m : ℕ) : Finset (Shape δ) := {α ∈ upTo δ m | α.row (min g (δ - g)) = 0}

/-- Definition 16.3: 𝒫_j, the α ≠ ∅ in 𝒜_{2j} with |α| even. -/
@[expose] noncomputable def Pset (δ g j : ℕ) : Finset (Shape δ) := {α ∈ Aset δ g (2 * j) | α ≠ 0 ∧ Even α.size}

/-- (16.1): λ⁻(α) = Σ_{k ≤ a} ω_{g - c_k}. -/
@[expose] def lamMinus (g : ℕ) (α : Shape δ) : Shape δ := ∑ k ∈ range α.cols, ω δ (g - α.colLen k)

/-- (16.1): λ⁺(α) = Σ_{k ≤ a} ω_{g + c_k}. -/
@[expose] def lamPlus (g : ℕ) (α : Shape δ) : Shape δ := ∑ k ∈ range α.cols, ω δ (g + α.colLen k)

/-- (16.1): ν(α) = 2 (m - a) ω_g + λ⁻(α) + λ⁺(α). -/
@[expose] def nuOf (g m : ℕ) (α : Shape δ) : Shape δ := (2 * (m - α.cols)) • ω δ g + lamMinus g α + lamPlus g α

theorem mem_Aset {α : Shape δ} : α ∈ Aset δ g m ↔ α.cols ≤ m ∧ α.row (min g (δ - g)) = 0 := by
  simp [Aset]

theorem mem_Pset {α : Shape δ} : α ∈ Pset δ g j ↔ α ∈ Aset δ g (2 * j) ∧ α ≠ 0 ∧ Even α.size :=
  mem_filter

theorem zero_mem_Aset : (0 : Shape δ) ∈ Aset δ g m := by simp [mem_Aset]

theorem colLen_le_of_mem {α : Shape δ} (hα : α ∈ Aset δ g m) (k : ℕ) : α.colLen k ≤ min g (δ - g) :=
  α.colLen_le_iff.2 (by simp [(mem_Aset.1 hα).2])

/-- (16.1), second line: ν(α) = (2m - α_g, …, 2m - α_1, α_1, …, α_{δ-g}). -/
theorem row_nuOf {α : Shape δ} (hg : g < δ) (hα : α ∈ Aset δ g m) (a : ℕ) :
    (nuOf g m α).row a = if a < g then 2 * m - α.row (g - 1 - a) else α.row (a - g) := by
  have hc := colLen_le_of_mem hα
  have hm := (mem_Aset.1 hα).1
  have e1 : (lamMinus g α).row a = #{k ∈ range α.cols | a < g - α.colLen k} := by
    rw [lamMinus, row_sum, card_filter]; exact sum_congr rfl fun k _ => row_ω (by omega) a
  have e2 : (lamPlus g α).row a = #{k ∈ range α.cols | a < g + α.colLen k} := by
    rw [lamPlus, row_sum, card_filter]
    exact sum_congr rfl fun k _ => row_ω (by have := hc k; omega) a
  rw [nuOf, row_add, row_add, row_smul, row_ω hg.le, e1, e2]
  split_ifs with h
  · have h1 := card_filter_add_card_filter_not (s := range α.cols) fun k => g - 1 - a < α.colLen k
    rw [α.card_lt_colLen le_rfl, card_range] at h1
    rw [filter_congr (q := fun k => ¬g - 1 - a < α.colLen k) fun k _ => by omega,
      filter_true_of_mem (p := fun k => a < g + α.colLen k) fun k _ => by omega, card_range]
    omega
  · rw [filter_false_of_mem fun k _ => by omega, ← α.card_lt_colLen le_rfl,
      filter_congr (q := fun k => a - g < α.colLen k) fun k _ => by omega]
    simp

theorem nuOf_injOn (hg : g < δ) : Set.InjOn (nuOf (δ := δ) g m) (Aset δ g m) := fun α hα β hβ h => by
  refine ext_row fun a _ => ?_
  rcases lt_or_ge a (min g (δ - g)) with ha | ha
  · have := congrArg (·.row (g + a)) h
    simpa [row_nuOf hg hα, row_nuOf hg hβ] using this
  · have h1 := α.row_antitone ha; have h2 := β.row_antitone ha
    rw [(mem_Aset.1 hα).2] at h1
    rw [(mem_Aset.1 hβ).2] at h2
    omega

end

/-! ## The numbers ε_α and w_α (Definition 21.10) and (16.5) -/

/-- Definition 21.10: 𝖻_e = binom(t + e, t). -/
@[expose] def bE (t e : ℕ) : ℕ := (t + e).choose t

/-- Definition 21.10: e_* = 4 t + 8. -/
@[expose] def eStar (t : ℕ) : ℕ := 4 * t + 8

/-- (21.2): the number 2^t 𝖻_e² min{1, (δ₀ e / m)^{e/2}} (with 0⁰ = 1), for t = t_g and e = |α|. -/
@[expose] noncomputable def epsBound (δ g m : ℕ) (α : Shape δ) : ℝ :=
  2 ^ tg δ g * (bE (tg δ g) α.size : ℝ) ^ 2 *
    min 1 (((delta0 δ : ℝ) * α.size / m) ^ ((α.size : ℝ) / 2))

/-- Definition 21.10: w_α = ε_α for |α| < e_*, and (3j)^t ε_α otherwise. -/
@[expose] noncomputable def wOf (δ g j : ℕ) (ε : Shape δ → ℝ) (α : Shape δ) : ℝ :=
  if α.size < eStar (tg δ g) then ε α else (3 * j : ℝ) ^ tg δ g * ε α

/-- (16.5), for given g and m = 2j. -/
structure WeightBound (δ g j : ℕ) (w : Shape δ → ℝ) : Prop where
  small : ∀ e : ℕ, 2 ≤ e → (e : ℝ) ≤ (2 * j : ℝ) ^ (1 / 4 : ℝ) →
    ∑ α ∈ Pset δ g j with α.size = e, w α ≤ Real.exp (δ ^ 2 * e) * (2 * j : ℝ) ^ (-(e : ℝ) / 8)
  all : ∀ e : ℕ, 2 ≤ e → ∑ α ∈ Pset δ g j with α.size = e, w α ≤ (2 * j : ℝ) ^ (2 * δ ^ 2)

end

/-! ## Lists of shapes -/

open Shape

variable {δ : ℕ}

instance : Enc (Shape δ) := ⟨fun ν => enc (ν : Fin δ → ℕ)⟩

/-- The shapes with at most D columns. -/
@[expose] noncomputable def Shape.list (δ D : ℕ) : List (Shape δ) :=
  (Enumeration.list : List (Fin δ → Fin (D + 1))).filterMap fun f =>
    if h : Antitone fun a => (f a).val then some ⟨_, h⟩ else none

theorem Shape.mem_list {D : ℕ} {ν : Shape δ} : ν ∈ Shape.list δ D ↔ ν.cols ≤ D := by
  simp only [Shape.list, List.mem_filterMap, Enumeration.complete, true_and, Option.dite_none_right_eq_some,
    Option.some.injEq]
  constructor
  · rintro ⟨f, h, rfl⟩
    unfold cols row extendByZero; split
    exacts [Nat.le_of_lt_succ (f _).2, Nat.zero_le _]
  · exact fun h => ⟨fun a => ⟨ν a, Nat.lt_succ_of_le ((ν.le_cols a).trans h)⟩, ν.antitone, rfl⟩

theorem Shape.nodup_list (δ D : ℕ) : (Shape.list δ D).Nodup :=
  Enumeration.nodup.filterMap fun f g ν hf hg => by
    simp only [Option.mem_def, Option.dite_none_right_eq_some, Option.some.injEq] at hf hg
    obtain ⟨_, rfl⟩ := hf; obtain ⟨_, e⟩ := hg
    exact funext fun a => Fin.ext (congrArg (· a) e).symm

/-- A set of shapes with at most D columns, in the order of the list. -/
@[expose, reducible]
noncomputable def Shape.enum (s : Finset (Shape δ)) (D : ℕ) (h : ∀ ν ∈ s, ν.cols ≤ D) : Enumeration s where
  list := (Shape.list δ D).filterMap fun ν => if h : ν ∈ s then some ⟨ν, h⟩ else none
  nodup := (Shape.nodup_list δ D).filterMap (by grind)
  complete ν := List.mem_filterMap.2 ⟨ν.1, mem_list.2 (h _ ν.2), by simp [ν.2]⟩

noncomputable instance {D : ℕ} : Enumeration (upTo δ D) := Shape.enum _ D fun _ => mem_upTo.1

noncomputable instance {g m : ℕ} : Enumeration (Aset δ g m) := Shape.enum _ m fun _ h => (mem_Aset.1 h).1

noncomputable instance {g j : ℕ} : Enumeration (Pset δ g j) :=
  Shape.enum _ (2 * j) fun _ h => (mem_Aset.1 (mem_Pset.1 h).1).1

end QL
