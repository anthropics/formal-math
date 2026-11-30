/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Counts.Steps.Round
public import QL.P01.Approx.Tidy
import QL.P01.Counts.Elementary.Digits
import QL.P01.Boot.Params
import QL.Quantum.Staged.Long.RowTrial
import QL.Run.Long.Rules.Flat
import QL.Comb.List.Split

/-! # Steps and bit lengths in the two stages and the outer iterations (Proposition D.4 for 17.12, 17.13, 17.15 part
2) -/

public section

namespace QL

open Approx Shape Boot Alg Approx.Model

/-! ## Tables of forms in polynomial time (Proposition D.4 for Constructions 17.12 and 17.13: the parts that call no
oracle) -/

namespace Approx.Kit

section
variable {δ : ℕ} (R : Kit δ) [R.Coded]

@[instance_reducible] noncomputable instance : InterfaceCode R.rootSig := ⟨enc, fun q => Coded.form q.1⟩

@[instance_reducible] noncomputable instance : InterfaceCode (R.descSig ⊞ R.rootSig) :=
  @instInterfaceCodeAdd R.descSig R.rootSig _ _

theorem enc_cast {ν ν' : Shape δ} (h : ν = ν') (c : R.Form ν) : enc (R.cast h c) = enc c := by subst h; rfl

end

/-- The computations of the data take polynomial time. -/
structure Fast (Γ : Ctx) {δ : Γ.ι → ℕ} (R : ∀ i, Kit (δ i)) [∀ i, (R i).Coded] : Prop where
  rank : PolyU Γ δ
  unit : Poly Γ fun i => (R i).unit
  blank {Δ : Ctx} {π} (o : Δ.Le Γ π) {ν : ∀ j, Shape (δ (π j))} : Shaped Δ ν →
    Poly Δ fun j => (R (π j)).blank (ν j)
  product {Δ : Ctx} {π} (o : Δ.Le Γ π) {ν : ∀ j, Shape (δ (π j))} {l : ∀ j, List (Σ μ, (R (π j)).Form μ)} :
    Flags Δ ν → Poly Δ l → (∀ j, shape (l j) = ν j) → Poly Δ fun j => (R (π j)).product (ν j) (l j)
  normal {Δ : Ctx} {π} (o : Δ.Le Γ π) {ν : ∀ j, Shape (δ (π j))} {l : ∀ j, List (Σ μ, (R (π j)).Form μ)}
    {ans : ∀ j, AllowedAnswers (R (π j)).rootSig} : Flags Δ ν → Poly Δ l → (∀ j, shape (l j) = ν j) →
    Feas Δ ans fun j => (R (π j)).normalText (ν j) (l j)
  /-- Lemma D.1 (c): products of lists of forms -/
  prodText {Δ : Ctx} {π} (o : Δ.Le Γ π) {S : Δ.ι → Interface} [∀ j, InterfaceCode (S j)]
    {ans : ∀ j, AllowedAnswers (S j)} {J : Δ.ι → Type}
    [∀ j, Enumeration (J j)] [∀ j, Enc (J j)] [∀ j, Enc.Injective (J j)] {ν : ∀ j, J j → Shape (δ (π j))}
    {l : ∀ j, J j → List (Σ μ, (R (π j)).Form μ)} : PolyEnum Δ J → Flags (Δ.all J) (fun p => ν p.1 p.2.1) →
    Poly (Δ.all J) (fun p => l p.1 p.2.1) → (∀ j a, shape (l j a) = ν j a) →
    Computed Δ ans (fun j => (R (π j)).prodText (ν j) (l j)) fun j a => (R (π j)).product (ν j a) (l j a)
  inj i ν : Enc.Injective ((R i).Ix ν)
  subRank {Δ : Ctx} {π} (o : Δ.Le Γ π) {Y : ∀ j, (R (π j)).Sub} : Poly Δ Y → Poly Δ fun j => (R (π j)).rank (Y j)
  ix {Δ : Ctx} {π} (o : Δ.Le Γ π) {ν : ∀ j, Shape (δ (π j))} : Flags Δ ν →
    PolyEnum Δ fun j => (R (π j)).Ix (ν j)
  lam {Δ : Ctx} {π} (o : Δ.Le Γ π) {ν : ∀ j, Shape (δ (π j))} {a : ∀ j, (R (π j)).Ix (ν j)} : Poly Δ ν → Poly Δ a →
    Poly Δ fun j => (R (π j)).lam (ν j) (a j)
  shapes {Δ : Ctx} {π} (o : Δ.Le Γ π) {D : Δ.ι → ℕ} : PolyU Δ D → PBd Δ (fun j => (D j + 2) ^ δ (π j)) →
    Poly Δ fun j => (R (π j)).shapes (D j)

end Approx.Kit

section
variable {Γ Δ : Ctx} {δ D : Γ.ι → ℕ} {R : ∀ i, Kit (δ i)} [∀ i, (R i).Coded]

theorem Approx.Kit.Fast.via (h : Fast Γ R) {π} (o : Δ.Le Γ π) : Fast Δ fun j => R (π j) :=
  ⟨PolyT.le h.rank o, PolyT.le h.unit o, fun p => h.blank (p.trans o), fun p => h.product (p.trans o),
    fun p => h.normal (p.trans o), fun p => h.prodText (p.trans o), fun _ => h.inj _, fun p => h.subRank (p.trans o),
    fun p => h.ix (p.trans o), fun p => h.lam (p.trans o), fun p => h.shapes (p.trans o)⟩

theorem Approx.Kit.Fast.weaken {α : Γ.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop} (h : Fast Γ R) :
    Fast (Γ.ext α P) fun p => R p.1 := h.via Ctx.Le.refl.ext

/-- The number `(2 D + 2)^(δ²)` bounds the work on the shapes with at most `2 D` columns. -/
abbrev Roomy (Γ : Ctx) (δ D : Γ.ι → ℕ) : Prop := PBd Γ fun i => room (δ i) (2 * D i)

variable {ν ν' : ∀ i, Shape (δ i)} {O C G C' : ∀ i, (R i).Tab (D i)} {c : ∀ i, (R i).Form (ν i)} {g m : Γ.ι → ℕ}

@[poly] theorem Roomy.work (hX : Roomy Γ δ D) (hν : Poly Γ ν) (h : ∀ i, (ν i).cols ≤ 2 * D i) :
    PBd Γ fun i => work (ν i) := (Flags.of_room hν hX h).work

@[poly] theorem Poly.kit_cast {h : ∀ i, ν i = ν' i} (hc : Poly Γ c) : Poly Γ fun i => (R i).cast (h i) (c i) :=
  hc.of_enc fun _ => (Kit.enc_cast ..).symm

theorem Roomy.count (hX : Roomy Γ δ D) (h : ∀ i, m i ≤ 2 * D i) : PBd Γ fun i => (m i + 2) ^ δ i :=
  hX.of_le fun i => (Nat.pow_le_pow_left (Nat.add_le_add_right (h i) 2) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_self_pow two_ne_zero _))

theorem PolyEnum.tab (hδ : PolyU Γ δ) (hD : PolyU Γ D) (hX : Roomy Γ δ D) :
    PolyEnum Γ fun i => Shape.upTo (δ i) (D i) := by poly [Roomy.count]

/-- The index of a table is short. -/
theorem Poly.tab_index (hδ : PolyU Γ δ) (hD : PolyU Γ D) : Poly (Γ.all fun i => upTo (δ i) (D i)) fun p => p.2.1.1 :=
  Poly.resize_small (Γ := Γ.all _) (P := fun p ν => ν.cols ≤ D p.1) Poly.var.val (Small.shape hδ.bd hD.toPoly).weaken
    fun p => Shape.mem_upTo.1 p.2.1.2

theorem Roomy.index (hX : Roomy Γ δ D) (hδ : PolyU Γ δ) (hD : PolyU Γ D) :
    Flags (Γ.all fun i => upTo (δ i) (D i)) fun p => p.2.1.1 :=
  .of_room (.tab_index hδ hD) hX.weaken fun p => (Shape.mem_upTo.1 p.2.1.2).trans (Nat.le_mul_of_pos_left _ two_pos)

namespace Poly

@[poly] theorem tab_set (hC : Poly Γ C) (hν : Poly Γ ν) (hc : Poly Γ c) :
    Poly Γ fun i => (C i).set (ν i) (c i) :=
  have hC : Poly Γ fun i (μ : upTo (δ i) (D i)) => C i μ := hC
  resize (hs := (hC.leafCount.add hc.leafCount).of_le fun i => by
    refine (leafCount_fun_le_add (fun μ : upTo (δ i) (D i) => C i μ)
      (g := fun μ : upTo (δ i) (D i) => (C i).set (ν i) (c i) μ)
      (c := fun μ => if ν i = μ.1 then QL.leafCount (c i) else 0) fun μ => ?_).trans ?_
    · unfold Kit.Tab.set; split <;> simp [QL.leafCount, Kit.enc_cast]
    · rw [← List.sum_toFinset _ Enumeration.nodup, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ (Finset.card_le_one.2 fun a ha b hb => Subtype.ext
        ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2))).trans_eq (one_mul _)) _) <|
  hν.share fun hν => hc.weaken.share fun hc => lam hC.enum_of_fun.weaken⁺ (by poly [Kit.Tab.set])

variable (hR : Kit.Fast Γ R) (hD : PolyU Γ D) (hX : Roomy Γ δ D)
include hR hD hX

derive_poly Kit.Tab.get given (ν.cols ≤ 2 * D)

@[poly] theorem tab_factor (hC : Poly Γ C) (hν : Poly Γ ν) (h : ∀ i, (ν i).cols ≤ 2 * D i) :
    Poly Γ fun i => (C i).factor (ν i) := by
  have entry := hν.sigma_mk (Kit.Tab.get.poly hR hD hX hC hν h)
  poly [Kit.Tab.factor]

@[poly] theorem tab_factors (hO : Poly Γ O) (hC : Poly Γ C) (hν : Poly Γ ν) (h : ∀ i, (ν i).cols ≤ 2 * D i) :
    Poly Γ fun i => (O i).factors (C i) (ν i) := by
  have sum i := (cols_add ..).symm.trans (congrArg Shape.cols (ν i).reduced_add)
  poly [Kit.Tab.factors]

theorem tab_blank : Poly Γ fun i => (fun ν => (R i).blank ν : (R i).Tab (D i)) :=
  lam (.tab hR.rank hD hX) (hR.blank Ctx.Le.refl.ext (hX.index hR.rank hD).toShaped)

/-- The shape and the factors of (17.4). -/
theorem tab_piece (hO : Poly Γ O) (hC : Poly Γ C) (hG : Poly Γ G) (hg : Poly Γ g) (hm : Poly Γ m) (h0 : ∀ i, 0 < g i)
    (hlt : ∀ i, g i < δ i) (hν : Poly Γ ν) (h : ∀ i, ν i ∈ Aset (δ i) (g i) (m i)) (hle : ∀ i, m i ≤ D i) :
    (Flags Γ fun i => QL.nuOf (g i) (m i) (ν i)) ∧ Poly Γ fun i => (O i).piece (C i) (G i) (g i) (m i) (ν i) := by
  have a i := (QL.mem_Aset.1 (h i)).1
  have b i : ((m i - (ν i).cols) • ω (δ i) (g i)).cols = m i - (ν i).cols := by simp [cols_ω (h0 i) (hlt i).le]
  have c i := cols_lamMinus_le (g := g i) (ν i)
  have d i := cols_lamPlus (h0 i) (hlt i) (h i)
  have sum i := congrArg Shape.cols ((O i).shape_piece (C i) (G i) (g i) (m i) (ν i))
  simp only [Kit.shape_append, Kit.shape_factor, Kit.shape_factors] at sum
  have hc : PBd Γ fun i => (ν i).cols := hD.bd.of_le fun i => (a i).trans (hle i)
  exact ⟨.of_room (by poly) hX (by grind [cols_add]), by poly⟩

end Poly

namespace Computed

open Poly

variable {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} (hR : Kit.Fast Γ R)
  (hD : PolyU Γ D) (hX : Roomy Γ δ D)
include hR hD hX

omit hD in
/-- One product of forms. -/
private theorem tab_prod {l : ∀ i, List (Σ μ, (R i).Form μ)} (hν : Poly Γ ν) (h : ∀ i, (ν i).cols ≤ 2 * D i)
    (hl : Poly Γ l) (prod : ∀ i, Kit.shape (l i) = ν i) :
    Computed Γ ans (fun i => (R i).prodText (fun _ : Unit => ν i) fun _ => l i) fun i _ => (R i).product (ν i) (l i) :=
  hR.prodText .refl .const (Flags.of_room hν hX h).unit hl.weaken fun i _ => prod i

/-- The normalization of the product of the forms `𝒢_g(a_g)`. -/
theorem tab_top {ans : ∀ i, AllowedAnswers (R i).rootSig} (hG : Poly Γ G) (hν : Poly Γ ν)
    (h : ∀ i, (ν i).cols ≤ 2 * D i) :
    Feas Γ ans fun i => (R i).normalText (ν i) ((G i).rows (ν i)) := by
  refine hR.normal .refl (.of_room hν hX h) ?_ fun i => (G i).shape_rows _
  poly
  intro p
  grw [cols_smul, cols_ω_le, mul_one, mult_le_cols]
  exact h _

/-- The forms for a square-root step. -/
theorem tab_rootIn (hO : Poly Γ O) (hC : Poly Γ C) (hC' : Poly Γ C') (hν : Poly Γ ν) (h : ∀ i, (ν i).cols ≤ 2 * D i)
    (h' : ∀ i a, ((R i).lam (ν i) a).cols ≤ 2 * D i) :
    Computed Γ ans (fun i => (R i).prodText ((R i).lam (ν i)) fun a => (O i).factors
      (if (ν i).cols < ((R i).lam (ν i) a).reduced.cols then C' i else C i) ((R i).lam (ν i) a))
      fun i => ((O i).rootIn (C i) (C' i) (ν i)).2 :=
  have := hR.inj
  have shape : Poly (Γ.all fun i => (R i).Ix (ν i)) fun p => (R p.1).lam (ν p.1) p.2.1 := by poly
  have cols (p : (Γ.all fun i => (R i).Ix (ν i)).ι) := h' p.1 p.2.1
  hR.prodText .refl (hR.ix .refl (.of_room hν hX h)) (.of_room shape hX.weaken cols) (by poly)
    fun _ _ => Kit.shape_factors ..

variable (hO : Poly Γ O) (hC : Poly Γ C) (hG : Poly Γ G) (hg : Poly Γ g) (hm : Poly Γ m) (h0 : ∀ i, 0 < g i)
  (hlt : ∀ i, g i < δ i) (hle : ∀ i, 2 * (m i + 1) ≤ D i)
include hO hC hG hg hm h0 hlt hle

/-- The form `𝒢_g(2m + 1)`; the number `m` of Construction 17.12 is `2m + 2` here. -/
theorem tab_odd : Computed Γ ans (fun i => (R i).prodText (fun _ : Unit => (2 * m i + 1) • ω _ (g i)) fun _ =>
    (G i).factor ((2 * m i) • ω _ (g i)) ++ (O i).factors (C i) (ω _ (g i))) fun i _ =>
      (R i).product _ ((G i).factor ((2 * m i) • ω _ (g i)) ++ (O i).factors (C i) (ω _ (g i))) := by
  have cols i := cols_ω (h0 i) (hlt i).le
  refine tab_prod hR hX (by poly) (by grind [cols_smul]) ?_ fun _ => by simp [succ_nsmul]
  poly; grind [cols_smul]

/-- The majorized form on which the improvement procedure is executed. -/
theorem tab_given : Computed Γ ans (fun i => (R i).prodText (fun _ : Unit => (2 * (m i + 1)) • ω _ (g i)) fun _ =>
    (G i).factor ((2 * m i) • ω _ (g i)) ++ (O i).factors (C i) (2 • ω _ (g i))) fun i _ =>
      (R i).product _ ((G i).factor ((2 * m i) • ω _ (g i)) ++ (O i).factors (C i) (2 • ω _ (g i))) := by
  have cols i := cols_ω (h0 i) (hlt i).le
  refine tab_prod hR hX (by poly) (by grind [cols_smul]) ?_ fun _ => Kit.Tab.shape_next ..
  poly <;> grind [cols_smul]

/-- The majorized forms on the summands. -/
theorem tab_pieces : Computed Γ ans (fun i => (R i).prodText
    (fun a : Pset (δ i) (g i) (m i + 1) => QL.nuOf (g i) (2 * (m i + 1)) a) fun a =>
      (O i).piece (C i) (G i) (g i) (2 * (m i + 1)) a)
      fun i a => (R i).product _ ((O i).piece (C i) (G i) (g i) (2 * (m i + 1)) a) := by
  let Δ := Γ.all fun i => Pset (δ i) (g i) (m i + 1)
  have mem (p : Δ.ι) := (QL.mem_Pset.1 p.2.1.2).1
  have shape : Poly Δ fun p => p.2.1.1 := resize_small (Γ := Δ) (P := fun p ν => ν.cols ≤ D p.1) var.val
    (Small.shape hR.rank.bd hD.toPoly).weaken fun p => (QL.mem_Aset.1 (mem p)).1.trans (hle _)
  have piece := tab_piece (Γ := Δ) (m := fun p => 2 * (m p.1 + 1)) hR.weaken hD.weaken hX.weaken hO.weaken hC.weaken
    hG.weaken hg.weaken (by poly) (fun _ => h0 _) (fun _ => hlt _) shape mem fun _ => hle _
  exact hR.prodText .refl (.Pset hR.rank hg (.of_le hm.nat_succ hD (by grind)) (hX.count (by grind))) piece.1 piece.2
    fun _ _ => Kit.Tab.shape_piece ..

end Computed

/-- A table is small if its entries are. -/
theorem Small.tab {P : ∀ i ν, (R i).Form ν → Prop} (hδ : PolyU Γ δ) (hD : PolyU Γ D) (hX : Roomy Γ δ D)
    (h : Small (Γ.all fun i => upTo (δ i) (D i)) (fun p => (R p.1).Form p.2.1) fun p => P p.1 p.2.1) :
    Small Γ (fun i => (R i).Tab (D i)) fun i C => ∀ ν, P i _ (C ν) :=
  have ⟨_, at_index, value_le⟩ := h
  have ⟨_, hm, uniform⟩ := at_index.of_ext ((shape hδ.bd hD.toPoly).of_leafCount_le
    fun _ ν _ => ⟨ν.1, Shape.mem_upTo.1 ν.2, le_rfl⟩)
  have index := PolyEnum.tab hδ hD hX
  .of_le (index.leafCount.add (index.enumCard.bd.mul hm)) fun i C hC =>
    leafCount_fun_le (fun ν : upTo (δ i) (D i) => C ν) fun ν => (value_le ⟨i, ν, trivial⟩ _ (hC ν)).trans (uniform ..)

end

/-! ## The stages and the outer iterations -/

variable {Γ Δ : Ctx} {δ N : Γ.ι → ℕ} {R : ∀ i, Kit (δ i)} [∀ i, (R i).Coded] {K : Consts} {η : Γ.ι → ℚ} {α : Γ.ι → Type}
  [∀ i, Lattice (α i)] [∀ i, BoundedOrder (α i)] {P : ∀ i, Setting K (N i) (δ i) (η i)} {Dg : ∀ i, Degree (α i)}

theorem Feas.bind_sum {α β γ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)] {S : Γ.ι → Interface}
    [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {t : ∀ i, Alg (S i) (α i ⊕ β i)}
    {k : ∀ i, α i ⊕ β i → Alg (S i) (γ i)} (h : Feas Γ ans t)
    (hf : Feas (Γ.ext α fun i a => (t i).Out (ans i) (.inl a)) (fun p => ans p.1) fun p => k p.1 (.inl p.2.1))
    (hg : Feas (Γ.ext β fun i b => (t i).Out (ans i) (.inr b)) (fun p => ans p.1) fun p => k p.1 (.inr p.2.1)) :
    Feas Γ ans fun i => (t i).bind (k i) := by
  refine h.bind (congr (sumCases (Γ := Γ.ext _ fun i => (t i).Out (ans i)) (f := fun p a => k p.1 (.inl a))
    (g := fun p b => k p.1 (.inr b)) .var ?_ ?_) fun ⟨_, r, _⟩ => by cases r <;> rfl)
  · exact feed (f := fun i a => k i (.inl a)) hf Ctx.Le.refl.ext⁺ .var fun p => p.2.2 ▸ p.1.2.2
  · exact feed (f := fun i b => k i (.inr b)) hg Ctx.Le.refl.ext⁺ .var fun p => p.2.2 ▸ p.1.2.2

variable (Γ) in
/-- What bounds the bit lengths of forms and of submodules; the polygons `p_𝒲` and the numbers `e^{Ω_sum}` take
polynomial time. -/
structure Approx.Model.Fast (X : ∀ i, Model (R i) (P i) (Dg i)) (T : ∀ i ν, (R i).Form ν → Prop) (A₀ : Γ.ι → ℚ)
    (y : Γ.ι → ℝ) : Prop where
  kit : Kit.Fast Γ R
  M : PolyU Γ fun i => (P i).M
  D : PolyU Γ fun i => (P i).D
  room : Roomy Γ δ fun i => (P i).D
  eta : Poly Γ η
  left : PBd Γ fun i => (P i).left (A₀ i)
  tame : ∀ i, (X i).Tame (T i) (A₀ i) (y i)
  fine : Small (Γ.all fun i => upTo (δ i) (P i).D) (fun p => (R p.1).Form p.2.1) fun p => (X p.1).Fine (T p.1) (y p.1)
  term : Small Γ (fun i => (R i).Sub) fun i Y => (Dg i).IsTerm ((X i).sat Y)
  polygon {Δ : Ctx} {π} (o : Δ.Le Γ π) {S : Δ.ι → Interface} [∀ j, InterfaceCode (S j)]
    {ans : ∀ j, AllowedAnswers (S j)}
    {W : ∀ j, List (R (π j)).Sub} : Poly Δ W → Feas Δ ans fun j => (R (π j)).polygonText (W j)
  sum {Δ : Ctx} {π} (o : Δ.Le Γ π) {W : ∀ j, List (R (π j)).Sub} {A : Δ.ι → ℚ} {g m : Δ.ι → ℕ} :
    (Poly Δ fun j => (R (π j)).polygon (W j)) → Poly Δ A → Poly Δ g → Poly Δ m →
    (∀ j, ⊥ ∈ chainOf (X (π j)).sat (W j) ∧ ⊤ ∈ chainOf (X (π j)).sat (W j) ∧
      0 ≤ A j ∧ A j ≤ A₀ (π j) ∧ g j < δ (π j) ∧ m j ≤ (P (π j)).D) →
    Poly Δ fun j => (R (π j)).sumBound (W j) (A j) (g j) (m j)

variable {X : ∀ i, Model (R i) (P i) (Dg i)} {T : ∀ i ν, (R i).Form ν → Prop} {A₀ A : Γ.ι → ℚ} {y : Γ.ι → ℝ}
  {O C C' G : ∀ i, (R i).Tab (P i).D} {W : ∀ i, List (R i).Sub} {g m l : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}

theorem Approx.Model.Fast.le (h : Fast Γ X T A₀ y) {π} (o : Δ.Le Γ π) :
    Fast Δ (fun j => X (π j)) (fun j => T (π j)) (fun j => A₀ (π j)) fun j => y (π j) :=
  ⟨h.kit.via o, PolyT.le h.M o, PolyT.le h.D o, h.room.le o, PolyT.le h.eta o,
    h.left.le o, fun _ => h.tame _,
    h.fine.le (Δ := Δ.all fun j => upTo (δ (π j)) (P (π j)).D) (o.ext.cut .var fun _ => trivial),
    h.term.le o, fun p => h.polygon (p.trans o), fun p => h.sum (p.trans o)⟩

variable (hK : K.Good) (hX : Fast Γ X T A₀ y) (hO : Poly Γ O) (hC : Poly Γ C)
include hX

theorem Small.fine_at (hν : Poly Γ ν) (h : ∀ i, (ν i).cols ≤ (P i).D) :
    Small Γ (fun i => (R i).Form (ν i)) fun i => (X i).Fine (T i) (y i) :=
  hX.fine.le (Δ := Γ) (Ctx.Le.refl.cut (x := fun i => ⟨ν i, mem_upTo.2 (h i)⟩) hν.subtypeMk fun _ => trivial)

theorem Small.entry : Small Γ (fun i => (R i).Tab (P i).D) fun i C => ∀ μ, (X i).Entry (T i) (y i) (C μ) :=
  tab (P := fun i _ => (X i).Entry (T i) (y i)) hX.kit.rank hX.D hX.room <|
    (hX.kit.blank Ctx.Le.refl.ext (hX.room.index hX.kit.rank hX.D).toShaped).small.or hX.fine

include hO hC in
theorem Small.entries : Small Γ (fun i => (R i).Tab (P i).D) fun i => (X i).Entries (T i) (y i) (O i) (C i) := by
  let ok i (q : ℕ × ℕ) := 0 < q.1 ∧ q.1 < δ i ∧ 2 * q.2 < (P i).D
  have s : Small Γ _ ok := ((nat_le hX.kit.rank.toPoly).prod (nat_le hX.D.toPoly)).mono (by grind)
  have c (p : (Γ.ext _ ok).ι) := cols_ω p.2.2.1 p.2.2.2.1.le
  have d (p : (Γ.ext _ ok).ι) := p.2.2.2.2
  have w : Poly (Γ.ext _ ok) _ := .shape_ω hX.kit.rank.weaken Poly.var.fst
  have v := ((Poly.const 2).nat_mul Poly.var.snd).shape_smul w
  have plain : Small (Γ.ext _ ok) _ fun p => (X p.1).Plain (T p.1) (y p.1) (C p.1) :=
    (Kit.Tab.get.poly hX.kit.weaken hX.D.weaken hX.room.weaken hC.weaken v (by grind [cols_smul])).small.or
      (Small.fine_at (hX.le Ctx.Le.refl.ext) v (by grind [cols_smul]))
  have odd := Flags.of_room ((((Poly.const 2).nat_mul Poly.var.snd).nat_add (.const 1)).shape_smul w) hX.room.weaken
    fun p => by
      have := c p
      have := d p
      grind [cols_smul]
  have factors := Poly.tab_factors hX.kit.weaken hX.D.weaken hX.room.weaken hO.weaken hC.weaken w (by grind)
  obtain ⟨b, hb, le⟩ := s.sigma (τ := fun i (q : ℕ × ℕ) => (R i).Form ((2 * q.2 + 1) • ω (δ i) q.1))
    (Q := fun i (q : ℕ × ℕ) c' => ∃ c, (X i).Plain (T i) (y i) (C i) c ∧
      c' = (R i).product _ (⟨(2 * q.2) • ω (δ i) q.1, c⟩ :: (O i).factors (C i) (ω (δ i) q.1)))
    (plain.image (hX.kit.weaken.product Ctx.Le.refl.ext odd.weaken ((v.weaken.sigma_mk .var).cons factors.weaken)
      fun _ => (congrArg _ (Kit.shape_factors ..)).trans (succ_nsmul ..).symm))
  refine (tab (P := fun i _ x => leafCount x ≤ leafCount (C i) ∨ (X i).Fine (T i) (y i) x ∨ leafCount x ≤ b i)
    hX.kit.rank hX.D
    hX.room ((of_le hC.leafCount.weaken fun _ _ h => h).or (hX.fine.or (of_le hb.weaken fun _ _ h => h)))).mono
    fun i G h ν => (h ν).imp (fun e => (congrArg leafCount e).trans_le (leafCount_apply_le (fun μ => C i μ) ν))
      (.imp_right ?_)
  obtain ⟨_, mem⟩ := ν
  rintro ⟨g, j, h0, hg, -, rfl, x, hx, e⟩
  have cols := mem_upTo.1 mem
  exact (Nat.le_add_left ..).trans (le i ⟨(g, j), _⟩ ⟨⟨h0, hg, by simpa [cols_ω h0 hg.le] using cols⟩, x, hx, e⟩)

/-- Proof of D.4, Step 1, second item: the numbers `A`. -/
theorem Small.power (hA : Poly Γ A₀) : Small Γ (fun _ => ℚ) fun i => (X i).Power (A₀ i) :=
  have last : Poly Γ fun i => η i / (4 * tau (δ i)) := by poly
  have factor : Poly Γ fun i => (1 - 1 / (4 * tau (δ i)) : ℚ) := by poly
  (last.small.or (pow_mul factor hA hX.left)).mono
    fun _ _ => .imp_right fun ⟨n, h, e⟩ => ⟨n, (Nat.le_add_right ..).trans h, e⟩

theorem Small.chain [∀ i, (R i).Plain] : Small Γ (fun i => List (R i).Sub) fun i W => ∃ O C A, (X i).Inv O C W A :=
  (hX.term.list (hX.kit.rank.bd.add (.const 1))).mono fun _ _ ⟨_, _, _, I⟩ => ⟨I.length_le, I.term⟩

include hO hC in
/-- The data that Construction 17.12 hands to the improvement procedure. -/
private theorem ascentData [∀ i, (R i).Plain] {ans} (hG : Poly Γ G) (hg : Poly Γ g) (hm : Poly Γ m) (h0 : ∀ i, 0 < g i)
    (hlt : ∀ i, g i < δ i) (hle : ∀ i, 2 * (m i + 1) ≤ (P i).D)
    (hp : Poly Γ fun i => (R i).polygon (W i)) (hA : Poly Γ A) (I : ∀ i, (X i).Inv (O i) (C i) (W i) (A i))
    (le : ∀ i, A i ≤ A₀ i) :
    Computed Γ ans (fun i => ascentData (O i) (C i) ((R i).polygon (W i)) (A i) (g i) (m i) (G i)) fun i =>
      ((O i).fillOdd (C i) (G i) (g i) (m i), ((O i).descIn (C i) ((O i).fillOdd (C i) (G i) (g i) (m i)) (W i) (A i)
        (g i) (m i)).2) := by
  have odd : Poly Γ fun i => (2 * m i + 1) • ω (δ i) (g i) := by poly
  refine ⟨.step_bind (by poly) ?_, fun _ => plain_ascentData ..⟩
  kept c := Computed.tab_odd hX.kit hX.D hX.room hO hC hG hg hm h0 hlt hle
  kept filled := Computed.step (.tab_set hG odd (c.app (.const ())))
  kept given := Computed.tab_given hX.kit hX.D hX.room hO hC filled hg hm h0 hlt hle
  kept pieces := Computed.tab_pieces hX.kit hX.D hX.room hO hC filled hg hm h0 hlt hle
  kept bound := Computed.step (hX.sum .refl hp hA hg ((Poly.const 2).nat_mul hm.nat_succ)
    fun _ => ⟨(I _).bot, (I _).top, mod_cast (I _).slack.nonneg, le _, hlt _, hle _⟩)
  exact .pure (filled.mk ((given.app (.const ())).mk (pieces.mk bound)))

variable (I : ∀ i, (X i).Inv (O i) (C i) (W i) (A i)) (le : ∀ i, A i ≤ A₀ i)
include hK hO hC I le

namespace Feas

section Polygon
variable (hp : Poly Γ fun i => (R i).polygon (W i)) (hA : Poly Γ A)
include hp hA

theorem ascentStep [∀ i, (R i).Plain] (hG : Poly Γ G) (hg : Poly Γ g) (hm : Poly Γ m) (h :
    ∀ i, 0 < g i ∧ g i < δ i ∧ (P i).M ≤ 2 * m i ∧
    2 * (m i + 1) ≤ (P i).D ∧ (X i).Reached (W i) (A i) (G i) (g i) (2 * m i)) :
    Feas Γ (fun i => (X i).descTidy (T i)) fun i =>
      ascentStep (O i) (C i) ((R i).polygon (W i)) (A i) (g i) (m i) (G i) := by
  have hm' := (Poly.const 2).nat_mul (hm.nat_add (.const 1))
  have hν := hm'.shape_smul (.shape_ω hX.kit.rank hg)
  have answer : Small Γ _ fun i => (X i).descTidy (T i)
      ((O i).descIn (C i) ((O i).fillOdd (C i) (G i) (g i) (m i)) (W i) (A i) (g i) (m i)) := by
    refine ((Small.fine_at hX hν fun i => ?_).sum hX.term).mono fun i r hr => ?_
    · rw [cols_smul, cols_ω (h i).1 (h i).2.1.le, mul_one]; exact (h i).2.2.2.1
    · have := (h i).2.2.2.2.answer_tidy hK (hX.tame i) (I i) (le i) (h i).1 (h i).2.1 (h i).2.2.1 (h i).2.2.2.1 hr
      cases r; exacts [this, this.term]
  refine (ascentData hX hO hC hG hg hm (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2.2.1) hp hA I
    le).keep
    fun o data => ?_
  exact .bind_sum (.ask (PolyT.cons ((hg.mk hm.nat_succ).le o) data.snd) (answer.le o))
    (by poly) (by poly)

/-- The loops over `g` and `m`, which read the polygon. -/
private theorem ascentRows [∀ i, (R i).Plain] : Feas Γ (fun i => (X i).descTidy (T i)) fun i =>
    Alg.forEachUntil (List.range' 1 (δ i - 1)) (C i) fun g G =>
      Alg.forEachUntil (List.range' ((P i).M / 2) ((P i).D / 2 - (P i).M / 2)) G
        (Approx.ascentStep (O i) (C i) ((R i).polygon (W i)) (A i) g) := by
  have hD := hX.D; have hM := hX.M
  refine .forEachUntil (fun i u G => (X i).Reached (W i) (A i) G (1 + u.length) (P i).M ∧
    (X i).Entries (T i) (y i) (O i) (C i) G) (fun i => ⟨reached_start hK (I i).toStageIn, entries_self⟩)
    (fun i u g v G G' e h o => ?_) ((Small.entries hX hO hC).mono fun _ _ ⟨_, _, _, h⟩ => h.2) (by poly) hC ?_
  · obtain ⟨rfl, hl⟩ := List.range'_eq_append_cons e
    simpa [add_assoc] using h.1.row_tidy hK (hX.tame i) (I i) (le i) (by omega) (by omega) h.2 _ o
  have key (i) {g G} (h : ∃ u v, List.range' 1 (δ i - 1) = u ++ g :: v ∧
      (X i).Reached (W i) (A i) G (1 + u.length) (P i).M ∧ (X i).Entries (T i) (y i) (O i) (C i) G) :
      0 < g ∧ g < δ i ∧ (X i).Reached (W i) (A i) G g (P i).M ∧ (X i).Entries (T i) (y i) (O i) (C i) G := by
    obtain ⟨u, v, e, h⟩ := h
    obtain ⟨rfl, hl⟩ := List.range'_eq_append_cons e
    exact ⟨by omega, by omega, h⟩
  have pos (i) {u : List ℕ} {m v} (e : List.range' ((P i).M / 2) ((P i).D / 2 - (P i).M / 2) = u ++ m :: v) :
      m = (P i).M / 2 + u.length ∧ (P i).M ≤ 2 * m ∧ 2 * (m + 1) ≤ (P i).D := by
    obtain ⟨a, ha⟩ := (P i).even_M hK
    have := List.range'_eq_append_cons e; omega
  refine .forEachUntil (fun p u G => (X p.1).Reached (W p.1) (A p.1) G p.2.1.1 (2 * ((P p.1).M / 2 + u.length)) ∧
    (X p.1).Entries (T p.1) (y p.1) (O p.1) (C p.1) G) (fun p => ?_) (fun p u m v G G' e h o => ?_)
    ((Small.entries hX hO hC).weaken.mono fun _ _ ⟨_, _, _, h⟩ => h.2)
    (Poly.list_range' (hM.toPoly.nat_div (.const 2)) ((hD.un_div (.const 2)).un_sub (hM.un_div (.const 2)))).weaken
    (.snd .var) (ascentStep hK (hX.le Ctx.Le.refl.ext⁺) hO.weaken⁺ hC.weaken⁺ (fun p => I p.1.1)
      (fun p => le p.1.1) hp.weaken⁺ hA.weaken⁺ (.snd .var)
      (.resize_small (.fst (.weaken .var)) (.nat_le hX.kit.rank.toPoly.weaken⁺) fun p => (key _ p.1.2.2).2.1.le)
      (.resize_small (.fst .var) (.nat_le hD.toPoly.weaken⁺) fun p => by
        obtain ⟨u, v, e, -⟩ := p.2.2; have := pos _ e; omega) fun p => ?_)
  · obtain ⟨a, ha⟩ := (P p.1).even_M hK
    simpa [show 2 * ((P p.1).M / 2) = (P p.1).M by omega] using (key _ p.2.2).2.2
  · obtain ⟨rfl, h1, h2⟩ := pos _ e
    simpa [add_assoc] using h.1.step_tidy hK (hX.tame _) (I _) (le _) (key _ p.2.2).1 (key _ p.2.2).2.1 h1 h2 h.2 _ o
  · obtain ⟨u, v, e, h⟩ := p.2.2
    have ⟨h0, h1, h2⟩ := pos _ e
    exact ⟨(key _ p.1.2.2).1, (key _ p.1.2.2).2.1, h1, h2, h0 ▸ h.1⟩

end Polygon

section First
variable (hW : Poly Γ W) (hA : Poly Γ A)
include hW hA

variable [∀ i, (R i).Plain]

/-- Proposition D.4 for Construction 17.12. -/
theorem firstStage : Feas Γ (fun i => (X i).descTidy (T i)) fun i => firstStage (P i).M (O i) (C i) (W i) (A i) := by
  kept hp := Computed.mk (hX.polygon .refl hW) fun _ => Kit.Plain.polygon ..
  exact ascentRows hK hX hO hC I le hp hA

theorem stageRound : Feas Γ (fun i => (X i).descTidy (T i)) fun i => stageRound (P i).M (O i) (C i) (A i) (W i) :=
  have adjoined : Poly (Γ.all fun i => (R i).Sub) fun p => (R p.1).adjoin p.2.1 (W p.1) :=
    (hX.kit.subRank Ctx.Le.refl.ext .var).share fun rank => .list_orderedInsert Poly.var.weaken hW.weaken⁺
      (rank.weaken.nat_le (hX.kit.subRank Ctx.Le.refl.ext.ext.ext .var))
  have term i Y (out : (Approx.firstStage (P i).M (O i) (C i) (W i) (A i)).Out ((X i).descTidy (T i)) (.inr Y)) :=
    ((firstStage_spec hK (I i).toStageIn).sure _ (out.mono fun _ _ h => h.1)).term
  .bind_sum (firstStage hK hX hO hC I le hW hA) (by poly) <| .bind
    (.step _ (.feed (f := fun i Y => (R i).adjoin Y (W i)) adjoined Ctx.Le.refl.ext
      (.resize_small .var hX.term.weaken fun p => term _ _ p.2.2) fun _ => trivial)) (by poly)

theorem stages :
    Feas Γ (fun i => (X i).descTidy (T i)) fun i => .loop (Approx.stageRound (P i).M (O i) (C i) (A i)) (W i) := by
  have inv (i W') (r : Alg.Reach ((X i).descTidy (T i)) (Approx.stageRound (P i).M (O i) (C i) (A i)) (W i) W') :
      (X i).Inv (O i) (C i) W' (A i) :=
    r.inv (I := ((X i).Inv (O i) (C i) · (A i))) (I i) fun _ _ h o =>
      ((h.stageRound_abides hK).sure _ (o.mono fun _ _ h => h.1)).1
  exact .loop hW (stageRound hK (hX.le Ctx.Le.refl.ext) hO.weaken hC.weaken (fun p => inv _ _ p.2.2) (fun p => le p.1)
    .var hA.weaken) ((Small.chain hX).mono fun i _ r => ⟨_, _, _, inv i _ r⟩)

end First

theorem rootStep [∀ i, (R i).Plain] (hC' : Poly Γ C') (hν : Poly Γ ν) (h0 : ∀ i, ν i ≠ 0)
    (hD : ∀ i, 2 * (ν i).cols ≤ (P i).D) (built : ∀ i, (X i).Built (T i) (y i) (O i) (C i) (G i) (ν i).cols (C' i)) :
    Feas Γ (fun i => (X i).rootTidy (T i)) fun i => rootStep (O i) (C i) (ν i) (C' i) := by
  have cols i a : ((R i).lam (ν i) a).cols ≤ 2 * (P i).D := by
    have := cols_le_of_le ((X i).lam_le _ a (h0 i))
    grind [cols_smul]
  have answer := (Small.fine_at hX hν (by grind)).mono fun i c hc =>
    (built i).answer hK (hX.tame i) (I i) (le i) (h0 i) (hD i) hc
  refine .step_bind hν <| (Computed.tab_rootIn hX.kit hX.D hX.room hO hC hC' hν (by grind) cols).keep fun o forms => ?_
  exact .bind (.ask (PolyT.cons (hν.le o) forms) (answer.le o))
    (.pure (.tab_set (hC'.le o).weaken (hν.le o).weaken .var))

theorem rootRow [∀ i, (R i).Plain] (shapes : Poly Γ fun i => (R i).shapes (P i).D) (hC' : Poly Γ C') (hl : Poly Γ l)
    (pos : ∀ i, 1 ≤ l i) (hD : ∀ i, 2 * l i ≤ (P i).D)
    (built : ∀ i, (X i).Built (T i) (y i) (O i) (C i) (G i) (l i) (C' i)) :
    Feas Γ (fun i => (X i).rootTidy (T i)) fun i => rootRow (O i) (C i) (l i) (C' i) := by
  refine .forEach (fun i _ => (X i).Built (T i) (y i) (O i) (C i) (G i) (l i)) built (fun i _ _ _ _ e h => ?_)
    ((Small.entry hX).mono fun _ _ ⟨_, _, _, h⟩ => h.entry) (shapes.list_filter (by poly)) hC' ?_
  · obtain ⟨-, e⟩ := of_filter_eq e
    exact e ▸ Built.step hK (hX.tame i) (I i) (le i) (e ▸ h) (cols_pos.1 (e ▸ pos i)) (e ▸ hD i)
  · refine rootStep (Γ := Γ.ext _ _) (G := fun p => G p.1) hK (hX.le Ctx.Le.refl.ext) hO.weaken hC.weaken
      (fun p => I p.1) (fun p => le p.1) (.snd .var)
      (.resize_small (.fst .var) (.shape hX.kit.rank.bd.weaken hX.D.toPoly.weaken) fun p => ?_)
      (fun p => ?_) (fun p => ?_) fun p => ?_
    all_goals
      obtain ⟨u, v, e, h⟩ := p.2.2
      obtain ⟨-, e⟩ := of_filter_eq e
    exacts [by grind, cols_pos.1 (e ▸ pos _), e ▸ hD _, e ▸ h]

omit hK hO hC I le in
theorem topStep (hG : Poly Γ G) (hC' : Poly Γ C') (hν : Poly Γ ν) (hD : ∀ i, (ν i).cols ≤ 2 * (P i).D) :
    Feas Γ (fun i => (X i).rootTidy (T i)) fun i => topStep (G i) (ν i) (C' i) :=
  .step_bind hν <| .bind (Computed.tab_top hX.kit hX.D hX.room hG hν hD) (.pure (.tab_set hC'.weaken hν.weaken .var))

variable [∀ i, (R i).Plain]

omit hO hC in
theorem topRows (shapes : Poly Γ fun i => (R i).shapes (P i).D)
    (blank : Poly Γ fun i => (fun ν => (R i).blank ν : (R i).Tab (P i).D)) (hG : Poly Γ G)
    (h : ∀ i, (X i).Forms (W i) (A i) (G i)) :
    Feas Γ (fun i => (X i).rootTidy (T i)) fun i => topRows (G i) := by
  refine .forEach (fun i => (G i).TopAt) (fun _ _ => ⟨nofun, fun _ => rfl⟩)
    (fun i _ _ _ _ e => topStep_sure (G i) (of_filter_eq e).1)
    ((Small.entry hX).mono fun i _ ⟨u, _, _, filled⟩ μ => ?_) (shapes.list_filter (by poly)) blank ?_
  · by_cases mem : μ.1 ∈ u
    exacts [(filled μ).1 mem ▸ entry_top hK (hX.tame i) (I i) (le i) (h i) μ, .inl ((filled μ).2 mem)]
  refine topStep (Γ := Γ.ext _ _) (hX.le Ctx.Le.refl.ext) hG.weaken (.snd .var)
    (.resize_small (.fst .var) (.shape hX.kit.rank.bd.weaken hX.D.toPoly.weaken) fun p => ?_) fun p => ?_
  all_goals
    obtain ⟨u, v, e, -⟩ := p.2.2
    grind [of_filter_eq e]

theorem rootRows (shapes : Poly Γ fun i => (R i).shapes (P i).D) (hC' : Poly Γ C')
    (built : ∀ i, (X i).Built (T i) (y i) (O i) (C i) (G i) ((P i).D / 2) (C' i)) :
    Feas Γ (fun i => (X i).rootTidy (T i)) fun i =>
      Alg.forEach (List.range' 1 ((P i).D / 2)).reverse (C' i) (Approx.rootRow (O i) (C i)) := by
  have round (i) {u v : List ℕ} {l} (e : (List.range' 1 ((P i).D / 2)).reverse = u ++ l :: v) :
      l = (P i).D / 2 - u.length ∧ 1 ≤ l := by
    have := List.reverse_range'_eq_append_cons e
    omega
  refine .forEach (fun i u => (X i).Built (T i) (y i) (O i) (C i) (G i) ((P i).D / 2 - u.length))
    built (fun i u l _ _ e h => ?_)
    ((Small.entry hX).mono fun _ _ ⟨_, _, _, h⟩ => h.entry) (by poly) hC' ?_
  · obtain ⟨e, pos⟩ := round i e
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' pos
    have next : (P i).D / 2 - (u ++ [l + 1]).length = l := by simp; omega
    exact next.symm ▸ Built.row hK (hX.tame i) (I i) (le i) (e ▸ h) (by omega)
  refine rootRow (Γ := Γ.ext _ _) (G := fun p => G p.1) hK (hX.le Ctx.Le.refl.ext) hO.weaken hC.weaken
    (fun p => I p.1) (fun p => le p.1) shapes.weaken (.snd .var)
    (.resize_small (.fst .var) (.nat_le hX.D.toPoly.weaken) fun p => ?_) (fun p => ?_) (fun p => ?_) fun p => ?_
  all_goals
    obtain ⟨u, v, e, h⟩ := p.2.2
    obtain ⟨e, pos⟩ := round _ e
  exacts [by omega, pos, by omega, e ▸ h]

/-- Proposition D.4 for Construction 17.13. -/
theorem secondStage (shapes : Poly Γ fun i => (R i).shapes (P i).D)
    (blank : Poly Γ fun i => (fun ν => (R i).blank ν : (R i).Tab (P i).D)) (hG : Poly Γ G)
    (h : ∀ i, (X i).Forms (W i) (A i) (G i)) :
    Feas Γ (fun i => (X i).rootTidy (T i)) fun i => secondStage (O i) (C i) (G i) :=
  .bind (topRows hK hX I le shapes blank hG h) <| rootRows (Γ := Γ.ext _ _) (G := fun p => G p.1) hK
    (hX.le Ctx.Le.refl.ext) hO.weaken hC.weaken (fun p => I p.1) (fun p => le p.1) shapes.weaken .var fun p =>
      topRows_sure _ ((X p.1).mem_shapes _) _ p.2.2 ▸ built_top hK (hX.tame _) (I _) (le _) (h _)

theorem outerRound (shapes : Poly Γ fun i => (R i).shapes (P i).D)
    (blank : Poly Γ fun i => (fun ν => (R i).blank ν : (R i).Tab (P i).D)) (hW : Poly Γ W) (hA : Poly Γ A) :
    Feas Γ (fun i => (X i).tidy (T i)) fun i => outerRound (P i).M (η i) (O i) (W i, A i, C i) := by
  have sure i r (out : (Alg.loop (Approx.stageRound (P i).M (O i) (C i) (A i)) (W i)).inl.Out ((X i).tidy (T i)) r) :=
    ((I i).stages_abides hK).sure _ ((out_inl.1 out).mono fun _ _ h => h.1)
  unfold Approx.outerRound
  keep test : Poly Γ fun i => decide (η i / (4 * tau (δ i)) < A i) := by poly
  refine .ite test.eq_true (.bind (.inl (stages hK hX hO hC I le hW hA).weakenSub) (.bind (.inr ?_) ?_)) (by poly)
  · exact secondStage (Γ := Ctx.ext _ _ _) (W := fun p => p.2.1.1) hK (hX.le Ctx.Le.refl.ext⁺) hO.weaken⁺
      hC.weaken⁺ (fun p => (sure _ _ p.2.2).1) (fun p => le p.1) shapes.weaken⁺ blank.weaken⁺ (.snd .var)
      fun p => (sure _ _ p.2.2).2
  · refine .step_let (by poly) (.pure (.inl (.mk ?_ (.mk .var (.weaken .var)))))
    exact .resize_small (.fst (.weaken (.weaken .var))) (Small.chain hX).weaken⁺
      fun p => ⟨_, _, _, (sure _ _ p.1.1.2.2).1⟩

omit I le in
/-- Proposition D.4 for Construction 17.15, part 2. -/
theorem cycles (hW : Poly Γ W) (hA : Poly Γ A₀) (I : ∀ i, (X i).Inv (O i) (C i) (W i) (A₀ i)) :
    Feas Γ (fun i => (X i).tidy (T i)) fun i => cycles (P i).M (η i) (O i) (C i) (W i) (A₀ i) := by
  have shapes : Poly Γ fun i => (R i).shapes (P i).D := hX.kit.shapes .refl hX.D (hX.room.count (by grind))
  have blank := Poly.tab_blank hX.kit hX.D hX.room
  have M := hX.M
  have D := hX.D
  replace hX := { hX with M, D }
  refine .loop (hW.mk (hA.mk hC)) (outerRound hK (hX.le Ctx.Le.refl.ext) hO.weaken (.snd (.snd .var))
    (fun p => ((I _).reach_tidy hK (hX.tame _) p.2.2).1) (fun p => ((I _).reach_tidy hK (hX.tame _) p.2.2).2.1)
    shapes.weaken blank.weaken
    (.resize_small (.fst .var) (Small.chain hX).weaken fun p => ⟨_, _, _, ((I _).reach_tidy hK (hX.tame _) p.2.2).1⟩)
    (.resize_small (.fst (.snd .var)) (Small.power hX hA).weaken
      fun p => ((I _).reach_tidy hK (hX.tame _) p.2.2).2.2.1)) (((Small.chain hX).prod ((Small.power hX hA).prod
      (hC.small.or (Small.entry hX)))).mono fun i s r => ?_)
  have := (I _).reach_tidy hK (hX.tame _) r
  exact ⟨⟨_, _, _, this.1⟩, this.2.2⟩

end Feas

end QL
