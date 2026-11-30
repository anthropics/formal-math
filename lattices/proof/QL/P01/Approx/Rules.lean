/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Course.Plain
public import QLStatement.P01.Text.Three.Approx
import QL.Lattice.Slope.PolygonOf
public import QL.P01.Shape.Basic
public import QLStatement.P01.Lemmas.Three.Slack
import QL.P01.Shape.Dominance

/-! What Sections 17.5 and 17.6 use of majorized forms on the lattices L_ν (Proposition 17.9), and families of them
(Definition 17.11). The two stages are algorithms that call the square-root step and the improvement procedure; `Kit`
holds the data they handle, `Model` its meaning. `QL/P01/Approx/Kit` gives both for a lattice U. -/

public section

open Real Finset

namespace QL.Approx

open Shape Boot

namespace Kit

variable {δ : ℕ} {R : Kit δ} {D : ℕ} {ν ν' : Shape δ}

theorem Tab.get_set_self (C : R.Tab D) (c : R.Form ν) (h0 : ν ≠ 0) (h : ν.cols ≤ D) : (C.set ν c).get ν = c := by
  simp [get, set, h0, h, cast]

theorem Tab.get_set_ne (C : R.Tab D) (c : R.Form ν) (h : ν ≠ ν') : (C.set ν c).get ν' = C.get ν' := by
  simp [get, set, h]

theorem Tab.get_eq (C : R.Tab D) (h0 : ν ≠ 0) (h : ν.cols ≤ D) : C.get ν = C ⟨ν, mem_upTo.2 h⟩ := by
  simp [get, h0, h]

/-- A property of all entries is kept if the new entry has it. -/
theorem Tab.forall_set {C : R.Tab D} (Q : ∀ μ : upTo δ D, R.Form μ → Prop) (hC : ∀ μ, Q μ (C μ)) {c : R.Form ν}
    (hc : ∀ h, Q ⟨ν, h⟩ c) (μ) : Q μ (C.set ν c μ) := by
  obtain ⟨μ, hμ⟩ := μ
  unfold set
  split_ifs with same
  · obtain rfl : ν = μ := same
    exact hc hμ
  · exact hC _

theorem Tab.factor_set_ne (C : R.Tab D) (c : R.Form ν) (h : ν ≠ ν') : (C.set ν c).factor ν' = C.factor ν' := by
  rw [factor, factor, C.get_set_ne c h]

/-- 𝒞(λ) reads the table at λ° only. -/
theorem Tab.factors_set_ne (O C : R.Tab D) (c : R.Form ν) (h : ν ≠ ν'.reduced) :
    O.factors (C.set ν c) ν' = O.factors C ν' := by
  unfold factors
  split_ifs with reduced
  · exact C.factor_set_ne c (reduced.reduced_eq ▸ h)
  · rw [C.factor_set_ne c h]

/-- The shape of the product of the forms in a list. -/
@[expose] def shape (l : List (Σ μ, R.Form μ)) : Shape δ := (l.map (·.1)).sum

@[simp] theorem shape_append (l l' : List (Σ μ, R.Form μ)) : shape (l ++ l') = shape l + shape l' := by simp [shape]

@[simp] theorem shape_factor (C : R.Tab D) (ν) : shape (C.factor ν) = ν := by
  unfold Tab.factor
  split_ifs <;> simp [shape, *]

@[simp] theorem shape_factors (O C : R.Tab D) (ν) : shape (O.factors C ν) = ν := by
  unfold Tab.factors
  split_ifs <;> simp [reduced_add]

/-- The product on L_ν of the forms in a list, as it is computed. -/
@[expose] noncomputable def product (R : Kit δ) (ν) (l : List (Σ μ, R.Form μ)) : R.Form ν :=
  have : Nonempty (Unit → R.Form ν) := ⟨fun _ => R.blank ν⟩
  (R.prodText (fun _ : Unit => ν) fun _ => l).val ()

/-- The form that the normalization returns. -/
@[expose] noncomputable def normal (R : Kit δ) {ν} (c : R.Form ν) : R.Form ν :=
  have : Nonempty (R.Form ν) := ⟨c⟩; (R.normalText ν [⟨ν, c⟩]).val

/-- The vertices of p_𝒲 that are computed. -/
@[expose] noncomputable def polygon (R : Kit δ) (W : List R.Sub) : List (ℕ × ℚ) := (R.polygonText W).val

/-- The number e^{Ω_sum} that is computed. -/
@[expose] noncomputable def sumBound (R : Kit δ) (W : List R.Sub) (A : ℚ) (g m : ℕ) : ℚ := R.sum (R.polygon W) A g m

/-- The normalization, the products and the polygon p_𝒲 need no call and no loop. -/
class Plain (R : Kit δ) : Prop where
  normal : ∀ {S ν l}, shape l = ν → (R.normalText (S := S) ν l).Plain (R.normal (R.product ν l))
  prod : ∀ {S} {J : Type} [Enumeration J] [Enc J] {ν : J → Shape δ} {l}, (∀ j, shape (l j) = ν j) →
    (R.prodText (S := S) ν l).Plain fun j => R.product (ν j) (l j)
  polygon : ∀ S W, (R.polygonText (S := S) W).Plain (R.polygon W)

end Kit

section Products

variable {δ : ℕ} {R : Kit δ} {D : ℕ}

namespace Kit.Tab

variable (O C G : R.Tab D) (g i m : ℕ)

/-- (17.4): the factors of 𝒢_g(m - a) ⊗ 𝒢_g(m - a) ⊗ 𝒞(λ⁻(α)) ⊗ 𝒞(λ⁺(α)). -/
abbrev piece (a : Shape δ) : List (Σ μ, R.Form μ) :=
  G.factor ((m - a.cols) • ω δ g) ++ G.factor ((m - a.cols) • ω δ g) ++
    O.factors C (lamMinus g a) ++ O.factors C (lamPlus g a)

theorem shape_piece (a : Shape δ) : shape (O.piece C G g m a) = nuOf g m a := by
  simp only [shape_append, shape_factor, shape_factors, nuOf, two_mul, add_smul]

/-- The factors 𝒢_g(2i) and 𝒞(j ω_g). -/
theorem shape_next (j : ℕ) : shape (G.factor ((2 * i) • ω δ g) ++ O.factors C (j • ω δ g)) = (2 * i + j) • ω δ g := by
  simp [add_smul]

/-- Construction 17.12: 𝒢_g(m - 1) is the product of 𝒢_g(m - 2) and 𝒞(ω_g), for m = 2i + 2. -/
@[expose] noncomputable def fillOdd : R.Tab D :=
  G.set ((2 * i + 1) • ω δ g) (R.product _ (G.factor ((2 * i) • ω δ g) ++ O.factors C (ω δ g)))

/-- Construction 17.12, parts 1 to 3: the input of the improvement procedure for m = 2i + 2. -/
@[expose] noncomputable def descIn (W : List R.Sub) (A : ℚ) (g i : ℕ) : R.descSig.Query :=
  ⟨(g, i + 1), R.product _ (G.factor ((2 * i) • ω δ g) ++ O.factors C (2 • ω δ g)),
    fun a => R.product _ (O.piece C G g (2 * (i + 1)) a), R.sumBound W A g (2 * (i + 1))⟩

/-- The factors 𝒢_g(a_g) for ν = ∑ a_g ω_g. -/
abbrev rows (ν : Shape δ) : List (Σ μ, R.Form μ) := (List.range' 1 δ).flatMap fun g => G.factor (ν.mult g • ω δ g)

/-- A sum over these factors is a sum over g. -/
theorem sum_rows {M : Type} [AddCommMonoid M] (f : (Σ μ, R.Form μ) → M) (ν : Shape δ) :
    ((G.rows ν).map f).sum = ∑ g ∈ Icc 1 δ, ((G.factor (ν.mult g • ω δ g)).map f).sum := by
  rw [rows, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, ← List.sum_toFinset _ List.nodup_range']
  exact sum_congr (by ext; simp; omega) fun _ _ => rfl

theorem shape_rows (ν : Shape δ) : shape (G.rows ν) = ν :=
  (G.sum_rows _ ν).trans ((sum_congr rfl fun _ _ => shape_factor ..).trans ν.sum_mult_smul_ω)

/-- Construction 17.13, part 2: the given form on L_λ is 𝒞'(λ) if λ° has more columns than ν, and 𝒞(λ) otherwise. -/
@[expose] noncomputable def rootIn (C' : R.Tab D) (ν : Shape δ) : R.rootSig.Query :=
  ⟨ν, fun a => R.product _ (O.factors (if ν.cols < (R.lam ν a).reduced.cols then C' else C) (R.lam ν a))⟩

end Kit.Tab

variable [R.Coded] [R.Plain] (O C G : R.Tab D)

/-- The data that Construction 17.12 hands to the improvement procedure. -/
theorem plain_ascentData (W A g i) :
    (ascentData O C (R.polygon W) A g i G).Plain
      (O.fillOdd C G g i, (O.descIn C (O.fillOdd C G g i) W A g i).2) := by
  refine .step_bind (.bind (Kit.Plain.prod fun _ => by simp [succ_nsmul]) (.step_bind ?_))
  exact .bind (Kit.Plain.prod fun _ => O.shape_next ..)
    (.bind (Kit.Plain.prod fun _ => O.shape_piece ..) (.step_bind .pure))

/-- The forms that Construction 17.13 hands to the square-root step. -/
theorem plain_rootIn {S} (C' : R.Tab D) (ν) : (R.prodText (S := S) (R.lam ν) fun a =>
    O.factors (if ν.cols < (R.lam ν a).reduced.cols then C' else C) (R.lam ν a)).Plain (O.rootIn C C' ν).2 :=
  Kit.Plain.prod fun _ => Kit.shape_factors ..

end Products

/-- Saturated submodules of a lattice of rank δ, given by their spans. -/
abbrev Span (k δ : ℕ) : Type := Submodule (EN k) (Fin δ → EN k)

open Classical in
/-- The set of saturated submodules that a list describes. -/
@[expose] noncomputable def chainOf {Sub α : Type} (sat : Sub → α) (W : List Sub) : Finset α := (W.map sat).toFinset

theorem mem_chainOf {Sub α : Type} {sat : Sub → α} {W : List Sub} {a : α} : a ∈ chainOf sat W ↔ ∃ Y ∈ W, sat Y = a := by
  simp [chainOf]

variable {K : Consts} {N δ : ℕ} {η : ℝ} {α : Type} [Lattice α] [BoundedOrder α]

/-- The meaning of the data for a lattice U with rank and degree Dg: (Weak duality), (Product) and the last sentence
of (Improvement) in Proposition 17.9, and the remark after Definition 17.5. -/
structure Model (R : Kit δ) (P : Setting K N δ η) (Dg : Degree α) where
  /-- The form is a majorized form on L_ν. -/
  Maj : ∀ {ν}, R.Form ν → Prop
  /-- The logarithm of the bound. -/
  lb : ∀ {ν}, R.Form ν → ℝ
  /-- The form is (F, s T, s), with the first part of (17.2). -/
  Root : ∀ {ν}, R.Form ν → Prop
  /-- The saturated submodule that is described. -/
  sat : R.Sub → α
  /-- The numbers w_α for g and j. -/
  w : ℕ → ℕ → Shape δ → ℝ
  rk_top : Dg.rk ⊤ = δ
  rank_eq : ∀ Y, R.rank Y = Dg.rk (sat Y)
  lb_unit : lb R.unit = 0
  prod : ∀ {ν l}, Kit.shape l = ν → (∀ x ∈ l, Maj x.2) →
    Maj (R.product ν l) ∧ lb (R.product ν l) = (l.map fun x => lb x.2).sum
  normal : ∀ {ν} {c : R.Form ν}, Maj c → Maj (R.normal c) ∧ lb (R.normal c) ≤ lb c + 3
  weak : ∀ {g m : ℕ} {c : R.Form (m • ω δ g)} {W : α}, 0 < g → g < δ → 0 < m → Maj c → Dg.rk W = g →
    2 * m * Dg.deg W ≤ lb c
  lam_le : ∀ ν a, ν ≠ 0 → R.lam ν a ≤ 2 • ν
  finite_ix : ∀ ν, Finite (R.Ix ν)
  nonempty_ix : ∀ ν, Nonempty (R.Ix ν)
  weights : ∀ g j, 0 < g → g < δ → 2 ^ δ ^ 2 ≤ 2 * j → (∀ a ∈ Pset δ g j, 0 < w g j a) ∧ WeightBound δ g j (w g j)
  near : ∀ W (A : ℚ) g m, ⊥ ∈ chainOf sat W → ⊤ ∈ chainOf sat W → g < δ →
    Near (R.sumBound W A g m) (exp (P.B (Dg.polygonOf (chainOf sat W)) A g m - P.cQ - 2))
  mem_shapes : ∀ D ν, ν.cols ≤ D → ν ∈ R.shapes D

namespace Model

variable {R : Kit δ} {P : Setting K N δ η} {Dg : Degree α} (X : Model R P Dg) {ν ν' : Shape δ}

/-- The factors are majorized forms. -/
abbrev Majs (l : List (Σ μ, R.Form μ)) : Prop := ∀ x ∈ l, X.Maj x.2

/-- The sum of the logarithms of the bounds of the factors. -/
noncomputable abbrev lbs (l : List (Σ μ, R.Form μ)) : ℝ := (l.map fun x => X.lb x.2).sum

/-- The input of a square-root step: majorized forms on the L_λ, for a shape ν ≠ 0 with at most D/2 columns. -/
@[expose] def RootOk (q : R.rootSig.Query) : Prop := q.1 ≠ 0 ∧ 2 * q.1.cols ≤ P.D ∧ ∀ a, X.Maj (q.2 a)

/-- (Square root) in Proposition 17.9. -/
@[expose] def rootAns : AllowedAnswers R.rootSig := fun q c => X.RootOk q → X.Maj c ∧ X.Root c ∧
  ∀ Ω, (∀ a, X.lb (q.2 a) ≤ Ω) → X.lb c ≤ Ω / 2 + theta0 N + P.z q.1.cols

/-- The input of the improvement procedure, as in (Improvement) of Proposition 17.9, with (17.3). -/
structure DescOk (q : R.descSig.Query) : Prop where
  pos : 0 < q.1.1
  lt : q.1.1 < δ
  four_le : 4 ≤ 2 * q.1.2
  le : 2 * q.1.2 ≤ P.D
  maj : X.Maj q.2.1
  pieces : ∀ a, X.Maj (q.2.2.1 a)
  pow : IsPow2 q.2.2.2
  hyp : ∑ a : Pset δ q.1.1 q.1.2, X.w q.1.1 q.1.2 a * exp (X.lb (q.2.2.1 a) / 2) ≤ q.2.2.2

/-- (Improvement) in Proposition 17.9. -/
@[expose] def descAns : AllowedAnswers R.descSig :=
  fun q r => X.DescOk q → r.elim (fun c => X.Maj c ∧ X.lb c ≤ log q.2.2.2 + P.cQ)
  fun Y => Dg.rk (X.sat Y) = q.1.1 ∧ log q.2.2.2 ≤ 2 * (2 * q.1.2 : ℕ) * Dg.deg (X.sat Y)

/-- The table holds the forms of (Rank one) for 1 ≤ k ≤ D. -/
@[expose] def Ones (O : R.Tab P.D) : Prop := ∀ k, 1 ≤ k → k ≤ P.D →
  X.Maj (O.get (k • ω δ δ)) ∧ X.lb (O.get (k • ω δ δ)) ≤ 2 * k * Dg.deg ⊤ + cphi N

/-- Definition 17.11: the table is such a family. -/
@[expose] def Family (C : R.Tab P.D) : Prop := ∀ ν : Shape δ, ν.IsReduced → ν ≠ 0 → ν.cols ≤ P.D → X.Maj (C.get ν)

/-- Definition 17.11: the function of the logarithms of the bounds of the 𝒞(λ); for λ = λ° + k ω_δ with k ≥ 1 the form
𝒞(λ) is a product. -/
@[expose] noncomputable def H (O C : R.Tab P.D) (μ : Shape δ) : ℝ :=
  if μ.IsReduced then X.lb (C.get μ) else X.lb (R.product μ (O.factors C μ))

/-- The polygon p_𝒲. -/
@[expose] noncomputable def p (W : List R.Sub) : ℕ → ℝ := Dg.polygonOf (chainOf X.sat W)

variable {X} {O C : R.Tab P.D}

theorem lb_get_zero {D : ℕ} (C : R.Tab D) : X.lb (C.get 0) = 0 := by simp [Kit.Tab.get, Kit.cast, X.lb_unit]

theorem Majs.append {l l'} (h : X.Majs l) (h' : X.Majs l') : X.Majs (l ++ l') := List.forall_mem_append.2 ⟨h, h'⟩

theorem majs_factor {D : ℕ} {C : R.Tab D} (h : ν ≠ 0 → X.Maj (C.get ν)) : X.Majs (C.factor ν) := by
  unfold Kit.Tab.factor
  split_ifs with zero
  exacts [nofun, List.forall_mem_singleton.2 (h zero)]

theorem lbs_factor {D : ℕ} (C : R.Tab D) : X.lbs (C.factor ν) = X.lb (C.get ν) := by
  unfold Kit.Tab.factor
  split_ifs with zero
  exacts [(zero ▸ lb_get_zero C).symm, add_zero _]

theorem H_of_isReduced (h : ν.IsReduced) : X.H O C ν = X.lb (C.get ν) := ite_eq_left h

/-- By (Product), the logarithms of the bounds of the factors of 𝒞(λ) add up to H(λ). -/
theorem Majs.lbs_factors (h : X.Majs (O.factors C ν)) : X.lbs (O.factors C ν) = X.H O C ν := by
  unfold H
  split_ifs with reduced
  · rw [Kit.Tab.factors, ite_eq_left reduced, lbs_factor]
  · exact (X.prod (Kit.shape_factors ..) h).2.symm

/-- The factors of 𝒞(λ) are majorized forms if 𝒞(λ°) is one, and (16.6) holds at λ, by (Product) and (Rank one). -/
theorem factors_spec (hO : X.Ones O) (hD : ν.cols ≤ P.D) (h : ν.reduced ≠ 0 → X.Maj (C.get ν.reduced)) :
    X.Majs (O.factors C ν) ∧ (1 ≤ ν.mult δ → X.H O C ν ≤ X.H O C ν.reduced + 2 * ν.mult δ * Dg.deg ⊤ + cphi N) := by
  by_cases hr : ν.IsReduced
  · rw [Kit.Tab.factors, ite_eq_left hr]
    exact ⟨majs_factor (hr.reduced_eq ▸ h), fun pos => absurd hr (Nat.one_le_iff_ne_zero.1 pos)⟩
  · obtain ⟨maj_one, lb_one⟩ := hO _ (Nat.one_le_iff_ne_zero.2 hr) ((ν.mult_le_cols δ).trans hD)
    have factors : O.factors C ν = C.factor ν.reduced ++ O.factor (ν.mult δ • ω δ δ) := ite_eq_right hr
    have majs : X.Majs (O.factors C ν) := factors ▸ (majs_factor h).append (majs_factor fun _ => maj_one)
    refine ⟨majs, fun _ => ?_⟩
    calc X.H O C ν = X.lb (C.get ν.reduced) + X.lb (O.get (ν.mult δ • ω δ δ)) := by
          rw [← majs.lbs_factors, factors, lbs, List.map_append, List.sum_append, ← lbs_factor, ← lbs_factor]
      _ ≤ _ := by
          rw [H_of_isReduced ν.isReduced_reduced]
          linarith

theorem Family.majs (hC : X.Family C) (hO : X.Ones O) (hD : ν.cols ≤ P.D) : X.Majs (O.factors C ν) :=
  (factors_spec hO hD fun e => hC _ ν.isReduced_reduced e (ν.cols_reduced_le.trans hD)).1

/-- The product of the factors of 𝒞(λ) is a majorized form whose bound has the logarithm H(λ). -/
theorem Majs.product (h : X.Majs (O.factors C ν)) :
    X.Maj (R.product ν (O.factors C ν)) ∧ X.lb (R.product ν (O.factors C ν)) = X.H O C ν :=
  (X.prod (Kit.shape_factors ..) h).imp_right (·.trans h.lbs_factors)

/-- After Definition 17.11: the function of a family satisfies (16.6). -/
theorem Family.rankOne (hC : X.Family C) (hO : X.Ones O) {p : ℕ → ℝ} (hp : p δ = Dg.deg ⊤) :
    P.RankOne p (X.H O C) :=
  ⟨(H_of_isReduced isReduced_zero).trans (lb_get_zero C), fun μ hD =>
    hp ▸ (factors_spec hO hD fun e => hC _ μ.isReduced_reduced e (μ.cols_reduced_le.trans hD)).2⟩

variable {W : List R.Sub} (h0 : ⊥ ∈ chainOf X.sat W) (h1 : ⊤ ∈ chainOf X.sat W)
include h0 h1

theorem concave_p : ConcaveUpTo δ (X.p W) := (Dg.concave_polygonOf h0 h1).mono X.rk_top.ge

theorem p_zero : X.p W 0 = 0 := Dg.polygonOf_zero h0 h1

theorem p_top : X.p W δ = Dg.deg ⊤ := by have := Dg.polygonOf_top h0 h1; rwa [X.rk_top] at this

end Model

end QL.Approx
