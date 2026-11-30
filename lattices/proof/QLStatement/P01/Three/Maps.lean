/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Rational
public import QLStatement.P01.Three.Apps
public import QLStatement.P01.Three.Forms
public import QLStatement.Base.Data.Members
public import Mathlib.Analysis.InnerProductSpace.SingularValues

/-! TRUSTED. No machine here. The maps `R_α`, the projections `ϖ_α` and the filtered spaces of forms of the improvement
procedure and of the square-root step (paper 1, Section 21, Lemma D.1). -/

public section

namespace QL

/-! ## The index sets -/

namespace Square

open Finset

variable {δ g m : ℕ}

/-- The set `𝒜_m` of Definition 16.3 as a type, for `0 < g < δ`. -/
@[expose] def Alpha (_ : g ∈ Set.Ioo 0 δ) (m : ℕ) : Type := {α : Shape δ // α ∈ Aset δ g m}

namespace Alpha

variable {hg : g ∈ Set.Ioo 0 δ}

/-- The partition. -/
@[expose] def sh (α : Alpha hg m) : Shape δ := α.1

theorem mem (α : Alpha hg m) : α.sh ∈ Aset δ g m := α.2

@[ext] theorem ext {α β : Alpha hg m} (h : α.sh = β.sh) : α = β := Subtype.ext h

/-- The number `|α|` of boxes. -/
@[expose] def size (α : Alpha hg m) : ℕ := α.sh.size

/-- The shape `ν(α)`. -/
@[expose] def nu (α : Alpha hg m) : Shape δ := nuOf g m α.sh

theorem nu_injective : Function.Injective (nu : Alpha hg m → Shape δ) :=
  fun α β h => ext (nuOf_injOn hg.2 α.mem β.mem h)

theorem cols_le (α : Alpha hg m) : α.sh.cols ≤ m := (mem_Aset.1 α.mem).1

theorem colLen_le (α : Alpha hg m) (k : ℕ) : α.sh.colLen k ≤ min g (δ - g) := colLen_le_of_mem α.mem k

noncomputable instance : Fintype (Alpha hg m) := inferInstanceAs (Fintype {α // α ∈ Aset δ g m})

/-- The sort key: first `|α|`, then `ν(α)` in the decreasing lexicographic order. -/
@[expose] def key (α : Alpha hg m) : ℕ ×ₗ (Lex (Fin δ → ℕ))ᵒᵈ := toLex (α.size, OrderDual.toDual (toLex α.nu))

theorem key_injective : Function.Injective (key : Alpha hg m → _) := fun _ _ h =>
  nu_injective (DFunLike.coe_injective (congrArg (fun x => ofLex (OrderDual.ofDual (ofLex x).2)) h))

/-- Section 21.1: `𝒜_m` is ordered by increasing `|α|` and, for equal `|α|`, by the decreasing lexicographic order of
the `ν(α)`. -/
noncomputable instance : LinearOrder (Alpha hg m) := LinearOrder.lift' key key_injective

theorem lt_iff {α β : Alpha hg m} :
    α < β ↔ α.size < β.size ∨ α.size = β.size ∧ toLex ⇑β.nu < toLex ⇑α.nu := Prod.Lex.toLex_lt_toLex

theorem lt_of_size_lt {α β : Alpha hg m} (h : α.size < β.size) : α < β := lt_iff.2 (.inl h)

/-- The empty partition is the first element. -/
noncomputable instance : OrderBot (Alpha hg m) where
  bot := ⟨0, zero_mem_Aset⟩
  bot_le α := by
    rcases α.size.eq_zero_or_pos with h | h
    · exact (ext (Shape.size_eq_zero.1 h).symm).le
    · exact (lt_of_size_lt (α := ⟨0, zero_mem_Aset⟩) (Shape.size_zero.trans_lt h)).le

@[simp] theorem size_eq_zero {α : Alpha hg m} : α.size = 0 ↔ α = ⊥ :=
  Shape.size_eq_zero.trans ⟨fun h => ext h, fun h => h ▸ rfl⟩

@[simp] theorem size_bot : (⊥ : Alpha hg m).size = 0 := size_eq_zero.2 rfl

end Alpha

/-- Convention 21.12: `𝒜_m⁺`, the `α` in `𝒜_m` with `|α|` even. -/
abbrev AlphaEven (hg : g ∈ Set.Ioo 0 δ) (m : ℕ) : Type := {α : Alpha hg m // Even α.size}

noncomputable instance {hg : g ∈ Set.Ioo 0 δ} : OrderBot (AlphaEven hg m) where
  bot := ⟨⊥, by simp⟩
  bot_le _ := bot_le (α := Alpha hg m)

end Square

namespace Square.Alpha

variable {δ g m : ℕ} {hg : g ∈ Set.Ioo 0 δ}

instance : Enc (Alpha hg m) := ⟨fun α => enc α.sh⟩

noncomputable instance : Enumeration (Alpha hg m) := inferInstanceAs (Enumeration (Aset δ g m))

end Square.Alpha

/-! ## The maps R_α (Definition 21.1) -/

namespace Square

open Matrix Set.powersetCard
open scoped Kronecker

/-- Definition 21.1: `π_c (ξ ⊗ ξ') = (-1)^(c (g - c)) ∑ ξ₁ ⊗ (ξ₂ ∧ ξ')`, where `∑ ξ₁ ⊗ ξ₂` is the comultiplication
`∧^g → ∧^(g-c) ⊗ ∧^c`, whose matrix is the transpose of that of the exterior product. -/
@[expose] def piC (δ g c : ℕ) :
    Matrix (IndexSubset δ (g - c) × IndexSubset δ (g + c)) (IndexSubset δ g × IndexSubset δ g) ℤ :=
  of fun q p => (-1) ^ (c * (g - c)) * ∑ C : IndexSubset δ c, shuffle q.1.1 C.1 p.1.1 * shuffle C.1 p.2.1 q.2.1

end Square

namespace Square

open Matrix
open scoped Kronecker

variable {δ : ℕ} {ν ν' μ : Shape δ} {ι κ : Type} {E F : Type} [Field E] [Field F]

variable (F) in
/-- Lemma 21.9: `σ = R* 𝗉`, with coordinates in `F`. -/
@[expose] noncomputable def sigmaOf [Fintype ι] (R : Matrix (Tab μ) ι ℚ) : ι → F := fun p => ((Rᵀ *ᵥ hw μ ℚ) p : F)

variable (ν F) in
/-- `V_(2ν)` as a subspace of `𝒯_ν ⊗ 𝒯_ν`. -/
@[expose] noncomputable def Vsq : Submodule F (Tab ν × Tab ν → F) :=
  (V (ν + ν) F).comap (LinearMap.funLeft F F (Tab.addEquiv ν ν))

/-- The inclusion `V_μ ⊆ V_ν ⊗ V_ν` for `μ = 2ν`. -/
@[expose]
noncomputable def sqIncl (h : μ = ν + ν) : Matrix (SST ν × SST ν) (SST μ) ℤ := (ssAdd ν ν).submatrix id (SST.cast h)

/-- The orthogonal projection of `V_ν ⊗ V_ν` onto `V_μ` for `μ = 2ν`. -/
@[expose] noncomputable def sqProj (h : μ = ν + ν) : Matrix (Tab μ) (Tab ν × Tab ν) ℚ :=
  (projOf (Vsq ν ℚ)).submatrix ((Tab.cast h).trans (Tab.addEquiv ν ν)) id

/-- The bilinear form `u ∘ A`, for a functional `u`. -/
@[expose] def formOf [Fintype κ] (A : Matrix κ (ι × ι) F) : (κ → F) →ₗ[F] Matrix ι ι F where
  toFun u := Matrix.ofPairs (u ᵥ* A)
  map_add' u w := by rw [add_vecMul]; rfl
  map_smul' c u := by rw [smul_vecMul]; rfl

variable (F) in
/-- A map `V_ν ⊗ V_ν' → V_μ` that is defined over `ℚ`, in the coordinates `x_Q` over `F`. -/
noncomputable abbrev ssR (R : Matrix (Tab μ) (Tab ν × Tab ν') ℚ) : Matrix (SST μ) (SST ν × SST ν') F :=
  (ssMap R).map Rat.cast

/-- The adjoint `R*` for the standard inner products, in the coordinates `x_Q`. -/
@[expose] noncomputable def ssAdj (R : Matrix (Tab μ) (Tab ν × Tab ν') ℚ) : Matrix (SST ν × SST ν') (SST μ) ℚ :=
  (Rᵀ * yM μ ℚ).submatrix (fun p => (p.1.1, p.2.1)) id

/-- Theorem 21.2 (a): the matrix of `F ↦ [F]_α = F ∘ R* / Π`, for `R = R_α`. -/
@[expose] noncomputable def compMat (R : Matrix (Tab μ) (Tab ν × Tab ν) ℚ) : Matrix (SST ν × SST ν) (SST μ) ℚ :=
  (homInner R R)⁻¹ • ssAdj R

variable {𝒜 : Type} [LinearOrder 𝒜] {lam : 𝒜 → Shape δ}

variable (E) in
/-- `X_(≤ α)` in the coordinates `x_Q`. -/
@[expose] noncomputable def ssFil (R : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν) ℚ) (α : 𝒜) :
    Submodule E (SST ν × SST ν → E) := ⨅ β > α, LinearMap.ker (ssR E (R β)).mulVecLin

end Square

namespace Square

open Matrix Shape
open scoped Kronecker

variable {δ g m : ℕ}

theorem card_const_eq (hg : g ∈ Set.Ioo 0 δ) (m : ℕ) (k : ℕ) (_ : k ≠ 0) :
    Finset.card {_i : Fin m | g = k} = (m • ω δ g).mult k := by
  rw [mult_smul, mult_ω hg.1 hg.2.le]
  by_cases h : g = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- `𝒯_(m ω_g) = (∧^g)^(⊗ m)`. -/
@[expose] noncomputable def powEquiv (hg : g ∈ Set.Ioo 0 δ) (m : ℕ) : Word δ (fun _ : Fin m => g) ≃ Tab (m • ω δ g) :=
  ((m • ω δ g).matching _ (card_const_eq hg m)).word δ

namespace Alpha

variable {hg : g ∈ Set.Ioo 0 δ} (α : Alpha hg m)

/-- The degrees `g - c_i` and `g + c_i`, `i ≤ m`, of the factors of the target of `π_α`. -/
@[expose] def lens : Fin m ⊕ Fin m → ℕ := Sum.elim (fun i => g - α.sh.colLen i) fun i => g + α.sh.colLen i

theorem card_lens_eq (k : ℕ) (hk : k ≠ 0) : Finset.card {i | α.lens i = k} = α.nu.mult k := by
  have e (c : ℕ) (hc : c ≤ δ) : (ω δ c).mult k = if c = k then 1 else 0 := by
    rcases c.eq_zero_or_pos with rfl | h
    · simp [hk.symm]
    · simp only [mult_ω h hc, eq_comm]
  have hc := α.colLen_le
  have : g < δ := hg.2
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le α.cols_le
  have s (f : ℕ → ℕ) : ∑ i : Fin m, f (α.sh.colLen i) =
      ∑ i ∈ Finset.range α.sh.cols, f (α.sh.colLen i) + n * f 0 := by
    rw [Fin.sum_univ_eq_sum_range fun i => f (α.sh.colLen i), congrArg Finset.range hn, Finset.sum_range_add]
    simp [colLen_eq_zero.2 (Nat.le_add_right ..)]
  rw [nu, nuOf, mult_add, mult_add, lamMinus, lamPlus, mult_smul, mult_sum, mult_sum, Finset.card_filter,
    Fintype.sum_sum_type, e g hg.2.le, Finset.sum_congr rfl fun i _ => e _ (by omega),
    Finset.sum_congr rfl fun i _ => e (g + α.sh.colLen i) (by have := hc i; omega)]
  refine (congrArg₂ (· + ·) (s fun c => if g - c = k then 1 else 0) (s fun c => if g + c = k then 1 else 0)).trans ?_
  rw [show m - α.sh.cols = n by omega, Nat.sub_zero, add_zero]
  ring

/-- The target of `⨂_i π_(c_i)` is `𝒯_ν(α)`, by a permutation of the factors. -/
@[expose] noncomputable def tabEquiv : Word δ α.lens ≃ Tab α.nu := (α.nu.matching _ α.card_lens_eq).word δ

/-- Definition 21.1: `π_α = ⨂_i π_(c_i)`, where `π_(c_i)` acts on the `i`-th factors of the two copies. -/
@[expose] noncomputable def pi : Matrix (Tab α.nu) (Tab (m • ω δ g) × Tab (m • ω δ g)) ℤ :=
  of fun B p => ∏ i : Fin m, piC δ g (α.sh.colLen i) (α.tabEquiv.symm B (.inl i), α.tabEquiv.symm B (.inr i))
    ((powEquiv hg m).symm p.1 i, (powEquiv hg m).symm p.2 i)

/-- Definition 21.1: `R_α`, the restriction of `pr ∘ π_α` to `V_m ⊗ V_m` (extended by zero). -/
@[expose] noncomputable def R : Matrix (Tab α.nu) (Tab (m • ω δ g) × Tab (m • ω δ g)) ℚ :=
  pr α.nu * α.pi.map Int.cast * (pr (m • ω δ g) ⊗ₖ pr (m • ω δ g))

end Alpha

end Square

/-! ## Singular values (Section 21.2) -/

namespace Square

open Matrix
open scoped Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The singular values of a tensor, in decreasing order, continued by zeros. -/
@[expose] noncomputable def sing (σ : ι × κ → ℂ) : ℕ →₀ ℝ := (toEuclideanLin (Matrix.ofPairs σ)).singularValues

/-- The trace norm `‖σ‖₁`, the sum of the singular values. -/
@[expose] noncomputable def nucNorm (σ : ι × κ → ℂ) : ℝ := (sing σ).sum fun _ s => s

end Square

/-! ## The filtered spaces of Lemma 21.9 -/

namespace Square

open Matrix NumberField
open scoped Kronecker

variable {δ : ℕ} {ν μ : Shape δ} {𝒜 : Type} [LinearOrder 𝒜] {lam : 𝒜 → Shape δ} {E : Type} [Field E]

/-- Condition (iii) of Definition 19.4 in Lemma 21.9, at a place with the metric `H`. -/
@[expose]
def IsNet (R : Matrix (Tab μ) (Tab ν × Tab ν) ℚ) (H : Matrix (Fin δ) (Fin δ) ℝ) (Z : Finset (SST μ → ℂ)) : Prop :=
  ↑Z ⊆ unitFlags μ H ∧ Z.card ≤ 4 * max (dimV ν) (dimV μ) ^ 2 ∧ ∀ u : SST μ → ℝ,
    NormLe (ssForm ν H) (formOf (ssR ℝ R) u) (nucNorm (sigmaOf ℂ R) * dimV μ / dimV ν * supFun Z u)

open Classical in
/-- Such a set. No algorithm reads it. -/
@[expose]
noncomputable def net (R : Matrix (Tab μ) (Tab ν × Tab ν) ℚ) (H : Matrix (Fin δ) (Fin δ) ℝ) : Finset (SST μ → ℂ) :=
  if h : ∃ Z, IsNet R H Z then h.choose else ∅

variable [WeylFacts] [FlagFacts] [NumberField E] (U : LatData E (Fin δ))
  (R : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν) ℚ)
  (ϖ : 𝒜 → Matrix (SST ν × SST ν) (SST ν × SST ν) E) (ε : 𝒜 → ℝ)

/-- Lemma 21.9 (a), the data: all forms, `ι_α(u) = u ∘ R_α`, `ϑ_α(u) = 2 u ∘ R_α ∘ ϖ_α`. -/
@[expose] noncomputable def filteredAll : Filtered E (SST ν) 𝒜 fun α => SST (lam α) where
  symm := false
  L α := U.weylN (lam α)
  lift α := formOf (ssR E (R α))
  theta α := (2 : E) • formOf (ssR E (R α) * ϖ α)
  compMat α := (compMat (R α)).map Rat.cast
  ε := ε
  Z α v := net (R α) (U.T.map v)

/-- Lemma 21.9 (b), the data: symmetric forms, the `α` with the property `p` (the sign `+`), and
`ϑ_α(u)(x, y) = (u ∘ R_α ∘ ϖ_α)(x ⊗ y + y ⊗ x)`. -/
@[expose] noncomputable def filteredSym (p : 𝒜 → Prop) : Filtered E (SST ν) {α // p α} fun α => SST (lam α) where
  symm := true
  L α := U.weylN (lam α)
  lift α := formOf (ssR E (R α))
  theta α := formOf (ssR E (R α) * ϖ α) + formOf ((ssR E (R α) * ϖ α).submatrix id Prod.swap)
  compMat α := (compMat (R α)).map Rat.cast
  ε α := ε α
  Z α v := net (R α) (U.T.map v)

end Square

/-! ## Numbers and objects of Propositions 21.13 and 21.14 -/

/-- The factor `2^O(δ²)` in (Projection) of 21.13. -/
@[expose] def Square.cLow (δ : ℕ) : ℕ := 2 ^ (10 * δ ^ 2)

namespace Square

open Matrix NumberField Shape
open scoped Kronecker

variable {δ g : ℕ} {F : Type} [Field F] {E : Type} [Field E] [NumberField E]

/-- The number `n_Z` of Proposition 21.13; `log n_Z = 8 δ² log (δ m)`. -/
@[expose] def nZ (δ m : ℕ) : ℕ := (δ * m) ^ (8 * δ ^ 2)

variable [WeylFacts] [FlagFacts] (U : LatData E (Fin δ)) (hg : g ∈ Set.Ioo 0 δ)

/-- Convention 21.12: the space `𝒮`, the set `𝒜_m⁺`, the lattices `Σ_α`, the maps `ι_α`, `ϑ_α` and the numbers `ε_α`. -/
@[expose] noncomputable def pieces (m : ℕ)
    (ϖ : Alpha hg m → Matrix (SST (m • ω δ g) × SST (m • ω δ g)) (SST (m • ω δ g) × SST (m • ω δ g)) E)
    (ε : Shape δ → ℝ) : Filtered E (SST (m • ω δ g)) (AlphaEven hg m) fun α => SST α.1.nu :=
  filteredSym U Alpha.R ϖ (fun α => ε α.sh) fun α => Even α.size

omit [WeylFacts] [FlagFacts] in
theorem two_mul_smul (j : ℕ) (ν : Shape δ) : (2 * j) • ν = j • ν + j • ν := by rw [two_mul, add_smul]

/-- Convention 21.12: the inclusion `Σ ⊆ Σ' ⊗ Σ'` for `m = 2 j`. -/
noncomputable abbrev incl (δ g j : ℕ) : Matrix (SST (j • ω δ g) × SST (j • ω δ g)) (SST ((2 * j) • ω δ g)) ℤ :=
  sqIncl (two_mul_smul j _)

/-- Convention 21.12: `R'_∅`, the orthogonal projection of `V_j ⊗ V_j` onto `V_(2j)`. -/
noncomputable abbrev projSq (δ g j : ℕ) : Matrix (Tab ((2 * j) • ω δ g)) (Tab (j • ω δ g) × Tab (j • ω δ g)) ℚ :=
  sqProj (two_mul_smul j _)

variable (F) in
/-- Convention 21.12: `ι_0(u) = u ∘ R'_∅`. -/
@[expose] noncomputable def iota0 (δ g j : ℕ) :
    (SST ((2 * j) • ω δ g) → F) →ₗ[F] Matrix (SST (j • ω δ g)) (SST (j • ω δ g)) F := formOf (ssR F (projSq δ g j))

end Square

namespace Square

open Matrix NumberField Real
open scoped MatrixOrder

variable {δ : ℕ} {ν : Shape δ} {E : Type} [Field E] [NumberField E]

/-- The number `m_Z = 4 (1 + 2 l)^(δ²)` of the proof of Proposition 21.14. -/
@[expose] def mRoot (δ l : ℕ) : ℕ := 4 * (1 + 2 * l) ^ δ ^ 2

/-- The numbers `ε_α = dim V_λ(α) (dim V_ν)^(-1/2) Π(α)^(1/2)` of the proof of Proposition 21.14. -/
@[expose] noncomputable def epsRoot (α : Path ν ν) : ℝ := dimV α.shape * (√(dimV ν))⁻¹ * √(ν.pathNorm α.tab)

variable [WeylFacts] [FlagFacts] (U : LatData E (Fin δ))
  (ϖ : Path ν ν → Matrix (SST ν × SST ν) (SST ν × SST ν) E)

/-- The filtered space of forms of the square-root step on `L_ν`. -/
@[expose] noncomputable def rootFiltered : Filtered E (SST ν) (Path ν ν) fun α => SST α.shape :=
  filteredAll U Path.R ϖ epsRoot

end Square

/-! ## The projections ϖ_α (Lemma D.1, Step 2) -/

namespace Maps

open Matrix NumberField Submodule Module Square
open scoped Kronecker

section General

variable {J σ 𝒜 : Type}

/-- The vectors of weight `s`. -/
@[expose] def wtSpace (A : Type) [Ring A] (F : Type) [AddCommGroup F] [Module A F] (wt : J → σ) (s : σ) :
    Submodule A (J → F) := Submodule.pi {j | wt j ≠ s} fun _ => ⊥

/-- Proof of D.1, Step 2: the weight space `B^ℤ_σ`. -/
@[expose] def wtLat (wt : J → σ) (s : σ) : Submodule ℤ (J → ℚ) := integerVectors J ⊓ wtSpace ℤ ℚ wt s

variable [Fintype J] [DecidableEq J]

/-- The vector `x = ∑ z_i b_i` cut after the first `k` terms. -/
@[expose] noncomputable def cutAfter (b : List (J → ℚ)) (k : ℕ) (x : J → ℚ) : J → ℚ :=
  latticePoint b.get fun i => if i.1 < k then intSolve b.get x i else 0

variable [Enumeration J]

/-- Proof of D.1, Step 2: the elements that extend a basis of `Λ ∩ Y` to one of `Λ ∩ Y'`, the preimages of the HNF basis
of the image of `Λ ∩ Y'` in the orthogonal complement of `Y`. -/
@[expose] noncomputable def piece (Λ : Submodule ℤ (J → ℚ)) (Y Y' : Submodule ℚ (J → ℚ)) : List (J → ℚ) :=
  List.ofFn (zLift (Λ ⊓ Y'.restrictScalars ℤ) ((1 - projOf Y).mulVecLin.restrictScalars ℤ))

/-- The pieces for the consecutive members of a chain `Y ≤ L_1 ≤ L_2 ≤ …`. -/
@[expose] noncomputable def glue (Λ : Submodule ℤ (J → ℚ)) (Y : Submodule ℚ (J → ℚ)) (L : List (Submodule ℚ (J → ℚ))) :
    List (J → ℚ) := (List.zipWith (piece Λ) (Y :: L) L).flatten

variable [LinearOrder 𝒜] [Enumeration 𝒜]

/-- Proof of D.1, Step 2, the procedure: the basis of `Λ` for the chain `0 ≤ X_(α_1) ≤ … ≤ X_(α_n) ≤ ℚ^J`. -/
@[expose] noncomputable def flagList (Λ : Submodule ℤ (J → ℚ)) (X : 𝒜 → Submodule ℚ (J → ℚ)) : List (J → ℚ) :=
  glue Λ ⊥ (((Enumeration.list : List 𝒜).insertionSort (· ≤ ·)).map X ++ [⊤])

/-- Proof of D.1, Step 2: the matrix of `ϖ_α`. The column `j` is the projection of the `j`-th unit vector onto the span
of the segment, along the span of the other elements of the basis of its weight space. -/
@[expose] noncomputable def projZ (wt : J → σ) (X : 𝒜 → Submodule ℚ (J → ℚ)) (α : 𝒜) : Matrix J J ℤ := of fun i j =>
  (cutAfter (flagList (wtLat wt (wt j)) X) (finrank ℤ ↥(wtLat wt (wt j) ⊓ (X α).restrictScalars ℤ))
    (Pi.single j 1) i).num

end General

variable {δ : ℕ} {ν : Shape δ} {𝒜 : Type} [LinearOrder 𝒜] {lam : 𝒜 → Shape δ}
  {R : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν) ℚ} {E : Type} [Field E]

/-- The weight of `y_Q ⊗ y_Q'`. -/
@[expose] def pairWt (p : SST ν × SST ν) : Fin δ → ℕ := p.1.1.wt + p.2.1.wt

variable (R) in
/-- The projection `ϖ_α` of `L_ν(ℤ^δ) ⊗ L_ν(ℤ^δ)` onto its intersection with `X_(≤ α)`. -/
@[expose]
noncomputable def varpiZ [Enumeration 𝒜] (α : 𝒜) : Matrix (SST ν × SST ν) (SST ν × SST ν) ℤ :=
  projZ pairWt (ssFil ℚ R) α

variable (R E) in
/-- `ϖ_α` over `E`. -/
@[expose]
noncomputable def varpi [Enumeration 𝒜] (α : 𝒜) : Matrix (SST ν × SST ν) (SST ν × SST ν) E := (varpiZ R α).map Int.cast

end Maps

/-! ## The submodule under a line (Lemma D.1 (d)) -/

section

open Matrix Shape
open scoped Kronecker

variable {δ g m : ℕ}

namespace Maps

variable {E : Type} [Field E]

/-- The tableau `(S₀, …, S₀, S)` of shape `m ω_g`. -/
@[expose] def lastTab (m : ℕ) (S₀ S : IndexSubset δ g) : Tab (m • ω δ g) := fun i =>
  (if i.1 + 1 = m then S else S₀).cast (len_smul_ω S.le i).symm

/-- The space `{x | x ∧ ξ = 0}`. -/
@[expose] def wedgeKer (ξ : IndexSubset δ g → E) : Submodule E (Fin δ → E) := LinearMap.ker
  (of fun (T : IndexSubset δ (g + 1)) a => ∑ S : IndexSubset δ g, (shuffle {a} S.1 T.1 : E) * ξ S).mulVecLin

/-- The ratios of the coordinates of `y` at `(S₀, …, S₀, S)` and `(S₀, …, S₀)`. -/
@[expose] def ratios (m : ℕ) (S₀ : IndexSubset δ g) (y : Tab (m • ω δ g) → E) : IndexSubset δ g → E :=
  fun S => y (lastTab m S₀ S) / y (lastTab m S₀ S₀)

open Classical in
/-- Proof of D.1, Step 4: the first set `S₀` at which the coordinate of `y` at `(S₀, …, S₀)` does not vanish. -/
@[expose] noncomputable def firstCol (hg : g ≤ δ) (y : Tab (m • ω δ g) → E) : IndexSubset δ g :=
  ((Enumeration.list : List (IndexSubset δ g)).find? fun S => y (lastTab m S S) ≠ 0).getD (head hg)

/-- Proof of D.1, Step 4, the procedure: `{x | x ∧ ξ' = 0}` for the vector `ξ'` of the ratios of the coordinates of
`y`. -/
@[expose] noncomputable def under (hg : g ≤ δ) (y : SST (m • ω δ g) → E) : Submodule E (Fin δ → E) :=
  wedgeKer (ratios m (firstCol hg (yM _ E *ᵥ y)) (yM _ E *ᵥ y))

section Line

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι]

open Classical in
/-- The first nonzero row of the projector by which the subspace `J` is given. -/
@[expose] noncomputable def firstRow (J : Submodule E (ι → E)) : ι → E :=
  (((Enumeration.list : List ι).map (projOf J).row).find? (· ≠ 0)).getD 0

end Line

/-- The same procedure for a line `J`, on a nonzero vector of `J`. The choice of the vector does not matter
(`underLine_span`); the text of 22.10, 2 (e) takes the first row of the HNF basis. -/
@[expose] noncomputable def underLine (hg : g ≤ δ) (J : Submodule E (SST (m • ω δ g) → E)) : Submodule E (Fin δ → E) :=
  under hg (firstRow J)

end Maps

end

/-! ## The matrices `γ_k` of the basis of flag vectors (Lemma C.8) -/

namespace Weyl

open Matrix Shape

variable {δ l : ℕ} {R : Type*} [CommRing R]

/-- The positions `(b, a)` below the diagonal. -/
abbrev below (δ : ℕ) : Finset (Fin δ × Fin δ) := {p | p.2 < p.1}

/-- The positions `(b, a)` with `a ≤ g < b`, in the numbering from 1. -/
abbrev block (δ g : ℕ) : Finset (Fin δ × Fin δ) := {p | p.2.1 < g ∧ g ≤ p.1.1}

/-- The matrix `1 + ∑ u_ba ε_ba`, with the sum over the positions `(b, a) ∈ P`. -/
@[expose]
def units (P : Finset (Fin δ × Fin δ)) (u : P → R) : Matrix (Fin δ) (Fin δ) R := 1 + ∑ p, single p.1.1 p.1.2 (u p)

/-- The points of `{0, …, l}^P`, listed in the lexicographic order. -/
abbrev Pts (P : Finset (Fin δ × Fin δ)) (l : ℕ) : Type := P → Fin (l + 1)

/-- The matrix of a point. -/
@[expose] def ptMat {P : Finset (Fin δ × Fin δ)} (R : Type*) [CommRing R] (u : Pts P l) : Matrix (Fin δ) (Fin δ) R :=
  units P fun p => ((u p : ℕ) : R)

variable (ν : Shape δ)

/-- The shapes of C.8 (b): `ν = m ω_g` with `0 < g < δ` and `m ≥ δ²`; `g` is the length of the first column. -/
@[expose] def IsPower : Prop := (0 < ν.colLen 0 ∧ ν.colLen 0 < δ) ∧ δ ^ 2 ≤ ν.cols ∧ ν = ν.cols • ω δ (ν.colLen 0)

open Classical in
/-- The positions of the free entries of the matrices `γ`: those below the diagonal in the proof of C.8 (a); in the
proof of C.8 (b) the positions `(b, a)`, `a ≤ g < b`, replace them. -/
@[expose] noncomputable def pos : Finset (Fin δ × Fin δ) := if IsPower ν then block δ (ν.colLen 0) else below δ

/-- Proof of C.8 (a), end of the third paragraph: the points of the lexicographically first basis, determined by linear
algebra from the coordinates `x_Q`. -/
@[expose] noncomputable def first : Finset (Pts (pos ν) ν.cols) := indepRows ℚ fun u => ssVal ν (ptMat ℚ u)

/-- The matrix `γ_k`: the points are numbered by the semistandard tableaux. -/
@[expose] noncomputable def point (k : SST ν) : Matrix (Fin δ) (Fin δ) ℚ :=
  ptMat ℚ ((Enumeration.list.filter (· ∈ first ν)).getD ((Enumeration.equiv _).symm k) 0)

end Weyl

/-! ## The objects of Convention 21.12 for `L_(2j,g)`; the facts that Part 3 needs -/

namespace Square

open Matrix NumberField Shape Maps
open scoped Kronecker

variable {δ g : ℕ} {E : Type} [Field E] [NumberField E]

/-- The square of the right-hand side of (21.2), a rational number. -/
@[expose] def epsSq (δ g m : ℕ) (α : Shape δ) : ℚ :=
  (2 ^ tg δ g * bE (tg δ g) α.size ^ 2) ^ 2 * min 1 (((delta0 δ : ℚ) * α.size / m) ^ α.size)

/-- (21.2): the numbers `ε_α`, computed as in Convention 17.6. -/
@[expose] noncomputable def epsNear [DegreeFacts] [Part3.Apps] [Pow2Rule] (δ g m : ℕ) (α : Shape δ) : ℚ :=
  nearSqrt (epsSq δ g m α)

variable (U : LatData E (Fin δ)) (hg : g ∈ Set.Ioo 0 δ) (j : ℕ)

/-- The rational matrix of `pr_* = ∑_(|α| < e_*) ι_α ∘ [·]_α` (Convention 21.12). -/
@[expose] noncomputable def projLowMat (m : ℕ) :
    Matrix (SST (m • ω δ g) × SST (m • ω δ g)) (SST (m • ω δ g) × SST (m • ω δ g)) ℚ :=
  ∑ α : AlphaEven hg m with α.1.size < eStar (tg δ g), compMat α.1.R * ssMap α.1.R

/-- Convention 21.12 for `Σ = L_(2j,g)`. -/
@[expose] noncomputable def calculus [WeylFacts] [FlagFacts] [DegreeFacts] [Part3.Apps] [Pow2Rule] :
    Descent.Calculus E (SST ((2 * j) • ω δ g)) (SST (j • ω δ g)) (Fin δ)
    (AlphaEven hg (2 * j)) fun α => SST α.1.nu where
  U := U.lat
  L := U.weylN _
  L' := U.weylN _
  fil := pieces U hg (2 * j) (varpi Alpha.R E) fun α => epsNear δ g (2 * j) α
  size α := α.1.size
  eps α := epsNear δ g (2 * j) α.1.sh
  R α := ssR E α.1.R
  incl := (incl δ g j).map Int.cast
  half := (of fun p k => ssVal _ (Weyl.point _ k) p).map Rat.cast
  inv := (of fun Q k => ssVal _ (Weyl.point _ k) Q)⁻¹.map Rat.cast
  lift₀ := iota0 E δ g j
  psi₀ := ((incl δ g j).map Int.cast)ᵀ *ᵥ Function.uncurry (ssForm (j • ω δ g) U.T)
  projMat := (projLowMat hg (2 * j)).map Rat.cast
  IsFlag := IsFlagSS _
  under := underLine hg.2.le
  g := g
  j := j
  t := tg δ g
  nZ := nZ δ (2 * j)
  cStar := cLow δ

/-- The `α ≠ ∅` in `𝒜_(2j)⁺` are the elements of `𝒫_j`. -/
@[expose] def psetEquiv : {α : AlphaEven hg (2 * j) // α ≠ ⊥} ≃ Pset δ g j where
  toFun α := ⟨α.1.1.sh, mem_Pset.2 ⟨α.1.1.mem, fun h => α.2 (Subtype.ext (Alpha.ext h)), α.1.2⟩⟩
  invFun α := ⟨⟨⟨α.1, (mem_Pset.1 α.2).1⟩, (mem_Pset.1 α.2).2.2⟩,
    fun h => (mem_Pset.1 α.2).2.1 (congrArg (fun β : AlphaEven hg (2 * j) => β.1.sh) h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Square

/-- The theorems that the objects of Part 3 need; the library proves them. -/
class Part3.Facts : Prop where
  degree : DegreeFacts
  weyl : WeylFacts
  sphere : SphereFacts
  flag : FlagFacts

attribute [instance low] Part3.Facts.degree Part3.Facts.weyl Part3.Facts.sphere Part3.Facts.flag

end QL
