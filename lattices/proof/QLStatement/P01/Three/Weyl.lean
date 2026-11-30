/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Word

/-! TRUSTED. The coordinates `x_Q` and the maps `R_α` of paths (Definitions 20.9, 20.11, 20.14, C.7 of paper 1). -/

public section

namespace QL

/-! ## The coordinates `x_Q` (Definition 20.9, Lemma 20.10) -/

section Standard

open Matrix Finset

variable {δ l : ℕ} {c : Fin l → ℕ} {ν : Shape δ}

/-- The boxes of the diagram: the column, from the right, and the row, from the top. -/
abbrev Box (c : Fin l → ℕ) : Type := Σ i, Fin (c i)

/-- Definition 20.1: a tableau assigns an entry to every box. -/
abbrev Filling (δ : ℕ) (c : Fin l → ℕ) : Type := Box c → Fin δ

/-- Definition 20.9: `e_T`, the tensor product over the columns of the exterior products of the `e_a` for the entries
`a` of the column, from top to bottom. -/
@[expose]
def Filling.vec (T : Filling δ c) : Word δ c → ℤ := fun A => ∏ i, wedge (fun r => Pi.single (T ⟨i, r⟩) 1) (A i)

/-- The column-increasing tableau with the given sets of entries. -/
@[expose] def Word.filling (A : Word δ c) : Filling δ c := fun b => (A b.1).increasingList b.2

/-- `T` arises from `T'` by permutations of the entries within the rows. -/
@[expose] def Filling.RowEquiv (T T' : Filling δ c) : Prop :=
  ∃ σ : Equiv.Perm (Box c), (∀ b, (σ b).2.1 = b.2.1) ∧ T = T' ∘ σ

open Classical in
/-- Definition 20.9: `b_Q = ∑_T e_T`, over the distinct tableaux `T` that arise from `Q` by permutations of the entries
within the rows. -/
@[expose] noncomputable def bVec (Q : Word δ c) : Word δ c → ℤ := ∑ T : Filling δ c with T.RowEquiv Q.filling, T.vec

variable (ν) in
/-- The matrix whose columns are the `b_Q`. -/
@[expose] noncomputable def bMat : Matrix (Tab ν) (SST ν) ℤ := of fun A Q => bVec Q.1 A

variable (ν) in
/-- Definition 20.9: the map to the coordinates `x_Q`. -/
@[expose] def ssCoord : Matrix (SST ν) (Tab ν) ℤ := of fun Q A => if Q.1 = A then 1 else 0

variable (ν) in
/-- Definition C.7: the matrix whose columns are the vectors `y_Q` of the basis of `V_ν` that is dual to the coordinates
`x_Q` (`yMat_spec`). It has integer entries. -/
@[expose] noncomputable def yMat : Matrix (Tab ν) (SST ν) ℤ := bMat ν * (ssCoord ν * bMat ν)⁻¹

end Standard

/-! ## Equivariant maps -/

section Irreducible

open Matrix
open scoped Kronecker

variable {δ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {lam : Shape δ}

/-- Definition 20.14: the inner product of equivariant maps to `V_λ`, defined by `A A'* = ⟨A, A'⟩ 1`. -/
@[expose] def homInner (A A' : Matrix (Tab lam) ι ℚ) : ℚ := (A * A'ᵀ) (top lam) (top lam)

end Irreducible

/-! ## Exterior products, projections -/

section Elementary

open Matrix
open scoped Kronecker

/-- The exterior product `⨂_k ∧^(s k) → ∧^c` of all factors, in their order; its transpose is the comultiplication. -/
@[expose] def wedgeAll (δ : ℕ) {n : ℕ} (s : Fin n → ℕ) (c : ℕ) : Matrix (IndexSubset δ c) (Word δ s) ℤ :=
  of fun W D => shuffleList (List.ofFn fun k => (D k).1) W.1

end Elementary

section Decomp

open Matrix
open scoped Kronecker

variable {δ : ℕ}

/-- The map `pr_μ ∘ π` on `V_ν ⊗ V_ν'`. -/
@[expose] noncomputable def restrictProj (ν ν' : Shape δ) {μ : Shape δ} (π : Matrix (Tab μ) (Tab ν × Tab ν') ℤ) :
    Matrix (Tab μ) (Tab ν × Tab ν') ℚ := pr μ * π.map Int.cast * (pr ν ⊗ₖ pr ν')

end Decomp

/-! ## One column -/

section

open Matrix
open scoped Kronecker

variable {δ : ℕ}

theorem Shape.len_ω_one (hδ : 0 < δ) (i : Fin (Shape.ω δ 1).cols) : (Shape.ω δ 1).len i = 1 := by
  have := Shape.colLen_smul_ω (δ := δ) (g := 1) hδ 1 i.rev
  rwa [one_smul, ite_eq_left (i.rev.2.trans_le (Shape.cols_ω_le 1))] at this

instance : Subsingleton (Fin (Shape.ω δ 1).cols) := Fin.subsingleton_iff_le_one.2 (Shape.cols_ω_le 1)

/-- The tableaux with one box. -/
@[expose] def Tab.oneEquiv (hδ : 0 < δ) : Tab (Shape.ω δ 1) ≃ Fin δ where
  toFun A := (A ⟨0, (Shape.cols_ω one_pos hδ).ge⟩).increasingList ⟨0, Shape.len_pos _ _⟩
  invFun a i := ⟨{a}, (Shape.len_ω_one hδ i).symm⟩
  left_inv A := Word.ext fun i => by
    obtain rfl := Subsingleton.elim ⟨0, (Shape.cols_ω one_pos hδ).ge⟩ i
    exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 (IndexSubset.increasingList_mem _ _))
      ((A _).card.trans (Shape.len_ω_one hδ _)).le
  right_inv a := Finset.mem_singleton.1 (IndexSubset.increasingList_mem ⟨{a}, _⟩ _)

end

/-! ## Forms and maps in the coordinates `x_Q` -/

section

open Matrix
open scoped Kronecker

variable {δ : ℕ} {R : Type*} [CommRing R] {ν ν' lam : Shape δ}

/-- The matrix whose columns are the `y_Q`, over `R`. -/
noncomputable abbrev yM (ν : Shape δ) (R : Type*) [CommRing R] : Matrix (Tab ν) (SST ν) R := (yMat ν).map Int.cast

/-- The tableau with the columns `[c_i]`, as a semistandard tableau. -/
@[expose] def ssTop (ν : Shape δ) : SST ν := ⟨top ν, semistandard_top ν⟩

/-- The coordinates `x_Q` of the flag vector `γ 𝗉_ν`. -/
@[expose] def ssVal (ν : Shape δ) (γ : Matrix (Fin δ) (Fin δ) R) : SST ν → R := fun Q => wordVal ν.len γ Q.1

/-- The restriction `H_ν` of `⨂_i ∧^(c_i) H` to `V_ν`. -/
@[expose] noncomputable def ssForm (ν : Shape δ) (H : Matrix (Fin δ) (Fin δ) R) : Matrix (SST ν) (SST ν) R :=
  (yM ν R)ᵀ * wordMat ν.len H * yM ν R

/-- The inclusion `V_(ν+ν') ⊆ V_ν ⊗ V_ν'`. -/
@[expose] noncomputable def ssAdd (ν ν' : Shape δ) : Matrix (SST ν × SST ν') (SST (ν + ν')) ℤ :=
  (yMat (ν + ν')).submatrix (fun p => (Tab.addEquiv ν ν').symm (p.1.1, p.2.1)) id

/-- The matrix of a map `V_ν ⊗ V_ν' → V_λ`. -/
@[expose] noncomputable def ssMap (A : Matrix (Tab lam) (Tab ν × Tab ν') ℚ) : Matrix (SST lam) (SST ν × SST ν') ℚ :=
  (A * (yM ν ℚ ⊗ₖ yM ν' ℚ)).submatrix Subtype.val id

/-- The same semistandard tableau, for an equal shape. -/
@[expose] def SST.cast (h : ν = ν') : SST ν ≃ SST ν' := Equiv.cast (congrArg SST h)

end

/-! ## Norms of highest weight vectors -/

section Potential

open Finset

variable {δ l : ℕ} {c : Fin l → ℕ}

namespace Shape

/-- Fact 20.2: `𝖽_ab(ν) = ν_a - ν_b + b - a`. -/
@[expose] def dd (ν : Shape δ) (a b : Fin δ) : ℤ := ν a - ν b + b - a

/-- Fact 20.2: `𝖽(ν) = ∏_(a < b) 𝖽_ab(ν)`. -/
@[expose] def ddProd (ν : Shape δ) : ℤ := ∏ a, ∏ b ∈ Ioi a, ν.dd a b

/-- Lemma 20.12 (b): `Π_S(μ)`. -/
@[expose] def pieriNorm (μ : Shape δ) (S : Finset (Fin δ)) : ℚ :=
  ∏ a ∈ Sᶜ, ∏ b ∈ S with a < b, (μ.dd a b : ℚ) / (μ.dd a b - 1)

/-- In Lemma 20.13: `Π(P) = ∏_i Π_(P_i)(ν^(i-1))`. -/
@[expose] def pathNorm (ν : Shape δ) (P : Word δ c) : ℚ := ∏ i : Fin l, (ν.addVec (P.pwt i)).pieriNorm (P i).1

end Shape

end Potential

/-! ## The maps of a path (Definitions 20.11, 20.14) -/

section Pieri

open Matrix Finset
open scoped Kronecker

variable {δ c : ℕ}

/-- Definition 20.11: `s_i`, the number of `a ∈ S` with `μ_a = i - 1`; here `k = i - 1`. -/
@[expose] def pieriLen (μ : Shape δ) (S : Finset (Fin δ)) (k : Fin (μ.cols + 1)) : ℕ := #{a ∈ S | μ a = k}

/-- Definition 20.11: the comultiplication `∧^c → ⨂_i ∧^(s_i)`, followed by the exterior products with the factors
`∧^(h_i)` of `𝒯_μ`, which are the columns from the left. -/
@[expose] def pieriRaw (μ μ' : Shape δ) (S : IndexSubset δ c) : Matrix (Tab μ') (Tab μ × IndexSubset δ c) ℤ :=
  of fun B p => ∑ D : Word δ (pieriLen μ S.1),
    (∏ k : Fin (μ.cols + 1), shuffle (p.1.col k) (D k).1 (B.col k)) * wedgeAll δ (pieriLen μ S.1) c p.2 D

/-- Definition 20.11: `π_(μ,S) : 𝒯_μ ⊗ ∧^c → 𝒯_μ'` for `μ' = μ + ε_S`, with the sign for which `𝗉_μ ⊗ e_S` is mapped to
`𝗉_μ'`. -/
@[expose] def pieriMap (μ μ' : Shape δ) (S : IndexSubset δ c) : Matrix (Tab μ') (Tab μ × IndexSubset δ c) ℤ :=
  pieriRaw μ μ' S (top μ') (top μ, S) • pieriRaw μ μ' S

end Pieri

section PathMaps

open Matrix Finset
open scoped Kronecker

variable {δ l : ℕ}

/-- The composition of the maps `f(ν^(i-1), ν^(i), P_i) ⊗ 1`, `i = 1, …, l`, from `𝒯_ν ⊗ ⨂_i ∧^(c i)` to `𝒯_λ`, where
`λ = ν^(l)`. -/
@[expose] def chain {A : Type*} [CommRing A]
    (f : ∀ (μ μ' : Shape δ) (c : ℕ) (_ : IndexSubset δ c), Matrix (Tab μ') (Tab μ × IndexSubset δ c) A)
    (lam : Shape δ) :
    ∀ {l : ℕ} {c : Fin l → ℕ} (ν : Shape δ) (_ : Word δ c), Matrix (Tab lam) (Tab ν × Word δ c) A
  | 0, _, ν, _ => of fun B p => if h : lam = ν then if Tab.cast h B = p.1 then 1 else 0 else 0
  | _ + 1, c, ν, P => of fun B p => ∑ M : Tab (ν.addVec (indicatorVector (P 0).1)),
      chain f lam (c := Fin.tail c) (ν.addVec (indicatorVector (P 0).1)) (fun j => P j.succ) B
        (M, fun j => p.2 j.succ) *
        f ν _ _ (P 0) M (p.1, p.2 0)

variable {c : Fin l → ℕ} {ν ν' lam : Shape δ}

/-- Definition 20.14: `π_P`. -/
@[expose] def pathMap (ν lam : Shape δ) (P : Word δ c) : Matrix (Tab lam) (Tab ν × Word δ c) ℤ :=
  chain (fun μ μ' _ => pieriMap μ μ') lam ν P

/-- Definition 20.14: `𝒜(ν,ν')`, the `ν`-dominant tableaux of shape `ν'`. -/
structure Path (ν ν' : Shape δ) where
  /-- the tableau -/
  tab : Tab ν'
  dominant : Word.Dominant ν tab

namespace Path

theorem tab_injective : Function.Injective (tab : Path ν ν' → Tab ν') := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

/-- The paths are the tableaux that are dominant. -/
@[expose] def equivSubtype (ν ν' : Shape δ) : Path ν ν' ≃ {P : Tab ν' // Word.Dominant ν P} :=
  ⟨fun α => ⟨α.1, α.2⟩, fun P => ⟨P.1, P.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Fintype (Path ν ν') := Fintype.ofEquiv _ (equivSubtype ν ν').symm

/-- Definition 20.14: `λ(α) = ν + σ(α)`. -/
@[expose] def shape (α : Path ν ν') : Shape δ := ⟨⇑ν + α.tab.wt, α.dominant.antitone_wt⟩

/-- Definition 20.14: the total order of `𝒜(ν,ν')`; see `lt_iff`. -/
noncomputable instance : LinearOrder (Path ν ν') :=
  LinearOrder.lift' (fun α => toLex (OrderDual.toDual (toLex ⇑α.shape), OrderDual.toDual α.tab.key))
    fun _ _ h => tab_injective (Word.key_injective (congrArg (fun p => (ofLex p).2) h))

end Path

variable (ν ν') in
/-- Definition 20.14: `𝓜_λ`, the equivariant maps `V_ν ⊗ V_ν' → V_λ`. -/
noncomputable abbrev PairHom (lam : Shape δ) : Submodule ℚ (Matrix (Tab lam) (Tab ν × Tab ν') ℚ) :=
  HomTo (pairRep ν ν') (VV ν ν' ℚ) lam

/-- Definition 20.14: `R̃_P = pr_λ ∘ π_P` on `V_ν ⊗ V_ν'`. -/
@[expose] noncomputable def pathTilde (ν lam : Shape δ) (P : Tab ν') : Matrix (Tab lam) (Tab ν × Tab ν') ℚ :=
  restrictProj ν ν' (pathMap ν lam P)

/-- Definition 20.14: `τ_A(x) = ⟨A(𝗉_ν ⊗ x), 𝗉_λ⟩`. -/
@[expose]
def tauTop (A : Matrix (Tab lam) (Tab ν × Tab ν') ℚ) (x : Tab ν' → ℚ) : ℚ := (A *ᵥ tensorOfTwo (hw ν ℚ) x) ⬝ᵥ hw lam ℚ

/-- `τ_A(b_Q)`. -/
@[expose]
noncomputable def tauB (A : Matrix (Tab lam) (Tab ν × Tab ν') ℚ) (Q : Tab ν') : ℚ := tauTop A fun B => bVec Q B

/-- Definition 20.14: `𝓜_(⊏P)`, the `A ∈ 𝓜_λ` with `τ_A(b_Q) = 0` for all semistandard `Q ⊒ P` of weight `λ - ν`. -/
@[expose]
noncomputable def homBelow (ν lam : Shape δ) (P : Tab ν') : Submodule ℚ (Matrix (Tab lam) (Tab ν × Tab ν') ℚ) where
  carrier := {A | A ∈ PairHom ν ν' lam ∧
    ∀ Q : Tab ν', Word.Semistandard Q → ⇑ν + Q.wt = lam → P.key ≤ Q.key → tauB A Q = 0}
  add_mem' hA hB := ⟨add_mem hA.1 hB.1, fun Q h h' h'' => by
    have e := congrArg₂ (· + ·) (hA.2 Q h h' h'') (hB.2 Q h h' h'')
    simpa only [tauB, tauTop, add_mulVec, add_dotProduct, add_zero] using e⟩
  zero_mem' := ⟨zero_mem _, fun _ _ _ _ => by simp [tauB, tauTop]⟩
  smul_mem' z _ hA := ⟨Submodule.smul_mem _ z hA.1, fun Q h h' h'' => by
    have e := congrArg (z • ·) (hA.2 Q h h' h'')
    simpa only [tauB, tauTop, smul_mulVec, smul_dotProduct, smul_zero] using e⟩

/-- Definition 20.14: the component of `R̃_P` orthogonal to `𝓜_(⊏P)`; see `pathR_spec`. -/
@[expose] noncomputable def pathR (ν lam : Shape δ) (P : Tab ν') : Matrix (Tab lam) (Tab ν × Tab ν') ℚ :=
  Classical.epsilon fun A => pathTilde ν lam P - A ∈ homBelow ν lam P ∧ ∀ B ∈ homBelow ν lam P, homInner A B = 0

/-- Definition 20.14: `R_α`. -/
@[expose] noncomputable def Path.R (α : Path ν ν') : Matrix (Tab α.shape) (Tab ν × Tab ν') ℚ := pathR ν α.shape α.tab

end PathMaps

/-! ## How tableaux are written -/

section

open Shape Finset

variable {δ : ℕ} {ν ν' : Shape δ}

noncomputable instance Tab.instEnc : Enc (Tab ν) := inferInstance

noncomputable instance SST.instEnc : Enc (SST ν) := inferInstance

noncomputable instance SST.instEnum : Enumeration (SST ν) := inferInstance

noncomputable instance instEncPath : Enc (Path ν ν') := ⟨fun α => enc α.tab⟩

/-- The dominant tableaux, in the order of the semistandard ones. -/
noncomputable instance : Enumeration (Path ν ν') where
  list := (Enumeration.list : List (SST ν')).filterMap fun Q : SST ν' =>
    if h : Word.Dominant ν Q.1 then some ⟨Q.1, h⟩ else none
  nodup := Enumeration.nodup.filterMap fun Q Q' α h h' => by
    obtain ⟨_, e⟩ := Option.dite_none_right_eq_some.1 h
    obtain ⟨_, e'⟩ := Option.dite_none_right_eq_some.1 h'
    exact Subtype.ext (congrArg Path.tab (Option.some.inj (e.trans e'.symm)) :)
  complete α := List.mem_filterMap.2 ⟨⟨α.tab, α.dominant.1⟩, Enumeration.complete _, by simp [α.dominant]⟩

end

/-! ## Special shapes -/

open Shape

variable {δ : ℕ}

instance (k : ℕ) : Unique (SST (k • ω δ δ)) :=
  have e (A : Tab (k • ω δ δ)) i : (A i).1 = Finset.univ :=
    Finset.eq_univ_of_card _ ((A i).card.trans ((len_smul_ω le_rfl i).trans (Fintype.card_fin δ).symm))
  ⟨⟨ssTop _⟩, fun _ => Subtype.ext (Word.ext fun i => (e _ i).trans (e _ i).symm)⟩

theorem semistandard_ω_one (A : Tab (ω δ 1)) : Word.Semistandard A := fun i j h => by
  obtain rfl := Subsingleton.elim i j
  omega

/-- The semistandard tableaux with one box. -/
@[expose] def SST.oneEquiv (hδ : 0 < δ) : SST (ω δ 1) ≃ Fin δ :=
  (Equiv.subtypeUnivEquiv (by exact semistandard_ω_one)).trans (Tab.oneEquiv hδ)

end QL
