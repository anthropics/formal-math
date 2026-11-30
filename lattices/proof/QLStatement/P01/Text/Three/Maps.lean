/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Maps

/-! TRUSTED. The procedures in the proofs of Lemmas C.8 and D.1 of paper 1 as texts, with what they read: the minors
`D_c`, `D_λ` of Definition 21.3, the shapes of the square-root step, and `withData`, which puts computed ideals and
Gram matrices into a lattice. A step that concerns a family of
shapes or of indices `α` is carried out for all members at once. In the marks the appendices C and D have the numbers
103 and 104. -/

public section

namespace QL

open Matrix Shape
open scoped Kronecker

variable {S : Interface} {δ : ℕ}

section

variable {E : Type} [Field E] {ι : Type}

open Classical in
/-- The lattice with the ideals `I` and the Gram matrix `T` (and `L` if these are not the data of a lattice). -/
@[expose] noncomputable def LatData.withData (L : LatData E ι) (I : ι → FractionalIdealOf E) (T : Matrix ι ι E) :
    LatData E ι :=
  if h : (∀ i, I i ≠ 0) ∧ TotPos T then ⟨I, h.1, T, h.2⟩ else L

open Classical in
/-- The lattice `L` with the norming sets of `N` (and `N` if they are not norming sets for `L`). -/
@[expose] noncomputable def NLat.withData [NumberField E] [Fintype ι] (N : NLat E ι) (L : LatData E ι) : NLat E ι :=
  if h : ∀ v, ∀ p ∈ N.P v, hermitianProduct (L.T.map v) p = 1 then
    { N with toHermitianLattice := L.lat, full := inferInstance, ideal := L.ideal, ne := L.ne, mod_eq := rfl, T := L.T,
             over := L.over, unit := h }
  else N

end

/-! ## The basis of flag vectors (Lemma C.8) -/

namespace Weyl

section

variable {R : Type*} [CommRing R] (ν : Shape δ)

open Classical in
/-- Tableaux with the property `P` are enumerated column by column: the lists of the sequences `(A_1, …, A_i)` for
`i = 0, 1, …, l`. A sequence is written as its extension by `A_j = [c_j]` for `j > i`. -/
@[expose] noncomputable def segments (P : Tab ν → Prop) : List (List (Tab ν)) :=
  (Enumeration.list : List (Fin ν.cols)).scanl
    (fun L i => (L.flatMap fun A => (Enumeration.list : List (IndexSubset δ (ν.len i))).map
      (Function.update A i)).filter P) [top ν]

/-- `∏_i (∧^(c_i) H)(γ e_[c_i], γ' e_[c_i])`, a product of determinants. -/
@[expose] def flagVal (H γ γ' : Matrix (Fin δ) (Fin δ) R) : R :=
  ∏ i, ((γᵀ * H * γ').submatrix (Fin.castLE (ν.len_le i)) (Fin.castLE (ν.len_le i))).det

/-- The matrices `γ_k`, numbered by the semistandard tableaux, and the inverse of the matrix `𝖸` of the coordinates
`x_Q` of the `w_k = γ_k 𝗉_ν`. -/
structure Flag where
  /-- the `γ_k` -/
  γ : SST ν → Matrix (Fin δ) (Fin δ) ℚ
  /-- `𝖸⁻¹` -/
  inv : Matrix (SST ν) (SST ν) ℚ

end

variable {J : Type} [Enumeration J] [Enc J] {μ : J → Shape δ} {E : Type} [Field E] [CharZero E] [Enc E]

/-- The lists of sequences, column by column, and the finished lists. -/
@[expose] noncomputable def columnText (line : List ℕ) (P : ∀ j, Tab (μ j) → Prop) : Alg S (∀ j, List (Tab (μ j))) := do
  let L ← Alg.step (line ++ [1]) fun j => segments (μ j) (P j)
  Alg.step (line ++ [2]) fun j => (L j).getLastD []

variable (μ) in
/-- Proof of C.8 (a), second and third paragraph, for the shapes `μ j`, with the matrices `𝖸`. The tableaux of the first
line are the index sets `SST (μ j)` of the later lines. -/
@[expose] noncomputable def basisText : Alg S ((∀ j, Flag (μ j)) × ∀ j, Matrix (SST (μ j)) (SST (μ j)) ℚ) := do
  let _ ← columnText (μ := μ) [103, 8, 0] fun _ => Word.Semistandard
  let P ← Alg.step [103, 8, 1] fun j => first (μ j)
  let γ ← Alg.step [103, 8, 2] fun j (k : SST (μ j)) =>
    ptMat ℚ ((Enumeration.list.filter (· ∈ P j)).getD ((Enumeration.equiv _).symm k) 0)
  let Y ← Alg.step [103, 8, 3] fun j => of fun Q k => ssVal (μ j) (γ j k) Q
  let Z ← Alg.step [103, 8, 4] fun j => (Y j)⁻¹
  return (fun j => ⟨γ j, Z j⟩, Y)

variable (μ) in
/-- The same, for the procedures that do not read `𝖸`. -/
@[expose] noncomputable def flagText : Alg S (∀ j, Flag (μ j)) := do return (← basisText μ).1

variable (F : ∀ j, Flag (μ j))

/-- Proof of C.8 (a), fourth paragraph, and of D.1, Step 4: forms on the `V_(μ j)` from their values `V j γ_k γ_k'` at
the `(w_k, w_k')`. -/
@[expose] noncomputable def formText (V : J → Matrix (Fin δ) (Fin δ) E → Matrix (Fin δ) (Fin δ) E → E) :
    Alg S (∀ j, Matrix (SST (μ j)) (SST (μ j)) E) := do
  let M ← Alg.step [104, 1, 4, 1] fun j => of fun k k' => V j (((F j).γ k).map Rat.cast) (((F j).γ k').map Rat.cast)
  Alg.step [104, 1, 4, 2] fun j => ((F j).inv.map Rat.cast)ᵀ * M j * (F j).inv.map Rat.cast

/-- D.1 (c): the restrictions of `⨂_i ∧^(c_i) H` to the `V_(μ j)`. -/
@[expose]
noncomputable def restrictText (H : Matrix (Fin δ) (Fin δ) E) : Alg S (∀ j, Matrix (SST (μ j)) (SST (μ j)) E) :=
  formText F fun j => flagVal (μ j) H

/-- D.1 (c) and Lemma 17.2: the products on the `L_(μ j)` of the majorized forms in the lists `c j`. -/
@[expose] noncomputable def productOn (c : J → List (Σ ν : Shape δ, MForm E (SST ν))) :
    Alg S (∀ j, MForm E (SST (μ j))) := do
  let φ ← formText F fun j γ γ' => ((c j).map fun x => ssVal x.1 γ ⬝ᵥ x.2.φ *ᵥ ssVal x.1 γ').prod
  let G ← formText F fun j γ γ' => ((c j).map fun x => ssVal x.1 γ ⬝ᵥ x.2.G *ᵥ ssVal x.1 γ').prod
  Alg.step [17, 2] fun j => ⟨φ j, G j, ((c j).map (·.2.s)).prod⟩

variable (μ) in
/-- The same, from the beginning. -/
@[expose] noncomputable def productText (c : J → List (Σ ν : Shape δ, MForm E (SST ν))) :
    Alg S (∀ j, MForm E (SST (μ j))) := do
  productOn (← flagText μ) c

/-- The pairs `a ≠ b`. -/
abbrev Off (δ : ℕ) : Type := {p : Fin δ × Fin δ // p.1 ≠ p.2}

/-- Proof of D.1, before Step 1: the matrices of the `γ = 1 + ε_ab` on the `V_(μ j)`, from the vectors `γ w_k`. -/
@[expose] noncomputable def actText : Alg S (∀ j, Off δ → Matrix (SST (μ j)) (SST (μ j)) ℚ) := do
  let V ← Alg.step [104, 1, 0, 1] fun j (p : Off δ) =>
    of fun Q k => ssVal (μ j) (transvection p.1.1 p.1.2 1 * (F j).γ k) Q
  Alg.step [104, 1, 0, 2] fun j p => V j p * (F j).inv

/-- The factors of `𝔞^σ`: the index `a`, `σ_a` times. -/
@[expose] def factorList (σ : Fin δ → ℕ) : List (Fin δ) := (List.finRange δ).flatMap fun a => .replicate (σ a) a

/-- Proof of C.8 (a), last sentence: the partial products of `𝔞^σ`, one multiplication each. -/
@[expose] noncomputable def partials (𝔞 : Fin δ → FractionalIdealOf E) (σ : Fin δ → ℕ) : List (FractionalIdealOf E) :=
  (factorList σ).scanl (fun x a => x * 𝔞 a) 1

variable (μ) in
/-- The weights `σ` of the semistandard tableaux of the shapes `μ j`, each once. -/
@[expose] noncomputable def weights : List (Fin δ → ℕ) :=
  (Enumeration.list.map fun j => Enumeration.list.map fun Q : SST (μ j) => Q.1.wt).flatten.dedup

variable [WeylFacts] {k : ℕ}

/-- C.8 (a): the lattices `L_(μ j)(U)`, which are given by their ideals and Gram matrices. -/
@[expose] noncomputable def weylText (U : LatData (EN k) (Fin δ)) : Alg S (∀ j, LatData (EN k) (SST (μ j))) := do
  let T ← restrictText F U.T
  let P ← Alg.step [103, 8, 5, 1] ((weights μ).map fun σ => (σ, partials U.ideal σ))
  let I ← Alg.step [103, 8, 5, 2] fun j (Q : SST (μ j)) => ((P.lookup Q.1.wt).getD []).getLastD 1
  return fun j => (U.weyl (μ j)).withData (I j) (T j)

variable (μ) in
/-- C.8 (a), from the beginning. -/
@[expose] noncomputable def latText (U : LatData (EN k) (Fin δ)) : Alg S (∀ j, LatData (EN k) (SST (μ j))) := do
  weylText (← flagText μ) U

end Weyl

/-! ## The maps R_α and the projections ϖ_α (Lemma D.1, Steps 1 to 3) -/

namespace Path

variable {ν ν' : Shape δ} (α : Path ν ν')

/-- The tableau, as a semistandard one. -/
@[expose] def sst : SST ν' := ⟨α.tab, α.dominant.1⟩

open Classical in
attribute [-instance] FinEnum.decEq in -- the test is decided classically
/-- The conditions `τ_A(y_Q) = 0` for the `Q` of the weight of `α` in a set. -/
@[expose] noncomputable def tauZero (p : SST ν' → Prop) : Submodule ℚ (SST α.shape × SST ν × SST ν' → ℚ) :=
  LinearMap.ker (of fun (Q : SST ν') q => if Q.1.wt = α.tab.wt ∧ p Q ∧ q = (ssTop α.shape, ssTop ν, Q) then (1 : ℚ)
    else 0).mulVecLin

end Path

namespace Approx

/-- Proposition 17.9 (Square root), with Proposition 21.14: the set of the shapes λ(α), α ∈ 𝒜(ν,ν). -/
@[expose] noncomputable def rootShapes (ν : Shape δ) : Finset (Shape δ) :=
  Finset.univ.image (Path.shape : Path ν ν → Shape δ)

noncomputable instance {ν : Shape δ} : Enumeration (rootShapes ν) := Sets.enumCoe _

theorem shape_mem_rootShapes {ν : Shape δ} (α : Path ν ν) : α.shape ∈ rootShapes ν :=
  Finset.mem_image_of_mem _ (Finset.mem_univ α)

end Approx

/-- The shape `λ(α)` as an index. -/
abbrev Path.member {ν : Shape δ} (α : Path ν ν) : Approx.rootShapes ν := ⟨α.shape, Approx.shape_mem_rootShapes α⟩

namespace Square

variable {R : Type*} [CommRing R] {l g : ℕ}

/-- Definition 21.3: `D_c(u)`, the minor of `u` on the first `c` rows and the last `c` columns, for `c ≤ min g l`. -/
@[expose] def D (c : ℕ) (u : Matrix (Fin l) (Fin g) R) : R :=
  (of fun i j : Fin c => extendByZero (fun r => extendByZero (u r) (g - c + j)) i).det

/-- Definition 21.3: `D_λ = ∏_c D_c^(λ_c - λ_(c+1))`, for `λ` with at most `min g l` parts. -/
@[expose] def Dsh (lam : Shape δ) (u : Matrix (Fin l) (Fin g) R) : R := ∏ c ∈ Finset.Icc 1 (min g l), D c u ^ lam.mult c

end Square

namespace Maps

open Weyl Square Module

/-- Proof of D.1, Step 3: the matrix `u` with entries 1 in the positions `(g + i, g + 1 - i)`, `i ≤ min {g, δ - g}`, and
0 elsewhere; here `δ = g + l`, and the row `b` of `u` (from 0) is the row `g + b + 1` of the paper. -/
@[expose] def anti (l g : ℕ) : Matrix (Fin l) (Fin g) ℚ := of fun b a => if b.1 + a.1 + 1 = g then 1 else 0

/-- The matrix `γ_u` of Definition 21.3 for `u = anti (δ - g) g`. -/
@[expose] def antiGam (δ g : ℕ) : Matrix (Fin δ) (Fin δ) ℚ :=
  of fun b a => if b = a ∨ g ≤ b.1 ∧ b.1 - g + a.1 + 1 = g then 1 else 0

/-- The solution `x ∈ L` of `φ(x) = c`, for a line `L`. -/
@[expose] noncomputable def onLine {J : Type} [Fintype J] (L : Submodule ℚ (J → ℚ)) (φ : J → ℚ) (c : ℚ) : J → ℚ :=
  (c / φ ⬝ᵥ projOf L *ᵥ φ) • projOf L *ᵥ φ

variable {ν lam : Shape δ}

/-- The solutions `A : V_ν ⊗ V_ν → V_λ` of `A γ = γ A`, where the `γ` act by `a` on `V_ν` and by `b` on `V_λ`. -/
@[expose] noncomputable def homSpace (a : Off δ → Matrix (SST ν) (SST ν) ℚ) (b : Off δ → Matrix (SST lam) (SST lam) ℚ) :
    Submodule ℚ (SST lam × SST ν × SST ν → ℚ) :=
  ⨅ p, LinearMap.ker ((1 : Matrix (SST lam) (SST lam) ℚ) ⊗ₖ (a p ⊗ₖ a p)ᵀ -
    b p ⊗ₖ (1 : Matrix (SST ν × SST ν) (SST ν × SST ν) ℚ)).mulVecLin

variable {𝒜 : Type} [Enumeration 𝒜] [Enc 𝒜] {μ : 𝒜 → Shape δ}

/-- Step 1: the spaces `𝓜_λ` for `λ = μ α`. -/
@[expose] noncomputable def homText (F : Flag ν) (G : ∀ α, Flag (μ α)) :
    Alg S (∀ α, Submodule ℚ (SST (μ α) × SST ν × SST ν → ℚ)) := do
  let a ← actText fun _ : Unit => F
  let b ← actText G
  Alg.step [104, 1, 1, 2] fun α => homSpace (a ()) (b α)

open Classical in
/-- Step 1: the matrices of the `R_α`, `α ∈ 𝒜(ν,ν)`. -/
@[expose] noncomputable def pathText (F : Flag ν) (G : ∀ l : Approx.rootShapes ν, Flag l.1) :
    Alg S (∀ α : Path ν ν, Matrix (SST α.shape) (SST ν × SST ν) ℚ) := do
  let M ← homText F G
  let B ← Alg.step [104, 1, 1, 3] fun α : Path ν ν => M α.member ⊓ α.tauZero fun Q => α.tab.key ≤ Q.1.key
  let T ← restrictText (fun _ : Unit => F) (1 : Matrix _ _ ℚ)
  let T' ← restrictText G (1 : Matrix _ _ ℚ)
  let L ← Alg.step [104, 1, 1, 4] fun α : Path ν ν =>
    M α.member ⊓ LinearMap.ker (projOf (B α) * T' α.member ⊗ₖ ((T ())⁻¹ ⊗ₖ (T ())⁻¹)).mulVecLin ⊓
      α.tauZero fun Q => α.tab.key < Q.1.key
  Alg.step [104, 1, 1, 5] fun α => of fun Q p => onLine (L α) (Pi.single (ssTop _, ssTop _, α.sst) 1) 1 (Q, p)

/-- Step 3: the matrices of the equivariant maps `A : V_ν ⊗ V_ν → V_(μ α)` for which the coordinate of
`A(e_[g]^m ⊗ ξ(u)^m)` at the first tableau is `D_(sh α)(u)`. -/
@[expose] noncomputable def chartText (g : ℕ) (sh : 𝒜 → Shape δ) (F : Flag ν) (G : ∀ α, Flag (μ α)) :
    Alg S (∀ α, Matrix (SST (μ α)) (SST ν × SST ν) ℚ) := do
  let M ← homText F G
  let x ← Alg.step [104, 1, 3, 2] (tensorOfTwo (ssVal ν (1 : Matrix _ _ ℚ)) (ssVal ν (antiGam δ g)))
  let d ← Alg.step [104, 1, 3, 3] fun α => Dsh (sh α) (anti (δ - g) g)
  Alg.step [104, 1, 3, 4] fun α => of fun Q p => onLine (M α) (tensorOfTwo (Pi.single (ssTop _) 1) x) (d α) (Q, p)

variable [Fintype 𝒜] [LinearOrder 𝒜] (R : ∀ α, Matrix (SST (μ α)) (SST ν × SST ν) ℚ)

/-- Step 1, last sentence: the maps `F ↦ [F]_α`, from the inverse of `x ↦ (R_α x)_α`. -/
@[expose] noncomputable def compText : Alg S (∀ α, Matrix (SST ν × SST ν) (SST (μ α)) ℚ) := do
  let A ← Alg.step [104, 1, 1, 6] (pinv (of fun q : Σ α, SST (μ α) => R q.1 q.2))
  return fun α => A.submatrix id fun Q => ⟨α, Q⟩

/-- Step 2: the spaces `X_(≤ α)`, the weights, a basis of every weight space, the lengths of the segments, the
projections. -/
@[expose] noncomputable def projText : Alg S (𝒜 → Matrix (SST ν × SST ν) (SST ν × SST ν) ℤ) := do
  let X ← Alg.step [104, 1, 2, 1] fun α => ⨅ β > α, LinearMap.ker (R β).mulVecLin
  let W ← Alg.step [104, 1, 2, 1, 1] (Enumeration.list.map (pairWt (ν := ν))).dedup
  let b ← Alg.step [104, 1, 2, 2] (W.map fun σ => flagList (wtLat pairWt σ) X)
  let n ← Alg.step [104, 1, 2, 3] fun α => W.map fun σ => finrank ℤ ↥(wtLat pairWt σ ⊓ (X α).restrictScalars ℤ)
  Alg.step [104, 1, 2, 4] fun α => of fun i j =>
    (cutAfter (b.getD (W.idxOf (pairWt j)) []) ((n α).getD (W.idxOf (pairWt j)) 0) (Pi.single j 1) i).num

variable (ν μ) in
/-- What Steps 1 to 3 find for maps `R_α : V_ν ⊗ V_ν → V_(μ α)`: the bases of flag vectors, and the rational matrices of
the `R_α`, of the `F ↦ [F]_α` and of the `ϖ_α`. -/
structure Found where
  /-- the basis of flag vectors of `V_ν` -/
  F : Flag ν
  /-- those of the `V_(μ α)` -/
  G : ∀ α, Flag (μ α)
  R : ∀ α, Matrix (SST (μ α)) (SST ν × SST ν) ℚ
  /-- the matrices of the `F ↦ [F]_α` -/
  C : ∀ α, Matrix (SST ν × SST ν) (SST (μ α)) ℚ
  ϖ : 𝒜 → Matrix (SST ν × SST ν) (SST ν × SST ν) ℤ

/-- The other matrices, from those of the `R_α`. -/
@[expose] noncomputable def foundText (F : Flag ν) (G : ∀ α, Flag (μ α)) : Alg S (Found ν μ) := do
  let C ← compText R
  let ϖ ← projText R
  return ⟨F, G, R, C, ϖ⟩

/-- Maps from the functionals on `V_λ` to the forms on `V_ν`, like `ι_α` and `ϑ_α`. -/
abbrev ToForms (E : Type) [Field E] (ν lam : Shape δ) : Type := (SST lam → E) →ₗ[E] Matrix (SST ν) (SST ν) E

/-- What D.1 (b) (ii) lists for one `α`: `ι_α`, `ϑ_α` and `F ↦ [F]_α` of Convention 21.12. -/
structure Piece (E : Type) [Field E] (ν lam : Shape δ) where
  /-- `ι_α` -/
  lift : ToForms E ν lam
  /-- `ϑ_α` -/
  theta : ToForms E ν lam
  /-- the matrix of `F ↦ [F]_α` -/
  comp : Matrix (SST ν × SST ν) (SST lam) E

noncomputable instance {k : ℕ} {ν lam : Shape δ} : Enc (Piece (EN k) ν lam) := ⟨fun e => enc (e.lift, e.theta, e.comp)⟩

/-- `ι_α` and the matrix of `R_α ∘ ϖ_α`. -/
abbrev Over (E : Type) [Field E] (ν lam : Shape δ) : Type := ToForms E ν lam × Matrix (SST lam) (SST ν × SST ν) E

/-- `ϑ_α` of 21.9 (a), from the matrix of `R_α ∘ ϖ_α`. -/
@[expose] def theta {E : Type} [Field E] (A : Matrix (SST lam) (SST ν × SST ν) E) : ToForms E ν lam :=
  (2 : E) • formOf A

/-- `ϑ_α` of 21.9 (b). -/
@[expose] def thetaSym {E : Type} [Field E] (A : Matrix (SST lam) (SST ν × SST ν) E) : ToForms E ν lam :=
  formOf A + formOf (A.submatrix id Prod.swap)

/-- D.1 (a) (iv), (b) (i): the maps `ι_α` and `ϑ_α` of 21.9 (a). -/
@[expose] noncomputable def mapsText {k : ℕ} (o : ∀ α, Over (EN k) ν (μ α)) :
    Alg S (∀ α, ToForms (EN k) ν (μ α) × ToForms (EN k) ν (μ α)) :=
  Alg.step [104, 1, 5, 2] fun α => ((o α).1, theta (o α).2)

namespace Found

variable (d : Found ν μ) (E : Type) [Field E] (α : 𝒜)

/-- `R_α ∘ ϖ_α` over `E`. -/
@[expose] def cut : Matrix (SST (μ α)) (SST ν × SST ν) E := (d.R α).map Rat.cast * (d.ϖ α).map Int.cast

/-- `ι_α(u) = u ∘ R_α`. -/
@[expose] def lift : (SST (μ α) → E) →ₗ[E] Matrix (SST ν) (SST ν) E := formOf ((d.R α).map Rat.cast)

/-- D.1 (a) (iv), (b): the maps `ι_α` and the matrices of the `R_α ∘ ϖ_α`, for the indices `α = e j`. The proof has no
step for these items; the marks 104.1.5 stand for them. -/
@[expose] noncomputable def overText (k : ℕ) {J : Type} [Enumeration J] [Enc J] (e : J → 𝒜) :
    Alg S (∀ j, Over (EN k) ν (μ (e j))) :=
  Alg.step [104, 1, 5, 1] fun j => (d.lift (EN k) (e j), d.cut (EN k) (e j))

end Found

variable (ν) in
/-- D.1 (a): the set `𝒜(ν,ν)`, the shapes `λ(α)`, the bases of flag vectors, one for each shape. The first two are
the index set `Path ν ν` and the family `Path.shape` of the later lines. -/
@[expose] noncomputable def shapesText :
    Alg S ((Path ν ν → Shape δ) × Flag ν × ∀ l : Approx.rootShapes ν, Flag l.1) := do
  let _ ← columnText (μ := fun _ : Unit => ν) [104, 1, 1, 0] fun _ => Word.Dominant ν
  let shapes ← Alg.step [104, 1, 1, 1] fun α : Path ν ν => α.shape
  let F ← flagText fun _ : Unit => ν
  let G ← flagText fun l : Approx.rootShapes ν => l.1
  return (shapes, F (), G)

/-- D.1 (a), Steps 1 and 2: the matrices. -/
@[expose] noncomputable def pathsOn (F : Flag ν) (G : ∀ l : Approx.rootShapes ν, Flag l.1) :
    Alg S (Found ν fun α : Path ν ν => α.shape) := do
  foundText (← pathText F G) F fun α => G α.member

variable (ν) in
/-- The same, from the beginning. -/
@[expose] noncomputable def pathsText : Alg S (Found ν fun α : Path ν ν => α.shape) := do
  let b ← shapesText ν
  pathsOn b.2.1 b.2.2

/-- D.1 (b), Step 3: the set `𝒜_m`, the shapes `ν(α)`, the matrices. -/
@[expose] noncomputable def alphaText {g : ℕ} (hg : g ∈ Set.Ioo 0 δ) (m : ℕ) :
    Alg S (Found (m • ω δ g) (Alpha.nu (hg := hg) (m := m))) := do
  let _ ← Alg.step [104, 1, 3, 1] fun α : Alpha hg m => α.nu
  let F ← flagText fun _ : Unit => m • ω δ g
  let G ← flagText Alpha.nu
  let R ← chartText g Alpha.sh (F ()) G
  foundText R (F ()) G

/-- D.1 (b): the matrix of `pr_*`. -/
@[expose] noncomputable def Found.low {g m : ℕ} {hg : g ∈ Set.Ioo 0 δ}
    (d : Found (m • ω δ g) (Alpha.nu (hg := hg) (m := m))) :
    Matrix (SST (m • ω δ g) × SST (m • ω δ g)) (SST (m • ω δ g) × SST (m • ω δ g)) ℚ :=
  ∑ α : AlphaEven hg m with α.1.size < eStar (tg δ g), d.C α.1 * d.R α.1

/-- D.1 (b): the numbers `ε_α`; the maps `ι_α`, `ϑ_α`, `F ↦ [F]_α` for `𝒜_m⁺`; the matrix of `pr_*`. -/
@[expose] noncomputable def Found.piecesText [DegreeFacts] [Part3.Apps] [Pow2Rule] {g m : ℕ} {hg : g ∈ Set.Ioo 0 δ}
    (d : Found (m • ω δ g) (Alpha.nu (hg := hg) (m := m))) {k : ℕ}
    (o : ∀ α : AlphaEven hg m, Over (EN k) (m • ω δ g) α.1.nu) : Alg S ((Alpha hg m → ℚ) ×
      (∀ α : AlphaEven hg m, Piece (EN k) (m • ω δ g) α.1.nu) ×
      Matrix (SST (m • ω δ g) × SST (m • ω δ g)) (SST (m • ω δ g) × SST (m • ω δ g)) ℚ) := do
  let ε ← Alg.step [104, 1, 3, 5] fun α : Alpha hg m => epsNear δ g m α.sh
  let f ← Alg.step [104, 1, 5, 3] fun α => Piece.mk (o α).1 (thetaSym (o α).2) ((d.C α.1).map Rat.cast)
  let π ← Alg.step [104, 1, 3, 9] d.low
  return (ε, f, π)

/-- D.1 (d), Step 4, for the given vector `y = ∑ b_k w_k`: the set `S₀`, the ratios, the space `W_E`. The coordinates
of `y` are read by the rule `y_A = ∑ b_k (w_k)_A` of C.8 (a). -/
@[expose] noncomputable def underText {E : Type} [Field E] [CharZero E] [IsFormallyReal E] [Enc E] {g m : ℕ}
    (hg : g ≤ δ) (y : SST (m • ω δ g) → E) : Alg S (Submodule E (Fin δ → E)) := do
  let F ← flagText fun _ : Unit => m • ω δ g
  let b ← Alg.step [104, 1, 4, 4] ((F ()).inv.map Rat.cast *ᵥ y)
  let x (A : Tab (m • ω δ g)) : E := ∑ q, b q * wordVal _ (((F ()).γ q).map Rat.cast) A
  let S₀ ← Alg.step [104, 1, 4, 5] (firstCol hg x)
  let ξ ← Alg.step [104, 1, 4, 6] (ratios m S₀ x)
  Alg.step [104, 1, 4, 7] (wedgeKer ξ)

end Maps

namespace Square

open Weyl Maps

variable [WeylFacts] [FlagFacts] {k : ℕ} (U : LatData (EN k) (Fin δ))

/-- D.1 (a) and the second part of (c): the filtered space of the square-root step on `L_ν`, and the metric of `L_ν`.
The line for `𝒮` only puts computed objects together; it is not printed. The norming sets, the numbers `ε_α` and the
sets `Z_(α,v)` are not data: they are taken from `rootFiltered U 0`, where `0` holds the place of the `ϖ_α`. -/
@[expose] noncomputable def rootText (ν : Shape δ) :
    Alg S (Filtered (EN k) (SST ν) (Path ν ν) (fun α => SST α.shape) × Matrix (SST ν) (SST ν) (EN k)) := do
  let b ← shapesText ν
  let d ← pathsOn b.2.1 b.2.2
  let f ← mapsText (← d.overText k id)
  let L ← weylText b.2.2 U
  let 𝒮 ← Alg.step [104, 1, 5, 4] { rootFiltered U 0 with
    L α := (U.weylN α.shape).withData (L α.member)
    lift α := (f α).1
    theta α := (f α).2
    compMat α := (d.C α).map Rat.cast }
  return (𝒮, (← restrictText (fun _ : Unit => d.F) U.T) ())

omit [WeylFacts] [FlagFacts] in
/-- D.1, Step 3, last sentence, for `m = 2 j`: the matrix of `R'_∅`, the map `ι_0` and the functional `ψ_0`. -/
@[expose] noncomputable def evenText {g : ℕ} (hg : g ∈ Set.Ioo 0 δ) {j : ℕ} (F : Flag ((2 * j) • ω δ g))
    (F' : Flag (j • ω δ g)) :
    Alg S (ToForms (EN k) (j • ω δ g) ((2 * j) • ω δ g) × (SST ((2 * j) • ω δ g) → EN k)) := do
  let R₀ ← chartText g 0 F' fun _ : Unit => F
  let ι₀ ← Alg.step [104, 1, 3, 10] (formOf ((R₀ ()).map Rat.cast))
  let ψ ← Alg.step [104, 1, 3, 7] ((fun q => ((((F.γ q).map Rat.cast)ᵀ * U.T * (F.γ q).map Rat.cast).submatrix
    (Fin.castLE hg.2.le) (Fin.castLE hg.2.le)).det ^ j) ᵥ* F.inv.map Rat.cast)
  return (ι₀, ψ)

variable [DegreeFacts] [Part3.Apps] [Pow2Rule] in
/-- D.1 (b) for `m = 2 j`: the objects of Convention 21.12, with the vectors `γ_k 𝗉_(j ω_g)` and `𝖸⁻¹`, from which the
products `Q_ψ` are computed by Step 4. The last line only puts computed objects together; it is not printed. -/
@[expose] noncomputable def calculusText {g : ℕ} (hg : g ∈ Set.Ioo 0 δ) (j : ℕ) : Alg S (Descent.Calculus (EN k)
    (SST ((2 * j) • ω δ g)) (SST (j • ω δ g)) (Fin δ) (AlphaEven hg (2 * j)) fun α => SST α.1.nu) := do
  let d ← alphaText hg (2 * j)
  let p ← d.piecesText (← d.overText k Subtype.val)
  let F' ← flagText fun _ : Unit => j • ω δ g
  let e ← evenText U hg d.F (F' ())
  let x ← Alg.step [104, 1, 4, 0] (of fun p q => ssVal (j • ω δ g) (d.F.γ q) p)
  let L ← weylText (fun _ : Unit => d.F) U
  let L' ← weylText F' U
  let M ← weylText (fun α : AlphaEven hg (2 * j) => d.G α.1) U
  Alg.step [104, 1, 5, 5] { calculus U hg j with
    L := (U.weylN _).withData (L ())
    L' := (U.weylN _).withData (L' ())
    fil := { (calculus U hg j).fil with
      L α := (U.weylN _).withData (M α)
      lift α := (p.2.1 α).lift
      theta α := (p.2.1 α).theta
      compMat α := (p.2.1 α).comp }
    eps α := p.1 α.1
    R α := (d.R α.1).map Rat.cast
    half := x.map Rat.cast
    inv := d.F.inv.map Rat.cast
    lift₀ := e.1
    psi₀ := e.2
    projMat := p.2.2.map Rat.cast }

end Square

end QL
