/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Forms
public import QLStatement.Base.Number.Orbits
public import QLStatement.P01.Three.Data
public import QLStatement.P01.Three.Weyl

/-! TRUSTED. No machine here. Weyl modules, majorized forms, filtered spaces of forms, the objects of the improvement
procedure (paper 1, Definitions C.7, 17.1, 19.4, Convention 21.12). -/

public section

namespace QL

/-! ## Weyl modules (Definition C.7) -/

section

variable {E : Type} [Field E] {δ : ℕ}

/-- Lemma 20.10: `𝔞^σ = ∏_a 𝔞_a^(σ_a)`. -/
@[expose] noncomputable def idealPow (𝔞 : Fin δ → FractionalIdealOf E) (σ : Fin δ → ℕ) : FractionalIdealOf E :=
  ∏ a, 𝔞 a ^ σ a

variable [NumberField E]

theorem idealPow_ne_zero {𝔞 : Fin δ → FractionalIdealOf E} (h : ∀ a, 𝔞 a ≠ 0) (σ : Fin δ → ℕ) : idealPow 𝔞 σ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (h a)

/-- The restriction of `⨂_i ∧^(c_i) H` to `V_ν` is a metric; the library proves it. -/
class WeylFacts : Prop where
  totPos : ∀ {E : Type} [Field E] {δ : ℕ} {H : Matrix (Fin δ) (Fin δ) E}, TotPos H → ∀ ν : Shape δ, TotPos (ssForm ν H)

/-- Definition C.7: the pseudo-basis `(𝔞^σ(Q), y_Q)` and the Gram matrix of `T` at the `y_Q`. -/
@[expose] noncomputable def LatData.weyl [WeylFacts] (U : LatData E (Fin δ)) (ν : Shape δ) : LatData E (SST ν) :=
  ⟨fun Q => idealPow U.ideal Q.1.wt, fun _ => idealPow_ne_zero U.ne _, ssForm ν U.T, WeylFacts.totPos U.pos ν⟩

end

/-- Definition 15.10: a unit flag vector at a place where the metric of `U` has the Gram matrix `H`: a flag vector `𝗉`
over `ℂ` with `T(𝗉, 𝗉̄) = 1`. The paper uses the notion at real places only. -/
@[expose] def IsUnitFlag {δ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) {𝕜 : Type} [RCLike 𝕜] [Algebra 𝕜 ℂ]
    (H : Matrix (Fin δ) (Fin δ) 𝕜) (p : Word δ d → ℂ) : Prop :=
  IsFlagTensor d p ∧ hermitianProduct (wordMat d H) p = 1

/-! ## Majorized forms (Definition 17.1) -/

section

open Matrix NumberField
open scoped MatrixOrder Kronecker

variable {E : Type} [Field E] {ι ι' υ : Type} [Fintype ι] [Fintype ι'] [Fintype υ]

variable (E ι) in
/-- Definition 17.1: a lattice with norming sets `(Σ, T, P)`, in the coordinates of a pseudo-basis (Definition C.2). -/
structure NLat extends HermitianLattice E ι where
  full : toHermitianLattice.Full
  /-- the ideals of the pseudo-basis -/
  ideal : ι → FractionalIdealOf E
  ne : ∀ i, ideal i ≠ 0
  mod_eq : carrierModule = directSumOfIdeals ideal
  /-- the metric, defined over `E` -/
  T : Matrix ι ι E
  over : metric.Over T
  /-- the norming set at `v`, a subset of `Σ_v ⊗ ℂ` -/
  P : Place E → Set (ι → ℂ)
  compact : ∀ v : Place E, IsCompact (P v)
  span : ∀ v : Place E, Submodule.span ℂ (P v) = ⊤
  conj : ∀ v : Place E, ∀ p ∈ P v, star p ∈ P v
  unit : ∀ v : Place E, ∀ p ∈ P v, hermitianProduct (T.map v) p = 1

theorem NLat.totPos (S : NLat E ι) : TotPos S.T := fun v => S.over v ▸ S.metric.posDef v

/-- The encoding of `(Σ, T)` (Definition C.2). -/
@[expose] def NLat.data (S : NLat E ι) : LatData E ι := ⟨S.ideal, S.ne, S.T, S.totPos⟩

namespace MForm

/-- Lemma 17.2: the restrictions of `φ ⊗ φ'` and `G ⊗ G'` along `A`, and `s s'`. -/
@[expose] def prod (c : MForm E ι) (c' : MForm E ι') (A : Matrix (ι × ι') υ E) : MForm E υ :=
  ⟨Aᵀ * (c.φ ⊗ₖ c'.φ) * A, Aᵀ * (c.G ⊗ₖ c'.G) * A, c.s * c'.s⟩

/-- The triple `(φ, s T, s)` (Lemma 17.2 (d)). -/
@[expose] def ofForm (φ T : Matrix ι ι E) (s : ℚ) : MForm E ι := ⟨φ, (s : E) • T, s⟩

/-- The logarithm `log s` of the bound (Definition 17.1). -/
@[expose] noncomputable def logBound (c : MForm E ι) : ℝ := Real.log c.s

end MForm

namespace NLat

variable (S : NLat E ι) [DecidableEq ι]

/-- (17.1): the metric `G`, defined over `E`, and `s > 0` satisfy the trace condition for `K`. -/
structure TraceCond (K : Place E → Matrix ι ι ℝ) (G : Matrix ι ι E) (s : ℚ) : Prop where
  pos : TotPos G
  s_pos : 0 < s
  trace_le : ∀ v : Place E, ((G.map v)⁻¹ * K v).trace ≤ 1
  sup_le : ∀ v : Place E, supForm (S.P v) (G.map v) ≤ s

/-- Definition 17.1: `(φ, G, s)` is a majorized form on `(Σ, T, P)`. -/
structure IsMajorized (c : MForm E ι) : Prop extends S.TraceCond (fun v => c.φ.map v) c.G c.s where
  integral : S.IsIntegralForm c.φ

/-- The norming sets are orbits as in Lemma 17.2 (a). -/
@[expose] def Orbits : Prop := ∀ v : Place E, IsOrbit (S.T.map v) (S.P v)

/-- For every `v` the space `Y_v` is spanned by a real element of `P_v` (Lemma 17.2 (b)). -/
@[expose] def SpannedByReal (Y : Submodule (𝓞 E) (ι → E)) : Prop :=
  ∀ v : Place E, ∃ x : ι → ℝ, (fun i => (x i : ℂ)) ∈ S.P v ∧ spanAt Y v = Submodule.span ℝ {x}

/-- `A` embeds `Ξ` into `Σ ⊗ Σ'`, and the elements of its norming sets are products (Lemma 17.2 (c)). -/
structure IsProd (X : NLat E υ) (S : NLat E ι) (S' : NLat E ι') (A : Matrix (ι × ι') υ E) : Prop where
  inj : Function.Injective A.mulVec
  maps : ∀ x ∈ X.carrierModule, A *ᵥ x ∈ tensorSpan S.carrierModule S'.carrierModule
  norming : ∀ v : Place E, ∀ p ∈ X.P v, ∃ a ∈ S.P v, ∃ b ∈ S'.P v, (A.map v).map (↑) *ᵥ p = fun q => a q.1 * b q.2

/-- The hypothesis of Lemma 17.2 (c): `A` identifies `Ξ` with a saturated submodule of `Σ ⊗ Σ'`, with the induced metric
and with norming sets whose elements are products. -/
structure IsSatProd (X : NLat E υ) (S : NLat E ι) (S' : NLat E ι') (A : Matrix (ι × ι') υ E) : Prop
    extends X.IsProd S S' A where
  saturated : ∀ x, A *ᵥ x ∈ tensorSpan S.carrierModule S'.carrierModule → x ∈ X.carrierModule
  induced : X.T = Aᵀ * (S.T ⊗ₖ S'.T) * A

end NLat

/-- The unit sphere of a metric is a norming set; the library proves it. -/
class SphereFacts : Prop where
  compact : ∀ {ι : Type} [Fintype ι] {T : Matrix ι ι ℝ}, T.PosDef →
    IsCompact ((fun x i => (x i : ℂ)) '' {x : ι → ℝ | x ⬝ᵥ T *ᵥ x = 1})
  span : ∀ {ι : Type} [Fintype ι] {T : Matrix ι ι ℝ}, T.PosDef →
    Submodule.span ℂ ((fun x i => (x i : ℂ)) '' {x : ι → ℝ | x ⬝ᵥ T *ᵥ x = 1}) = ⊤

/-- The unit sphere of `Σ_v`, the norming set if none is specified (Definition 17.1). -/
@[expose] noncomputable def NLat.sphere [SphereFacts] [NumberField E] (U : LatData E ι) : NLat E ι where
  toHermitianLattice := U.lat
  full := inferInstance
  ideal := U.ideal
  ne := U.ne
  mod_eq := rfl
  T := U.T
  over := U.over
  P v := (fun x i => (x i : ℂ)) '' {x : ι → ℝ | x ⬝ᵥ U.T.map v *ᵥ x = 1}
  compact v := SphereFacts.compact (U.pos v)
  span v := by rw [SphereFacts.span (U.pos v)]
  conj := by rintro v _ ⟨x, hx, rfl⟩; exact ⟨x, hx, by ext; simp⟩
  unit := by rintro v _ ⟨x, hx, rfl⟩; simpa [hermitianProduct, sesq, castVec, dotProduct, mulVec] using hx

end

section

open Matrix NumberField
open scoped Kronecker

variable {δ : ℕ} {F : Type*} [Field F] {ν : Shape δ}

variable (ν) in
/-- Definition 15.10: a flag vector of shape `ν`, in the coordinates `x_Q`. -/
@[expose] def IsFlagSS (y : SST ν → F) : Prop := ∃ (z : F) (γ : Matrix (Fin δ) (Fin δ) F), IsUnit γ ∧ y = z • ssVal ν γ

variable (ν) in
/-- Definition 15.10: the unit flag vectors for the metric `H` at a real place. -/
@[expose] def unitFlags (H : Matrix (Fin δ) (Fin δ) ℝ) : Set (SST ν → ℂ) :=
  (fun p Q => p Q.1) '' {p : Tab ν → ℂ | IsUnitFlag ν.len H p}

/-- The unit flag vectors form a norming set (Remark 20.3); the library proves it. -/
class FlagFacts : Prop where
  compact : ∀ {δ} {ν : Shape δ} {H : Matrix (Fin δ) (Fin δ) ℝ}, H.PosDef → IsCompact (unitFlags ν H)
  span : ∀ {δ} {ν : Shape δ} {H : Matrix (Fin δ) (Fin δ) ℝ}, H.PosDef → Submodule.span ℂ (unitFlags ν H) = ⊤
  conj : ∀ {δ} {ν : Shape δ} {H : Matrix (Fin δ) (Fin δ) ℝ}, ∀ p ∈ unitFlags ν H, star p ∈ unitFlags ν H
  unit : ∀ {E : Type} [Field E] {δ} {ν : Shape δ} {T : Matrix (Fin δ) (Fin δ) E} (v : Place E),
    ∀ p ∈ unitFlags ν (T.map v), hermitianProduct ((ssForm ν T).map v) p = 1

/-- Definition 17.1: `L_ν(U)` with the unit flag vectors as norming sets. -/
@[expose]
noncomputable def LatData.weylN [WeylFacts] [FlagFacts] {E : Type} [Field E] [NumberField E] (U : LatData E (Fin δ))
    (ν : Shape δ) : NLat E (SST ν) where
  toHermitianLattice := (U.weyl ν).lat
  full := inferInstance
  ideal := (U.weyl ν).ideal
  ne := (U.weyl ν).ne
  mod_eq := rfl
  T := ssForm ν U.T
  over := (U.weyl ν).over
  P v := unitFlags ν (U.T.map v)
  compact v := FlagFacts.compact (U.pos v)
  span v := FlagFacts.span (U.pos v)
  conj _ := FlagFacts.conj
  unit := FlagFacts.unit

end

section

variable {E : Type} [Field E] [Enc E] {ι : Type} [Enumeration ι] [Enc ι]

instance instEncMForm : Enc (MForm E ι) := ⟨fun c => enc (c.φ, c.G, c.s)⟩

/-- The norming sets are not given to algorithms. -/
noncomputable instance instEncNLat {k : ℕ} [Fintype ι] : Enc (NLat (EN k) ι) := ⟨fun S => enc (S.ideal, S.T)⟩

end

/-! ## Filtered spaces of forms (Definition 19.4) -/

section

open Matrix

variable {E : Type} [Field E] [CharZero E] {ι : Type} [Fintype ι]

variable (E ι) in
/-- The data of a filtered space of forms (Definition 19.4) on a lattice in `ι → E`; `𝒜` is the ordered set. -/
structure Filtered (𝒜 : Type) (κ : 𝒜 → Type) [∀ α, Fintype (κ α)] where
  /-- the space `𝒮` consists of the symmetric forms, or of all forms -/
  symm : Bool
  /-- `(Σ_α, T_α, P_α)` -/
  L : ∀ α, NLat E (κ α)
  /-- `ι_α` -/
  lift : ∀ α, (κ α → E) →ₗ[E] Matrix ι ι E
  /-- `ϑ_α` -/
  theta : ∀ α, (κ α → E) →ₗ[E] Matrix ι ι E
  /-- a matrix of the map `F ↦ [F]_α` on `𝒮` -/
  compMat : ∀ α, Matrix (ι × ι) (κ α) E
  ε : 𝒜 → ℝ
  /-- `Z_{α,v}` -/
  Z : ∀ α, Place E → Finset (κ α → ℂ)

/-- The component `[F]_α` of a form `F ∈ 𝒮`. -/
@[expose] def Filtered.comp {𝒜 : Type} {κ : 𝒜 → Type} [∀ α, Fintype (κ α)] (C : Filtered E ι 𝒜 κ) (α : 𝒜) :
    Matrix ι ι E →ₗ[E] κ α → E where
  toFun F := F.uncurry ᵥ* C.compMat α
  map_add' F G := add_vecMul _ F.uncurry G.uncurry
  map_smul' a F := smul_vecMul a F.uncurry _

end

noncomputable instance instEncFiltered {k : ℕ} {ι : Type} [Fintype ι]
    [Enumeration ι] [Enc ι] {𝒜 : Type} [Enumeration 𝒜] [Enc 𝒜] {κ : 𝒜 → Type} [∀ α, Fintype (κ α)]
    [∀ α, DecidableEq (κ α)] [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)] : Enc (Filtered (EN k) ι 𝒜 κ) :=
  ⟨fun C => enc (C.L, C.lift, C.theta, C.compMat)⟩

/-! ## The objects of the improvement procedure (Convention 21.12) -/

namespace Descent

open Matrix NumberField
open scoped Kronecker MatrixOrder

variable (E : Type) [Field E] [NumberField E] (ι ι' υ 𝒜 : Type) (κ : 𝒜 → Type) [Fintype ι] [Fintype ι'] [Fintype υ]
  [∀ α, Fintype (κ α)]

/-- The objects of Convention 21.12, with `ψ_0` and `c_*` (Section 22.6), the number `n_Z` (21.13) and the procedure of
D.1 (d). -/
structure Calculus where
  /-- the lattice `U` -/
  U : HermitianLattice E υ
  /-- `Σ = L_{m,g}` -/
  L : NLat E ι
  /-- `Σ' = L_{j,g}` -/
  L' : NLat E ι'
  /-- the lattices `Σ_α`, the maps `ι_α` and `ϑ_α`, the numbers `ε_α` -/
  fil : Filtered E ι 𝒜 κ
  /-- `|α|` -/
  size : 𝒜 → ℕ
  /-- the numbers `ε_α` of `fil`, as rational numbers -/
  eps : 𝒜 → ℚ
  /-- the maps `R_α` -/
  R : ∀ α, Matrix (κ α) (ι × ι) E
  /-- the inclusion `Σ ⊆ Σ' ⊗ Σ'` -/
  incl : Matrix (ι' × ι') ι E
  /-- the vectors `w'_k` of `Σ'_E` with `w_k = w'_k ⊗ w'_k`, as columns, for the basis `(w_k)` of Lemma C.8 (a) -/
  half : Matrix ι' ι E
  /-- the inverse of the matrix whose columns are the `w_k` -/
  inv : Matrix ι ι E
  /-- `ι_0` -/
  lift₀ : (ι → E) →ₗ[E] Matrix ι' ι' E
  /-- `ψ_0`, the restriction of `x ⊗ y ↦ T'(x, y)` to `Σ_E` -/
  psi₀ : ι → E
  /-- a matrix of `pr_*` -/
  projMat : Matrix (ι × ι) (ι × ι) E
  /-- the flag vectors over `E` -/
  IsFlag : (ι → E) → Prop
  /-- `W_E`, from the span of the line `(∧^g W)^{⊗ m}` -/
  under : Submodule E (ι → E) → Submodule E (υ → E)
  (g j : ℕ)
  /-- `t_g` -/
  t : ℕ
  /-- `n_Z` -/
  nZ : ℕ
  /-- the factor `c_*` in (Projection) -/
  cStar : ℕ

namespace Calculus

variable {E ι ι' υ 𝒜 κ} [Fintype 𝒜] [LinearOrder 𝒜] (C : Calculus E ι ι' υ 𝒜 κ)

/-- `pr_*`. -/
@[expose] def proj : Matrix ι ι E →ₗ[E] Matrix ι ι E where
  toFun F := Matrix.ofPairs (F.uncurry ᵥ* C.projMat)
  map_add' F G := congrArg Matrix.ofPairs (add_vecMul _ F.uncurry G.uncurry)
  map_smul' a F := congrArg Matrix.ofPairs (smul_vecMul a F.uncurry _)

variable [OrderBot 𝒜]

/-- `R_α(y ⊗ y) = 0` for all `α ∈ 𝒫_j`. -/
@[expose] def Pure (y : ι → E) : Prop := ∀ α, α ≠ ⊥ → C.R α *ᵥ tensorOfTwo y y = 0

/-- `T'_ψ = T' + ι_0(ψ - ψ_0)`. -/
@[expose] def Tpsi (ψ : ι → E) : Matrix ι' ι' E := C.L'.T + C.lift₀ (ψ - C.psi₀)

/-- `Q_ψ`, the restriction of `T'_ψ ⊗ T'_ψ` to `Σ`. -/
@[expose] def Q (ψ : ι → E) : Matrix ι ι E := C.inclᵀ * (C.Tpsi ψ ⊗ₖ C.Tpsi ψ) * C.incl

/-- Proof of D.1, Step 4: the values of `F ⊗ F` at the `(w_k, w_k')`. -/
@[expose] def values (F : Matrix ι' ι' E) : Matrix ι ι E := (C.halfᵀ * F * C.half).map (· ^ 2)

end Calculus

/-- The lattice `U`, the inclusion, the flag vectors and the numbers `g`, `j`, `n_Z` are not read; `under` is a
function. -/
noncomputable instance instEncCalculus {k : ℕ} {ι ι' υ 𝒜 : Type} {κ : 𝒜 → Type}
    [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι] [Fintype ι'] [Enumeration ι'] [Enc ι'] [Fintype υ]
    [Enumeration 𝒜] [Enc 𝒜] [∀ α, Fintype (κ α)] [∀ α, DecidableEq (κ α)] [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)] :
    Enc (Calculus (EN k) ι ι' υ 𝒜 κ) :=
  ⟨fun C => enc (C.L, C.L', C.fil, C.size, C.eps, C.R, C.half, C.inv, C.lift₀, C.t, C.cStar, C.psi₀, C.projMat)⟩

end Descent

end QL
