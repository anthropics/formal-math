/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.PartFive
public import QLStatement.P01.Text.Apply.Apply
public import QLStatement.Cited.Text.Lattice.LS19
public import Mathlib.NumberTheory.NumberField.CMField

/-! TRUSTED. The algorithms of Sections 39 to 42 of paper 1, with the conventions of `QLStatement.P01.PartFive`.
Nothing is assumed; the cited algorithms of [LS19] and [Bab16] are proved.
The time of the methods that the statements take as arguments is stated in `QLStatement.P01.Side.Methods`. -/

public section

namespace QL.Five.Calls

open Alg Eight

variable [Lagrange.Program] [LS.Routines] {S : Interface} (𝒞 : Calls S)

/-- Corollary 39.8. The algorithm of Lenstra and Silverberg makes no calls. -/
@[expose] noncomputable def standard : ∀ q, Alg S (standardSig.Answer q) :=
  answeredBy (S₂ := standardSig) Eight.standard (either (either 𝒞.hull 𝒞.any)
    (answeredBy (S₁ := noInterface) (S₂ := lsSig) LS.isomorphism fun q : Empty => q.elim))

/-- Remark 39.9. -/
@[expose]
noncomputable def moduleLip : ∀ q, Alg S (moduleSig.Answer q) := answeredBy (S₂ := moduleSig) Eight.moduleLip 𝒞.standard

end QL.Five.Calls

namespace QL.Iso

open Crypto Real IntLat
open Matrix
open Five (Solves SolvesAs calls)
open Pair (ratL endStr rr act AllIn Generates OrthQ Tw AbsIrr)

variable [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] [Lagrange.Program] {r n : ℕ} (P : Prog Empty Empty)
  (C : ℕ)

/-! ## Proposition 39.3 -/

/-- The query that the data give. -/
noncomputable abbrev PairData.hullQuery (x : PairData) : Eight.HullQuery :=
  ⟨.fin x.r, x.query.S, x.query.L, x.query.N, x.query.ε⟩

/-- Proposition 39.3. The output is "failure", or `Q`, a basis of `J` and a full-rank set in `J♯`. -/
@[expose] def HullVectors : Prop := ∃ books : Books,
  ∀ x : PairData, x.Valid → x.query.L ≤ Pair.sharp x.query.S x.query.N →
    Solves (β := Option (Eight.HullOut (Fin x.r))) P books x.r x (calls.hull x.hullQuery) (T C 1 x.r) (T C 1 x.r) x.ε
      (∀ h ∈ ·, Eight.HullOk x.query.S x.query.L x.query.N h) (· ≠ none)

/-! ## Theorem 39.6 -/

/-- The Gram matrix, the endomorphism structure, generators of each `𝔮_j`, `Q`, a full-rank set in `Λ♮`, and `ε`. -/
structure AnyData where
  m : ℕ
  G : Matrix (Fin m) (Fin m) ℤ
  Ω : List (List (Matrix (Fin m) (Fin m) ℚ))
  gens : List (List (Matrix (Fin m) (Fin m) ℚ))
  Q : Matrix (Fin 4) (Fin 4) ℤ
  v : Eight.Frame (Fin m)
  ε : ℚ

instance encAnyData : Enc AnyData := ⟨fun x => enc (UnaryNumber.mk x.m, x.G, x.Ω, x.gens, x.Q, x.v, x.ε)⟩

/-- The input of the algorithm that the data give. -/
@[expose] noncomputable def AnyData.query (x : AnyData) : Eight.AnyQuery :=
  ⟨.fin x.m, ratM x.G, integerVectors _, x.Ω, x.gens.map fun l => .span ℤ {X | X ∈ l}, x.Q, x.v, x.ε⟩

/-- Theorem 39.6. -/
@[expose] def GeneratorsFromAnyBasis : Prop := ∃ books : Books,
  ∀ (x : AnyData) j₀, 1 ≤ x.m → x.gens.length = j₀ + 1 → 2 ^ j₀ ≤ 4 * x.m ^ 2 → [] ∉ x.Ω →
    let q := x.query
    let 𝔯 := rr q.Λ q.Λ (endStr q.Ω)
    Matrix.PosDef x.G → Pair.IsChain 𝔯 (q.chain.getD · ⊥) j₀ → Eight.IsRoot (Eight.discr q.S q.Λ) q.Q →
    Pair.IsFrame (Eight.eight q.S) (Eight.hull q.S q.Λ q.Λ q.Q) q.v ((96 * x.m) ^ 2) → SmallEps x.ε →
    let D := Module.finrank ℤ 𝔯
    let d := if j₀ = 0 then 0 else ⌈C * logb 2 (4 * x.m) ^ 2⌉₊
    FindsGenerators (r := x.m) P books (x.m, D, Eight.dims q.chain) x (calls.any q)
      (((D + d : ℕ) : ℝ) ^ (2 * logb 2 x.m) * ((Eight.dims q.chain).map fun μ => min D (2 * μ) + d).prod * · ^ C)
      (· ^ C) x.ε (OrthQ q.S q.Λ (endStr q.Ω) (q.chain.getD 0 ⊥))

/-! ## Corollary 39.8 and Remark 39.9 -/

/-- The action `ρ`, by rational matrices. -/
@[expose] def ratHom {A : Type} [CommRing A] {m : ℕ} (ρ : A →+* Matrix (Fin m) (Fin m) ℤ) :
    A →+* Matrix (Fin m) (Fin m) ℚ := (Int.castRingHom ℚ).mapMatrix.comp ρ

/-- `φ` is an `A`-linear isometry of `(ℤ^m, G)`, with the action `ρ`, onto `A^u` with the form `∑ Tr(x_i ȳ_i)`. -/
@[expose] def IsStandardIsometry {A : Type} [CommRing A] (bar : A ≃+* A) {m u : ℕ} (G : Matrix (Fin m) (Fin m) ℤ)
    (ρ : A →+* Matrix (Fin m) (Fin m) ℤ) (φ : (Fin m → ℤ) → Fin u → A) : Prop :=
  φ.Bijective ∧ (∀ x y, φ (x + y) = φ x + φ y) ∧ (∀ a x, φ (ρ a *ᵥ x) = a • φ x) ∧
    ∀ x y, ∑ i, Algebra.trace ℤ A (φ x i * bar (φ y i)) = x ⬝ᵥ G *ᵥ y

/-- Corollary 39.8, where `u = m / n`. The output is the matrix of the map in the given bases. -/
@[expose] def StandardIsometries [LS.Routines] : Prop := ∃ books : Books,
  ∀ q : Eight.CMQuery, 1 ≤ q.u → ∀ (A : Type) [CommRing A] (bar : A ≃+* A) (b : Module.Basis (Fin q.n) ℤ A)
    (ρ : A →+* Matrix (Fin q.m) (Fin q.m) ℤ), q.Gives bar b (ratHom ρ) →
    Eight.IsConnected A → (∃ φ : _ → Fin q.u → A, IsStandardIsometry bar q.G ρ φ) → SmallEps q.ε →
    Solves P books (q.u, q.m) (q.table, q.bar, q.G, q.mul, q.ε) ((·.map Rat.num) <$> calls.standard q) (T C q.u q.m)
      (T C 1 q.m) q.ε ⊤ fun Φ => IsStandardIsometry bar q.G ρ fun x i => ∑ k, (Φ *ᵥ x) (i, k) • b k

section
open NumberField ComplexOrder
variable (q : Eight.ModuleQuery) {K : Type} [Field K] [NumberField K] [IsCMField K]
  (b : Module.Basis (Fin q.n) ℤ (𝓞 K))

/-- The element of `K` with the coordinates `c` in the basis `b` of the ring `A` of integers. -/
noncomputable abbrev _root_.QL.Eight.ModuleQuery.elem (c : Fin q.n → ℚ) : K := ∑ l, c l • (b l : K)

/-- The generators of the module. -/
noncomputable abbrev _root_.QL.Eight.ModuleQuery.gen (t : Fin q.k) (i : Fin q.u) : K := q.elem b fun l => q.g t (i, l)

/-- The module `Λ ⊆ K^u`. -/
noncomputable abbrev _root_.QL.Eight.ModuleQuery.module : Submodule (𝓞 K) (Fin q.u → K) :=
  .span (𝓞 K) (Set.range (q.gen b))

/-- The Hermitian form `h`. -/
noncomputable abbrev _root_.QL.Eight.ModuleQuery.form (x y : Fin q.u → K) : K :=
  ∑ i, ∑ j, x i * q.H.map (q.elem b) i j * IsCMField.complexConj K (y j)

/-- The tables are those of `b`, the module has rank `u`, and `h` is positive definite. -/
structure _root_.QL.Eight.ModuleQuery.Describes : Prop where
  table : ∀ s t, b s * b t = ∑ i, q.table s i t • b i
  bar : ∀ t, IsCMField.complexConj K (b t) = ∑ i, q.bar i t • (b i : K)
  full : Submodule.span K (Set.range (q.gen b)) = ⊤
  posDef : ∀ ψ : K →+* ℂ, ((q.H.map (q.elem b)).map ψ).PosDef

end

open NumberField in
/-- Remark 39.9: the module lattice isomorphism problem for `A^u` with the form `∑ x_i ȳ_i`, where `A` is the ring of
integers of a CM field `K`. The module is given by `k` generators in `K^u` and the matrix of its Hermitian form `h`: a
submodule of `K^u` has the matrix `1`, a pseudo-Gram matrix has generators of `𝔞_1 ⊕ ⋯ ⊕ 𝔞_u` (`PseudoGenerators`). The
columns of the output are the images of the generators. -/
@[expose] def ModuleLatticeIsometries [LS.Routines] : Prop := ∃ books : Books,
  ∀ q : Eight.ModuleQuery, 1 ≤ q.u →
    ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (b : Module.Basis (Fin q.n) ℤ (𝓞 K)),
    let IsIso {u} (φ : q.module b ≃ₗ[𝓞 K] (Fin u → 𝓞 K)) : Prop :=
      ∀ x y, ∑ i, (φ x i : K) * IsCMField.complexConj K (φ y i) = q.form b x y
    q.Describes b → (∃ φ, IsIso (u := q.u) φ) → SmallEps q.ε → q.call.u = q.u ∧
      Solves P books (q.u, q.u * q.n) q (calls.moduleLip q) (T C q.u (q.u * q.n)) (T C 1 (q.u * q.n)) q.ε ⊤ fun Y =>
        ∃ φ, IsIso φ ∧ ∀ t i, (φ ⟨q.gen b t, Submodule.subset_span ⟨t, rfl⟩⟩ i : K) = q.elem b fun l => Y (i, l) t

/-! ## Theorem 40.3 -/

section
open Exchange (PiQuery IsFlag IsomPi Induces Layer FlagGroup ResidueGroup flagIsoms residueIsoms)

/-- A flag whose members are given by bases (rows). -/
@[expose] def flagOfBases {m : ℕ} (V : List (Matrix (Fin m) (Fin m) ℤ)) : List (Submodule ℤ (Fin m → ℚ)) :=
  V.map fun B => ratL (rows B)

/-- The Gram matrices, the matrices of `π` and `π'`, the number `e`, bases of the `V_i`, and `ε`. -/
structure PiData where
  (m e : ℕ)
  (G G' Z Z' : Matrix (Fin m) (Fin m) ℤ)
  V : List (Matrix (Fin m) (Fin m) ℤ)
  ε : ℚ

instance encPiData : Enc PiData := ⟨fun x => enc (UnaryNumber.mk x.m, x.e, x.G, x.G', x.Z, x.Z', x.V, x.ε)⟩

/-- The input of the algorithm that the data give. -/
@[expose] def PiData.query (x : PiData) : PiQuery :=
  ⟨x.m, ratM x.G, integerVectors _, ratM x.Z, ratM x.G', integerVectors _, ratM x.Z', x.e, flagOfBases x.V, x.ε⟩

/-- Theorem 40.3 (a) and (c), first sentences. -/
@[expose] def TwoGroups : Prop :=
  ∀ q : PiQuery, q.Valid → IsTwoGroup (FlagGroup q.S q.Λ q.π q.flag) ∧ IsTwoGroup (ResidueGroup q.S q.Λ q.π)

/-- The output is a member `φ` of `Φ` or "none", and elements of `H`; with probability at least `1 - ε`, "none" is
returned only if `Φ` is empty, and `H` is generated. -/
abbrev FindsOne (books : Books) {α : Type} [Enc α] (x : α) (q : PiQuery) (t : Alg Five.circuitSig (Exchange.One q.m))
    (W : ℝ) (Φ : Set (Matrix (Fin q.m) (Fin q.m) ℚ)) (H : Set (GL (Fin q.m) ℚ)) : Prop :=
  Solves P books (q.D, q.m, q.u, q.e) x t (fun β => T C 1 q.m β + W * T C 0 q.m β) (T C 1 q.m) q.ε
    (fun o => (∀ φ ∈ o.1, φ ∈ Φ) ∧ AllIn o.2 H) fun o => (o.1 = none → Φ = ∅) ∧ Generates o.2 H

/-- Theorem 40.3 (a), the algorithm; that the group is a `2`-group stands in `P01.Theorem_40_3a`. -/
@[expose] def FlagIsometries : Prop := ∃ books : Books,
  ∀ (x : PiData) (V' : List (Matrix (Fin x.m) (Fin x.m) ℤ)),
    let q := x.query
    q.Valid → IsFlag q.Λ' q.π' (flagOfBases V') →
    FindsOne P C books (x.G, x.G', x.Z, x.Z', x.e, x.V, x.ε, V') q (calls.reduction ⟨q, flagOfBases V'⟩) q.W
      (flagIsoms q.S q.π q.S' q.π' q.Λ q.Λ' q.flag (flagOfBases V')) (FlagGroup q.S q.Λ q.π q.flag)

/-- Theorem 40.3 (b). The output consists of the `φ_i` and the `α_j`. -/
@[expose] def AllPiIsometries [Exchange.Numbering] : Prop := ∃ books : Books,
  ∀ x : PiData,
    let q := x.query
    q.Valid →
    let isom : Set (Matrix (Fin q.m) (Fin q.m) ℚ) := IsomPi q.S q.Λ q.π q.S' q.Λ' q.π'
    let H : Set (GL (Fin q.m) ℚ) := FlagGroup q.S q.Λ q.π q.flag
    SolvesAs P books (q.D, q.m, q.u, q.e) (x.G, x.G', x.Z, x.Z', x.e, x.V, x.ε)
      ((Exchange.isometries q).subst (.either calls.hull calls.any)) Exchange.unmark
      (fun β => T C 1 q.m β + (2 ^ (q.u * (q.u + 1) / 2) : ℕ) * q.W * T C 0 q.m β) (T C 1 q.m) q.ε
      (fun y => (∀ φ ∈ y.1, φ ∈ isom) ∧ (y.1.Pairwise fun φ φ' => q.flag.map (act φ) ≠ q.flag.map (act φ')) ∧
        AllIn y.2 H)
      fun y => Generates y.2 H ∧ Cosets isom H y.1

/-- Theorem 40.3 (c), the algorithm. The isomorphism `θ` is given by a matrix `Θ` that induces it. That the group is a
finite `2`-group is `TwoGroups`. -/
@[expose] def ResidueIsometries : Prop := ∃ books : Books,
  ∀ (x : PiData) (Θ : Matrix (Fin x.m) (Fin x.m) ℤ),
    let q := x.query
    q.Valid → ∀ θ : Layer q.Λ (act q.π q.Λ) ≃+ Layer q.Λ' (act q.π' q.Λ'), Induces (ratM Θ) θ →
    FindsOne P C books (x.G, x.G', x.Z, x.Z', x.e, x.V, x.ε, Θ) q (calls.residue ⟨q, ratM Θ⟩)
      ((q.D : ℝ) ^ logb 2 (q.m ^ 2 * q.e))
      (residueIsoms q.S q.π q.S' q.π' q.Λ q.Λ' θ) (ResidueGroup q.S q.Λ q.π)

end

/-! ## Theorem 41.3 and Remark 41.7. `X` is `ℤ^n` with the Gram matrix `G`, the rows of `B` are a basis of `L ⊆ X_ℚ` -/

/-- `P(L, X)` -/
abbrev tw (G : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin n) (Fin n) ℚ) : Subgroup (GL (Fin n) ℚ) :=
  Tw (ratM G) (rows B) (integerVectors _)

/-- `X` is integral, and `X♯ ⊆ L`. -/
@[expose] def IsOver (G : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  Matrix.PosDef G ∧ Pair.dualLat G ≤ rows B

/-- Theorem 41.3 (a). -/
@[expose] def TwGenerators : Prop := ∃ books : Books,
  ∀ (q : Pair.FormQuery) (B : Matrix (Fin q.m) (Fin q.m) ℚ), 2 ≤ q.m → IsOver q.G B → SmallEps q.ε →
    FindsGenerators P books q.m (q, B) (calls.tw ⟨q, rows B⟩) (T C q.m q.m) (T C 1 q.m) q.ε (tw q.G B)

section
variable [∀ n, (Pair.elementsTask n).Method] [∀ n, (Pair.elementsUpToTask n).Method]
  [∀ n, (Pair.classBasisTask n).Method] [∀ n, (Pair.spanningTask n).Method]

/-- Part (b) of Theorem 41.3. -/
@[expose] def TwIsometries : Prop := ∃ books : Books,
  ∀ (x : Pair.FormQuery) (G' : Matrix (Fin x.m) (Fin x.m) ℤ) (B B' : Matrix (Fin x.m) (Fin x.m) ℚ), 2 ≤ x.m →
    IsOver x.G B → IsOver G' B' → SmallEps x.ε → AbsIrr (tw x.G B) →
    let q : Pair.IsomQuery := ⟨⟨x, rows B⟩, G', rows B'⟩
    ListsAll P books x.m (x, B, G', B') (calls.twIsoms q) (T C x.m x.m) (T C 1 x.m) x.ε {g | q.Wanted g}

/-- Remark 41.7: `φ` and `φ'` map `L_l` isometrically onto `X₁` and `X₂`, and `𝖩` to `𝖩₁` and `𝖩₂`. -/
@[expose] def ComplexIsometries : Prop := ∃ books : Books,
  ∀ l (x : Pair.ComplexQuery), 2 ≤ l → SmallEps x.ε → ∀ φ φ' : Matrix (Fin x.m) (BW.Idx l) ℚ,
    Pair.IsIsometry (BW.form l) (BW.lat l) (ratM x.G) (integerVectors _) φ → x.J * φ = φ * BW.J l →
    Pair.IsIsometry (BW.form l) (BW.lat l) (ratM x.G') (integerVectors _) φ' → x.J' * φ' = φ' * BW.J l →
    ListsAll P books x.m x ((Pair.complexIsoms x).subst calls.twIsoms) (T C x.m x.m) (T C 1 x.m) x.ε
        {g | x.call.Wanted g} ∧
      ∀ g, Pair.IsIsometry (ratM x.G) (integerVectors _) (ratM x.G') (integerVectors _) g →
        g * x.J = x.J' * g → x.call.Wanted g

end

/-! ## Remarks 42.2 and 42.3, Corollary 42.4 -/

/-- Remark 42.2: `U` is computed from `G₁ = Uᵀ G₂ U`, `G₂`, `c ≥ 3` and a matrix `R ≡ U` modulo `c`, within the bounds
of Theorem 31.1 for the rank `2m`. -/
@[expose] def FromResidue : Prop := ∃ books : Books,
  ∀ (q : Pair.ResidueQuery) (U : Matrix (Fin q.m) (Fin q.m) ℤ), 1 ≤ q.m → Matrix.PosDef q.G₁ → Matrix.PosDef q.G₂ →
    IsIsometry (ratM q.G₁) (ratM q.G₂) U → 3 ≤ q.c → (∀ i j, U i j ≡ q.R i j [ZMOD q.c]) → SmallEps q.ε →
    Solves P books q.m q (calls.recover q) (T C (2 * q.m) (2 * q.m)) (T C 1 (2 * q.m)) q.ε ⊤ (· = ratM U)

/-- Remark 42.3. `(L₀ + 2L)/2L ⊆ W` says that `L₀` lies in the preimage of `W`. -/
@[expose] def SummandsInImage : Prop := ∃ books : Books,
  ∀ q : Pair.ImageQuery, 1 ≤ q.m → 1 ≤ q.k → q.G.PosDef → SmallEps q.ε → LinearIndependent (ZMod 2) q.w →
    FindsSummands q.G P books (q.k, q.m) q (calls.image q) (T C q.k q.m) (T C 1 q.m) q.ε q.call.N

/-- Corollary 42.4, for every `g` such that `√g` is at least the Gram-Schmidt norm of the standard basis. -/
@[expose] def DecomposesShort : Prop := ∃ books : Books,
  ∀ (q : Pair.FormQuery) (g : ℚ), 1 ≤ q.m → Matrix.PosDef q.G → SmallEps q.ε →
    Pair.IsFrame (ratM q.G) (integerVectors _) (fun i => Pi.single i 1) g →
    Solves P books (q.m, Nat.log 2 ⌊Pair.gsNormSq (ratM q.G) fun i => Pi.single i 1⌋.toNat) (q.G, q.ε) (calls.short q)
      (((q.m : ℝ) ^ 2 + 1) ^ (logb 2 g + C) * · ^ C) (· ^ C) q.ε (·.Ok (ratM q.G))
      fun U => U.Good (ratM q.G) ∧ U.Signed (ratM q.G)

end QL.Iso

/-! ## Corollary 42.6 (a) -/

namespace QL.Iso

open Crypto Real IntLat
open Matrix

variable {n : ℕ} (P : Prog Empty Empty) (C : ℕ)

/-- `S` is the Gram matrix of a basis (the rows of `B`) of `C + qℤ^n`. -/
@[expose] def IsConstructionA {q : ℕ} (S : Matrix (Fin n) (Fin n) ℚ) (C : Codes.Code q n) : Prop :=
  ∃ B : Matrix (Fin n) (Fin n) ℤ, rows B = Codes.preimage C ∧ S = ratM (B * Bᵀ)

/-- The same for some code `C` with trivial hull. -/
@[expose] def IsCodeLattice (q : ℕ) (S : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∃ C : Codes.Code q n, Codes.hull C = ⊥ ∧ IsConstructionA S C

variable [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] [Lagrange.Program]

/-- Corollary 42.6 (a). The output is an isometry or «none». -/
@[expose] def CodeIsometry [Bab16.Methods] : Prop := ∃ books : Books,
  ∀ x : Codes.LipQuery, 1 ≤ x.m → 2 ≤ x.q → IsCodeLattice x.q x.G → x.G'.PosDef → SmallEps x.ε →
    let isom := Pair.IsIsometry x.G (integerVectors _) x.G' (integerVectors _)
    Five.Solves P books x.m (x.q, x.G, x.G', x.ε) (Five.calls.lip x)
      (fun β => T C x.m x.m β + 2 ^ logb 2 (2 * x.m) ^ C * β ^ C)
      (T C 1 x.m) x.ε (∀ φ ∈ ·, isom φ) (· = none → ∀ φ, ¬isom φ)

end QL.Iso
