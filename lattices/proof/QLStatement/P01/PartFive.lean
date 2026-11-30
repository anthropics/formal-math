/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Forms.Exchange
public import QLStatement.P01.Text.Apply.ExchangeCalls
public import QLStatement.P01.Text.Apply.Twostep

/-! TRUSTED. The main results of Part 5 of paper 1 (Theorems 31.1, 31.2, 31.4, 31.5, 31.7), and notions for
Section 41. Nothing is assumed.

A lattice `L` with a basis is `ℤ^r` with the rational Gram matrix `S`; maps are matrices that act on columns. A program
is given its input as a string in `κ` machine words, `β = 64 κ`, and writes its output as a string. The time of the
methods that the statements take as arguments is stated in `QLStatement.P01.Side.Methods`. The Table 31.2 compares
statements of Parts 1, 4 and 5 and asserts nothing further. -/

public section

namespace QL.Pair

open Matrix
open scoped Pointwise

/-! ## Two-step groups `P(L, X)` -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Definition 41.1: the elements of `G` span `End V`, and `V ≠ 0`. -/
structure AbsIrr (G : Subgroup (GL ι ℚ)) : Prop where
  pos : Nonempty ι
  span : Submodule.span ℚ (Units.val '' (G : Set (GL ι ℚ))) = ⊤

/-- An extraspecial `p`-group: a finite `p`-group whose center has order `p` and whose quotient by the center is
elementary abelian and not trivial. -/
structure IsExtraspecial (p : ℕ) (G : Type) [Group G] : Prop where
  finite : Finite G
  isPGroup : IsPGroup p G
  card_center : Nat.card (Subgroup.center G) = p
  center_ne : Subgroup.center G ≠ ⊤
  commutator_le : commutator G ≤ Subgroup.center G
  pow_mem : ∀ g : G, g ^ p ∈ Subgroup.center G

/-- Proposition 41.2 (a). -/
structure TwRing (S : Matrix ι ι ℚ) (L X : Submodule ℤ (ι → ℚ)) : Prop where
  /-- `2𝔫 ⊆ 𝔮`, `𝔮𝔮 ⊆ 𝔮` and `𝔮³ ⊆ 2𝔫` -/
  nil : IsNil (nn L X) (qq L X) 3
  /-- `P = O(L; 𝔮)` for `Ω = ∅` -/
  mem {h : GL ι ℚ} : h ∈ Tw S L X ↔ IsIsometry S L S L h.val ∧ h.val - 1 ∈ qq L X
  finite : Finite (Tw S L X)
  isPGroup : IsPGroup 2 (Tw S L X)
  act_eq {h : GL ι ℚ} : h ∈ Tw S L X → act h.val X = X

/-- Proposition 41.2 (b). -/
structure TwOrder (S : Matrix ι ι ℚ) (L X : Submodule ℤ (ι → ℚ)) : Prop where
  extraspecial : IsExtraspecial 2 (Tw S L X)
  card : Nat.card (Tw S L X) = 2 * Fintype.card ι ^ 2
  neg_one_mem : -1 ∈ Tw S L X
  mem_center {z : Tw S L X} : z ∈ Subgroup.center (Tw S L X) ↔ z.1 = 1 ∨ z.1 = -1
  eq_or {z : GL ι ℚ} : z ∈ Tw S L X → act (z.val - 1) L ≤ (2 : ℤ) • L →
    act (z.val - 1) X ≤ (2 : ℤ) • X → z = 1 ∨ z = -1

end

end QL.Pair

/-! ### Barnes-Wall lattices. An element of `𝖱 = ℤ[√2]` is `re + im √2` -/

namespace QL.BW

open Matrix Pair
open scoped Pointwise

/-- Lemma 41.5 (a). -/
structure Parts (l : ℕ) : Prop where
  /-- `M = L_l ⊕ √2 L'_l` -/
  mem {y} : y ∈ balanced l ↔ (fun u => ((y u).re : ℚ)) ∈ lat l ∧ (fun u => ((y u).im : ℚ)) ∈ lat' l
  two_smul_le : (2 : ℤ) • lat' l ≤ lat l
  le : lat l ≤ lat' l
  index : 1 ≤ l → (lat l).toAddSubgroup.relIndex (lat' l).toAddSubgroup = 2 ^ (2 ^ l / 2)

/-- Lemma 41.5 (b). -/
structure Acts (l : ℕ) : Prop where
  sub_one {e} : e ∈ pauli l → act (e.val - 1) (lat' l) ≤ lat l ∧ act (e.val - 1) (lat l) ≤ (2 : ℤ) • lat' l
  one_add : 1 ≤ l → act (1 + J l) (lat l) = (2 : ℤ) • lat' l

/-- Corollary 41.6. -/
structure Group (l : ℕ) : Prop where
  eq : Tw (form l) (lat' l) (lat l) = pauli l
  irr : AbsIrr (Tw (form l) (lat' l) (lat l))
  half : lat' l = act ((1 / 2 : ℚ) • (1 + J l)) (lat l)
  sharp_le : sharp (form l) (lat l) ≤ lat' l
  even : Even l → lat' l = sharp (form l) (lat l) ∧ Osh (form l) (lat l) = pauli l ∧
    (form l).bilin.IsIndecomposable (lat l)

end QL.BW

namespace QL.Iso

open Crypto Real IntLat
open Matrix
open Five (Solves SolvesAs calls)
open Pair (ratL endStr IsFrame SummandsOk SummandsAll AllIn Generates IsNil OrthQ Osh AbsIrr)

variable {r : ℕ} (S : Matrix (Fin r) (Fin r) ℚ)

/-! ## Lattices -/

/-- The sublattice that the rows of `B` span. -/
@[expose] def rows {n : ℕ} {V : Type} [AddCommGroup V] (B : Fin n → V) : Submodule ℤ V := .span ℤ (Set.range B)

export Sharp (rankTwo)

/-- `g` is an isometry of `(ℤ^r, S)` onto `(ℤ^r, S')`. -/
@[expose] def IsIsometry (S' : Matrix (Fin r) (Fin r) ℚ) (g : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  IsUnit g ∧ (ratM g)ᵀ * S' * ratM g = S

/-- `H` is a finite `2`-group. -/
@[expose]
def IsTwoGroup (H : Set (GL (Fin r) ℚ)) : Prop := ∃ K : Subgroup (GL (Fin r) ℚ), H = K ∧ Finite K ∧ IsPGroup 2 K

/-- Every element of `Φ` is `φ_i α` for exactly one `i` and one `α ∈ H`. -/
@[expose] def Cosets {ι ι' : Type} [Fintype ι] [DecidableEq ι] (Φ : Set (Matrix ι' ι ℚ)) (H : Set (GL ι ℚ))
    (φ : List (Matrix ι' ι ℚ)) : Prop := ∀ g ∈ Φ, ∃! p : Fin φ.length × H, g = φ[p.1] * p.2.1.1

variable [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] [Lagrange.Program] (P : Prog Empty Empty) (C : ℕ)

section
variable (books : Books) {K α : Type} [Enc K] [Enc α] (key : K) (x : α)

/-- The output is a list of elements of `H`; with probability at least `1 - ε` they generate `H`. -/
abbrev FindsGenerators (t : Alg Five.circuitSig (List (Matrix (Fin r) (Fin r) ℚ))) (N s : ℕ → ℝ) (ε : ℚ)
    (H : Set (GL (Fin r) ℚ)) : Prop := Solves P books key x t N s ε (AllIn · H) (Generates · H)

/-- The output is a list of sublattices of `ℤ^r`, each written by a basis. They are pairwise orthogonal summands of
`L` that lie in `M`; with probability at least `1 - ε` they are all the indecomposable ones. -/
abbrev FindsSummands (t : Alg Five.circuitSig (List (Submodule ℤ (Fin r → ℚ)))) (N s : ℕ → ℝ) (ε : ℚ)
    (M : Submodule ℤ (Fin r → ℚ)) : Prop :=
  Solves P books key x (List.map Sharp.toInt <$> t) N s ε (fun l => SummandsOk S (integerVectors _) M (l.map ratL))
    fun l => SummandsAll S (integerVectors _) M (l.map ratL)

/-- The output lists elements of `Φ`; with probability at least `1 - ε` it lists all of them. -/
abbrev ListsAll (t : Alg Five.circuitSig (List (Matrix (Fin r) (Fin r) ℚ))) (N s : ℕ → ℝ) (ε : ℚ)
    (Φ : Set (Matrix (Fin r) (Fin r) ℚ)) : Prop :=
  Solves P books key x t N s ε ({g | g ∈ ·} ⊆ Φ) ({g | g ∈ ·} = Φ)

end

/-- Theorem 31.1; decomposition. -/
@[expose] def Decomposes : Prop := ∃ books : Books,
  ∀ q : Pair.GramQuery, 1 ≤ q.m → q.G.PosDef → SmallEps q.ε →
    Solves P books q.m (q.G, q.ε) (calls.decompose q) (T C q.m q.m) (T C 1 q.m) q.ε (·.Ok q.G)
      fun U => U.Good q.G ∧ U.Signed q.G

/-! ## Theorem 31.2 -/

/-- The Gram matrix of a basis of `L`, a basis of `N` (rows), `ε`. -/
structure PairData where
  r : ℕ
  S : Matrix (Fin r) (Fin r) ℚ
  B : Matrix (Fin r) (Fin r) ℤ
  ε : ℚ

/-- Full-rank sets in `L` and in `N♯` (rows). -/
structure FrameData extends PairData where
  V : Matrix (Fin r) (Fin r) ℤ
  V' : Matrix (Fin r) (Fin r) ℚ

instance encPairData : Enc PairData := ⟨fun x => enc (UnaryNumber.mk x.r, x.S, x.B, x.ε)⟩
instance encFrameData : Enc FrameData := ⟨fun x => enc (x.toPairData, x.V, x.V')⟩

/-- What the program is given; the rank is read off. -/
abbrev PairData.input (x : PairData) := (x.S, x.B, x.ε)

@[inherit_doc PairData.input] abbrev FrameData.input (x : FrameData) := (x.S, x.B, x.V, x.V', x.ε)

/-- The pair that the data give. -/
@[expose] noncomputable def PairData.query (x : PairData) : Pair.PairQuery :=
  ⟨x.r, x.S, integerVectors _, ratL (rows x.B), x.ε⟩

/-- With the full-rank sets and the given bases. -/
@[expose] noncomputable def FrameData.query (x : FrameData) : Pair.FrameQuery :=
  ⟨x.toPairData.query, ratM x.V, x.V', (1 : Matrix (Fin x.r) (Fin x.r) ℚ), ratM x.B⟩

/-- The hypotheses. -/
@[expose] def PairData.Valid (x : PairData) : Prop := 1 ≤ x.r ∧ x.S.PosDef ∧ x.B.det ≠ 0 ∧ SmallEps x.ε

/-- The hypotheses; the squares of the Gram-Schmidt norms are at most `R₁sq` and `R₂sq`. -/
structure FrameData.Valid (x : FrameData) (R₁sq R₂sq : ℚ) : Prop where
  pair : x.toPairData.Valid
  frame : IsFrame x.S (integerVectors _) (ratM x.V) R₁sq
  frame' : IsFrame x.S (Pair.sharp x.S x.query.N) x.V' R₂sq

/-- Theorem 31.2 (a). -/
@[expose] def SummandsFromFrames : Prop := ∃ books : Books,
  ∀ (x : FrameData) (R₁sq R₂sq : ℚ), x.Valid R₁sq R₂sq →
    let k := max 1 (rankTwo x.B)
    let R := max 1 √(R₁sq * R₂sq : ℚ)
    FindsSummands x.S P books (x.r, k, Adjoint.lam x.r x.query.RSq, Adjoint.kap x.query.RSq) x.input
      (calls.frames x.query)
      (min ((x.r : ℝ) ^ 2 + 1) (C * (k * x.r + √(k * x.r) * logb 2 (4 * x.r * R))) ^ (logb 2 R + C) * · ^ C) (· ^ C)
      x.ε x.query.N

/-- Theorem 31.2 (b). -/
@[expose] def Summands : Prop := ∃ books : Books,
  ∀ x : PairData, x.Valid → FindsSummands x.S P books (x.r, rankTwo x.B) x.input (calls.summands x.query)
    (T C (max 1 (rankTwo x.B)) x.r) (T C 1 x.r) x.ε x.query.N

/-! ## Theorem 31.4 -/

/-- In addition the sets `Ω_i` of the endomorphism structure, and generators of `𝔮`. -/
structure GroupData extends FrameData where
  Ω : List (List (Matrix (Fin r) (Fin r) ℚ))
  gens : List (Matrix (Fin r) (Fin r) ℚ)

instance encGroupData : Enc GroupData := ⟨fun x => enc (x.toFrameData, x.Ω, x.gens)⟩

@[inherit_doc PairData.input] abbrev GroupData.input (x : GroupData) := (x.S, x.B, x.V, x.V', x.ε, x.Ω, x.gens)

/-- The input of the algorithm that the data give. -/
@[expose] noncomputable def GroupData.query (x : GroupData) : Pair.GroupQuery :=
  ⟨x.toFrameData.query, x.Ω, .span ℤ {X | X ∈ x.gens}⟩

/-- Theorem 31.4. -/
@[expose] def Generators : Prop := ∃ books : Books,
  ∀ (x : GroupData) (R₁sq R₂sq : ℚ) (f : ℕ), x.Valid R₁sq R₂sq → [] ∉ x.Ω →
    let q := x.query
    IsNil q.ring q.q f →
    let R := max 1 √(R₁sq * R₂sq : ℚ)
    let D := Module.finrank ℤ q.ring
    FindsGenerators P books (Adjoint.sz x.r D (.replicate (Nat.clog 2 (Pair.nilIndex q.ring q.q)) D) q.RSq) x.input
      (calls.groups q)
      (((if f = 1 then D + 1 else D + ⌈C * logb 2 (4 * x.r * R) ^ 2⌉₊ : ℕ) : ℝ) ^ (logb 2 (R * f) + C) * · ^ C) (· ^ C)
      x.ε (OrthQ q.S q.L (endStr q.Ω) q.q)

/-- Theorem 31.5. The lattices are modules over `ℤ[x]/(x^n + 1)`, `n = 2^a` (the paper's `e`). The output consists of
the `φ_i` and the `α_j`. -/
@[expose] def ModuleIsometries [Exchange.Numbering] : Prop := ∃ books : Books,
  ∀ (u a : ℕ) (q : Exchange.OrdersQuery), 1 ≤ u → q.m = u * 2 ^ a → Matrix.PosDef q.G → Matrix.PosDef q.G' →
    q.Z ^ 2 ^ a = -1 → q.Z' ^ 2 ^ a = -1 → SmallEps q.ε →
    let m := q.m
    let isom := Exchange.IsomPi (ratM q.G) (integerVectors _) (ratM q.Z) (ratM q.G') (integerVectors _) (ratM q.Z')
    let aut := Exchange.IsomPi (ratM q.G) (integerVectors _) (ratM q.Z) (ratM q.G) (integerVectors _) (ratM q.Z)
    SolvesAs P books (m, u) (q.G, q.G', q.Z, q.Z', q.ε)
      ((Exchange.orders q).subst (.either calls.hull calls.any)) Exchange.unmark
      (fun β => T C 1 m β +
        (2 ^ (u * (u + 1) / 2) : ℕ) * (u : ℝ) ^ (3 * logb 2 m) * (m : ℝ) ^ (5 / 2 * logb 2 m) * T C 0 m β)
      (T C 1 m) q.ε (fun y => (∀ φ ∈ y.1, φ ∈ isom) ∧ ∀ α ∈ y.2, α ∈ aut)
      fun y => ∃ H, Generates y.2 H ∧ IsTwoGroup H ∧ Cosets isom H y.1

/-! ## Theorem 31.7 -/

/-- `O♯(X)` for `X = ℤ^r` with the Gram matrix `G`. -/
abbrev osh (G : Matrix (Fin r) (Fin r) ℤ) : Subgroup (GL (Fin r) ℚ) := Osh (ratM G) (integerVectors _)

/-- Theorem 31.7 (a), the group: `O♯(X) ⊆ O(X)` is a `2`-group, and `φ O♯(X) φ⁻¹ = O♯(X')` for every isometry
`φ : X → X'`; for `X' = X` this says that it is normal in `O(X)`. -/
@[expose] def OshIsNormal : Prop :=
  ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℤ), 1 ≤ n → Matrix.PosDef G →
    (∀ h ∈ osh G, ∃ g, IsIsometry (ratM G) (ratM G) g ∧ ratM g = h.1) ∧ IsTwoGroup (osh G : Set (GL (Fin n) ℚ)) ∧
      ∀ G' φ, IsIsometry (ratM G) (ratM G') φ →
        (fun h : GL _ ℚ => ratM φ * h.1) '' osh G = (fun h : GL _ ℚ => h.1 * ratM φ) '' osh G'

/-- Theorem 31.7 (a), the algorithm. -/
@[expose] def OshGenerators : Prop := ∃ books : Books,
  ∀ q : Pair.FormQuery, 2 ≤ q.m → Matrix.PosDef q.G → SmallEps q.ε →
    FindsGenerators P books q.m (q.G, q.ε) (calls.osh q) (T C q.m q.m) (T C 1 q.m) q.ε (osh q.G)

variable [∀ n, (Pair.elementsTask n).Method] [∀ n, (Pair.elementsUpToTask n).Method]
  [∀ n, (Pair.classBasisTask n).Method] [∀ n, (Pair.spanningTask n).Method] in
/-- Part (b) of Theorem 31.7. If the rank of `X'` is not that of `X`, there is no isometry, and the list is empty. -/
@[expose] def AllIsometries : Prop := ∃ books : Books,
  ∀ q : Pair.TwoQuery, 2 ≤ q.m → Matrix.PosDef q.G → q.G'.PosDef → SmallEps q.ε → AbsIrr (osh q.G) →
    ListsAll P books q.m (q.G, q.G', q.ε) (calls.oshIsoms q) (T C q.m q.m) (T C 1 q.m) q.ε {g | q.Wanted g}

/-- `G` is a multiple of the Gram matrix of a basis `(b_i)` of `M ∩ ℚ^n` (`s = 1`) or of `{x | √2 x ∈ M}` (`s = √2`). -/
@[expose] def IsBarnesWall (l : ℕ) (G : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∃ (s : ℤ√2) (b : Fin r → (Fin l → Fin 2) → ℤ) (c : ℚ), (s = 1 ∨ s = .sqrtd) ∧ LinearIndependent ℤ b ∧
    (∀ x, x ∈ rows b ↔ (fun u => s * x u) ∈ BW.balanced l) ∧ 0 < c ∧ ∀ i j, G i j = c * (b i ⬝ᵥ b j : ℤ)

/-- Part (c) of Theorem 31.7; `X♯/X` is `ℤ^n/G ℤ^n`. -/
@[expose] def BarnesWallSpans : Prop :=
  ∀ j, 1 ≤ j → ∀ G : Matrix (Fin (4 ^ j)) (Fin (4 ^ j)) ℤ, IsBarnesWall (2 * j) G →
    Nonempty (((Fin (4 ^ j) → ℤ) ⧸ rows G) ≃+ (Fin (4 ^ j / 2) → ZMod 2)) → AbsIrr (osh G)

end QL.Iso
