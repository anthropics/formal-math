/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Applications
public import QLStatement.P01.Text.Apply.Conjectures
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-! TRUSTED. SECTION 31.4: Conjectures 7.2 and 7.3 of [DvW22], read as statements
on quantum algorithms and on inputs of polynomial bit length, with the conventions of `QLStatement.P01.PartFive`.
Nothing is assumed. A quadratic form is a positive definite rational matrix. -/

public section

namespace QL.Iso

open Crypto Real Filter Asymptotics IntLat
open Matrix
open scoped MatrixOrder

/-! ## Invariants of quadratic forms ([DvW22, Sections 2.2, 7.1, 7.2]) -/

section
variable {r : ℕ} (S S' : Matrix (Fin r) (Fin r) ℚ)

/-- The gap of the lattice with the Gram matrix `S`; the columns of `√S` are a basis. -/
@[expose] noncomputable def formGap : ℝ :=
  Codes.gap (spannedLattice fun j =>
    (WithLp.toLp 2 ((CFC.sqrt (S.map (↑) : Matrix _ _ ℝ)).col j) : EuclideanSpace ℝ _))

/-- `S ∈ [S']` -/
@[expose] def Isometric : Prop := ∃ U, IsIsometry S S' U

/-- `[S]_R = [S']_R` for a subring `R` of a field `K`. -/
@[expose] def EquivalentOver (R K : Type) [CommRing R] [Field K] [Algebra R K] : Prop :=
  ∃ U : Matrix (Fin r) (Fin r) R, IsUnit U ∧ (U.map (algebraMap R K))ᵀ * S'.map (↑) * U.map (algebraMap R K) = S.map (↑)

/-- The genus of [DvW22, Section 2.2]: the classes over `ℚ` and over `ℤ_p` for all primes `p`. -/
@[expose] def SameGenus : Prop := EquivalentOver S S' ℚ ℚ ∧ ∀ (p : ℕ) [Fact p.Prime], EquivalentOver S S' ℤ_[p] ℚ_[p]

/-- `ari S = ari S'`. The entries of `S` generate `gcd(S) ℤ`, and the `xᵀ S x` generate `par(S) gcd(S) ℤ`. -/
structure SameInvariants : Prop where
  det : S.det = S'.det
  gcd : Submodule.span ℤ (Set.range S.uncurry) = .span ℤ (Set.range S'.uncurry)
  parity : Submodule.span ℤ (Set.range fun x => quad S (ratV x)) =
    .span ℤ (Set.range fun x => quad S' (ratV x))
  genus : SameGenus S S'

end

/-- Section 31.4: "the same arithmetic invariants in the sense of that paper, that is, in the same genus". -/
@[expose] def InvariantsAreGenus : Prop :=
  ∀ r (S S' : Matrix (Fin r) (Fin r) ℚ), S.PosDef → S'.PosDef → (SameInvariants S S' ↔ SameGenus S S')

/-! ## The two problems. The forms that define the problem stand at the beginning of the input -/

section
variable {r : ℕ} (P : Prog Empty Empty) (κ : ℕ)

/-- [DvW22, Definition 2.2]: `P` solves wc-sLIP^Q, on inputs of `κ` words, with probability at least `2/3` and within
`t` steps and qubits. -/
@[expose] def Searches (Q : Matrix (Fin r) (Fin r) ℚ) (t : ℝ) : Prop :=
  ∀ Q' input, Isometric Q' Q → Gives κ input (Q, Q') →
    ∃ m, Within P [κ] input t t fun p : (BitVec m → Prop) → ℝ => 2 / 3 ≤ p fun y => ∃ U, IsIsometry Q' Q U ∧ Says y U

/-- [DvW22, Definition 2.3]: `P` solves wc-ΔLIP^(Q 0, Q 1) in the same sense: it says whether `b = 0`, for each
of the two values of `b` (there `b` is a uniform random bit). -/
@[expose] def Distinguishes (Q : Fin 2 → Matrix (Fin r) (Fin r) ℚ) (t : ℝ) : Prop :=
  ∀ Q' input (b : Fin 2), Isometric Q' (Q b) → Gives κ input (Q, Q') →
    ∃ m, Within P [κ] input t t fun p : (BitVec m → Prop) → ℝ => 2 / 3 ≤ p (Says · (decide (b = 0)))

end

/-! ## The conjectures and the lower bounds. The member `i` of a family has rank `n i` -/

section
variable (R : Subring ℚ) (n : ℕ → ℕ)

/-- A family of forms with entries in `R`, of polynomial bit length and polynomial gap. -/
structure IsFamily (Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ) : Prop where
  mono : StrictMono n
  posDef : ∀ i, (Q i).PosDef
  mem : ∀ i j k, Q i j k ∈ R
  short : ∃ a, ∀ᶠ i in atTop, leafCount (Q i) ≤ n i ^ a
  gap : ∃ a : ℕ, ∀ᶠ i in atTop, formGap (Q i) ≤ n i ^ a

/-- For some `a`, no program solves wc-sLIP for almost all members within `2^(f n)` steps on all inputs of at most
`n^a` words. -/
@[expose] def SearchHard (Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ) (f : ℕ → ℝ) : Prop :=
  ∃ a, ∀ P, ¬∀ᶠ i in atTop, ∀ κ ≤ n i ^ a, Searches P κ (Q i) (2 ^ f (n i))

/-- The same for wc-ΔLIP. -/
@[expose] def DistinguishHard (Q : ∀ i, Fin 2 → Matrix (Fin (n i)) (Fin (n i)) ℚ) (f : ℕ → ℝ) : Prop :=
  ∃ a, ∀ P, ¬∀ᶠ i in atTop, ∀ κ ≤ n i ^ a, Distinguishes P κ (Q i) (2 ^ f (n i))

/-- `f(n) = Θ(n)` -/
@[expose] def IsLinear (f : ℕ → ℝ) : Prop := 0 ≤ f ∧ f =Θ[atTop] fun n => (n : ℝ)

/-- [DvW22, Conjecture 7.2], for forms with entries in `R` (there `ℤ`). -/
@[expose] def Conjecture72 : Prop :=
  ∀ n (Q : ∀ i, Fin 2 → Matrix (Fin (n i)) (Fin (n i)) ℚ), (∀ b, IsFamily R n (Q · b)) →
    (∀ i, SameInvariants (Q i 0) (Q i 1)) → ∃ f, IsLinear f ∧ DistinguishHard n Q f

/-- [DvW22, Conjecture 7.3], for forms with entries in `R`. -/
@[expose] def Conjecture73 : Prop := ∀ n Q, IsFamily R n Q → ∃ f, IsLinear f ∧ SearchHard n Q f

/-- The lower bound `2^(cn)` for ΔLIP within a genus. -/
@[expose] def DistinguishBound : Prop :=
  ∀ n (Q : ∀ i, Fin 2 → Matrix (Fin (n i)) (Fin (n i)) ℚ), (∀ b, IsFamily R n (Q · b)) →
    (∀ i, SameGenus (Q i 0) (Q i 1)) → ∃ c : ℝ, 0 < c ∧ DistinguishHard n Q (c * ·)

/-- The lower bound `2^(cn)` for search LIP. -/
@[expose] def SearchBound : Prop := ∀ n Q, IsFamily R n Q → ∃ c : ℝ, 0 < c ∧ SearchHard n Q (c * ·)

end

/-- P01 abstract: the conjectures imply the two bounds, and both bounds fail. -/
@[expose] def ConjecturesFail : Prop :=
  ∀ R, (Conjecture72 R → DistinguishBound R) ∧ (Conjecture73 R → SearchBound R) ∧ ¬DistinguishBound R ∧ ¬SearchBound R

/-! ## The lattices for which the bound for the search version fails -/

section
variable {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℚ)

/-- A Barnes-Wall lattice of rank `4^j ≥ 4`, in any scaling. -/
@[expose] def IsScaledBarnesWall : Prop :=
  ∃ (j : ℕ) (G : Matrix (Fin r) (Fin r) ℤ) (c : ℚ), 1 ≤ j ∧ r = 4 ^ j ∧ 0 < c ∧ Q = c • ratM G ∧ IsBarnesWall (2 * j) G

end

section
variable (P : Prog Empty Empty) (C : ℕ) (𝒞 : ∀ r, Matrix (Fin r) (Fin r) ℚ → Prop)

/-- The bound for the search version fails for every family in `𝒞`, and the gap is of the order of `n^θ`. -/
@[expose] def SearchBoundFails (θ : ℝ) : Prop :=
  (∀ n Q, StrictMono n → (∀ i, 𝒞 (n i) (Q i)) → ∀ c : ℝ, 0 < c → ¬SearchHard n Q (c * ·)) ∧
    ∀ n Q, 1 ≤ n → 𝒞 n Q → formGap Q ∈ Set.Icc ((n : ℝ) ^ θ / 6) (n ^ θ)

/-- P01 Section 31.4: the prime is the `n`-th root of the Gram determinant. -/
@[expose] def codePrime {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) : ℕ := n.nthRoot Q.det.num.toNat

/-- The inverse of an isometry. -/
@[expose] noncomputable def inverse {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℤ := φ⁻¹.map Rat.num

variable [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] [Lagrange.Program]

/-- On the inputs `Q`, `Q'` of wc-sLIP^Q the program executes `t Q'` within `N β` steps and space, and so solves it. -/
@[expose] def SearchesBy (books : Books) {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ)
    (t : Matrix (Fin n) (Fin n) ℚ → Alg Five.circuitSig (Matrix (Fin n) (Fin n) ℤ)) (N : ℕ → ℝ) : Prop :=
  ∀ Q', Isometric Q' Q → Five.Solves P books n (Q, Q') (t Q') N N (1 / 3) ⊤ (IsIsometry Q' Q)

/-- P01 abstract: search LIP for `ℤ^n`, by Theorem 31.1; its bound for the steps bounds the steps and the space. -/
@[expose] def SearchesRotations : Prop := ∃ books, ∀ n (Q : Matrix (Fin n) (Fin n) ℚ), 1 ≤ n → Isometric Q 1 →
  SearchesBy P books Q (fun Q' => Five.calls.matchBases ⟨⟨n, Q, 1 / 3⟩, Q'⟩) (T C n n)

section
variable [∀ n, (Pair.elementsTask n).Method] [∀ n, (Pair.elementsUpToTask n).Method]
  [∀ n, (Pair.classBasisTask n).Method] [∀ n, (Pair.spanningTask n).Method]

/-- The algorithm of Theorem 31.7 (b), for any scaling; the first isometry of its list is inverted. -/
@[expose] noncomputable def searchByList {n : ℕ} (Q Q' : Matrix (Fin n) (Fin n) ℚ) :
    Alg Five.circuitSig (Option (Matrix (Fin n) (Fin n) ℤ)) :=
  (·.head?.map inverse) <$> (matchScaled Q Q' (1 / 3)).subst Five.calls.oshIsoms

/-- P01 abstract: search LIP for the Barnes-Wall lattices of rank `4^j`, by Theorem 31.7 (b) and within its bounds. -/
@[expose] def SearchesBarnesWall : Prop := ∃ books : Books,
  ∀ n (Q Q' : Matrix (Fin n) (Fin n) ℚ), IsScaledBarnesWall Q → Isometric Q' Q →
    Five.Finds P books n (Q, Q') (searchByList Q Q') (T C n n) (T C 1 n) (1 / 3) (IsIsometry Q' Q)

end

variable [Bab16.Methods]

/-- The prime is computed; then the algorithm of Corollary 42.6 (a) is executed. The isometry is inverted, and zero
stands for «none». -/
@[expose] noncomputable def searchByLip {n : ℕ} (Q Q' : Matrix (Fin n) (Fin n) ℚ) :
    Alg Five.circuitSig (Matrix (Fin n) (Fin n) ℤ) := do
  let p ← .step [31, 0, 7] (codePrime Q)
  (·.elim 0 inverse) <$> Five.calls.lip ⟨⟨n, Q, 1 / 3⟩, p, Q'⟩

/-- P01 Section 31.4: for uniformly random codes of length `n` and dimension `n/2` over `𝔽_p`, `p ≥ n`, with probability
`1 - o(1)` the gap is of the order of `1` and `P` solves wc-sLIP within `2^(cn)` steps, for every basis. -/
@[expose] def SearchesRandomCodes : Prop := ∃ books,
  ∀ (δ c : ℝ) (a : ℕ), 0 < δ → 0 < c → ∀ᶠ n : ℕ in atTop, Even n → ∀ p : ℕ, p.Prime → n ≤ p →
    let Codes := {C : Submodule (ZMod p) (Fin n → ZMod p) // Module.finrank (ZMod p) C = n / 2}
    (1 - δ) * Nat.card Codes ≤ Nat.card {D : Codes // ∀ Q, IsConstructionA Q D.1.toAddSubgroup →
      formGap Q ∈ Set.Icc (1 / 2) 4 ∧
      SearchesBy P books Q (searchByLip Q) (fun β => T C n n β + 2 ^ logb 2 (2 * n) ^ C * β ^ C) ∧
        ∀ κ ≤ n ^ a, Searches P κ Q (2 ^ (c * n))}

end

/-! ## The lattices for which the bound for ΔLIP fails -/

/-- `a Λ ⊥ a' Λ` -/
@[expose] def twoScales {ι : Type} (S : Matrix ι ι ℚ) (a a' : ℕ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ :=
  fromBlocks ((a : ℚ) ^ 2 • S) 0 0 ((a' : ℚ) ^ 2 • S)

/-- `g Λ ⊥ (g + 1) Λ` and `Λ ⊥ g (g + 1) Λ` -/
@[expose]
def scalePair {m : ℕ} (S : Matrix (Fin m) (Fin m) ℚ) (g : ℕ) (b : Fin 2) : Matrix (Fin (m + m)) (Fin (m + m)) ℚ :=
  (![twoScales S g (g + 1), twoScales S 1 (g * (g + 1))] b).reindex finSumFinEquiv finSumFinEquiv

/-- P01 Section 31.4: `P` compares the least scales of the first lattice and of the given one, and so tells the two
lattices apart; the bound of Theorem 31.1 for the steps bounds the steps and the space. -/
@[expose]
def TellsScalePairs [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] [Lagrange.Program] (P : Prog Empty Empty)
    (C : ℕ) : Prop := ∃ books : Books,
  ∀ m (S : Matrix (Fin m) (Fin m) ℚ) g Q' (b : Fin 2), 1 ≤ m → S.PosDef → 2 ≤ g → Isometric Q' (scalePair S g b) →
    Five.Solves P books (m + m) (scalePair S g, Q') (Five.calls.compareScales ⟨⟨m + m, scalePair S g 0, 1 / 3⟩, Q'⟩)
      (T C (m + m) (m + m)) (T C (m + m) (m + m)) (1 / 3) ⊤ (· = decide (b = 0))

/-- P01 Section 31.4: the bound for ΔLIP does not hold for these lattices; they have the same arithmetic invariants;
their gaps are at most polynomial in the rank if this holds for `g` and the gap of `Λ`. -/
structure DistinguishBoundFails : Prop where
  fails : ∀ (m : ℕ → ℕ) (S : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ) (g : ℕ → ℕ), StrictMono m → (∀ i, (S i).PosDef) →
    (∀ i, 2 ≤ g i) → ∀ c : ℝ, 0 < c → ¬DistinguishHard (fun i => m i + m i) (fun i => scalePair (S i) (g i)) (c * ·)
  invariants : ∀ m (S : Matrix (Fin m) (Fin m) ℚ) g, S.PosDef → 2 ≤ g →
    SameInvariants (scalePair S g 0) (scalePair S g 1)
  gap : ∀ a : ℕ, ∃ a' : ℕ, ∀ m (S : Matrix (Fin m) (Fin m) ℚ) g, 2 ≤ m → S.PosDef → 2 ≤ g → g ≤ m ^ a →
    formGap S ≤ m ^ a → ∀ b, formGap (scalePair S g b) ≤ (m + m) ^ a'

/-- Section 31.4 and the abstract, with the programs for the four families of lattices: `P₁` for `ℤ^n`, `P₂` for the
Barnes-Wall lattices, `P₃` for random codes, `P₄` for the pairs of scales. -/
structure HardnessClaims [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] [Bab16.Methods]
    [∀ n, (Pair.elementsTask n).Method] [∀ n, (Pair.elementsUpToTask n).Method] [∀ n, (Pair.classBasisTask n).Method]
    [∀ n, (Pair.spanningTask n).Method] [Lagrange.Program] (P₁ P₂ P₃ P₄ : Prog Empty Empty) (C₁ C₂ C₃ C₄ : ℕ) :
    Prop where
  genus : InvariantsAreGenus
  rotationSearch : SearchesRotations P₁ C₁
  rotations : SearchBoundFails (fun _ Q => Isometric Q 1) (1 / 2)
  barnesWallSearch : SearchesBarnesWall P₂ C₂
  barnesWall : SearchBoundFails (fun _ => IsScaledBarnesWall) (1 / 4)
  codes : SearchesRandomCodes P₃ C₃
  scaleTest : TellsScalePairs P₄ C₄
  scalePairs : DistinguishBoundFails
  abstract : ConjecturesFail

end QL.Iso
