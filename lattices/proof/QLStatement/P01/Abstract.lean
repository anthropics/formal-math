/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Ideals
public import QLStatement.P01.TheoremD
public import QLStatement.P01.Keys.Search
public import QLStatement.Base.Math.Torus

/-! TRUSTED. CLAIMS OF THE ABSTRACT AND OF THE RUNNING TEXT of paper 1, with Definition 13.4 and Proposition 13.5.
Nothing is assumed. -/

public section

/-! ## The bit length of the input -/

namespace QL.IntLat

/-- The binary digits of the numerators and denominators of all entries: a lower bound for the bit length of `M`. -/
@[expose]
def digits {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℚ) : ℕ := ∑ i, ∑ j, ((M i j).num.natAbs.size + (M i j).den.size)

/-- The matrices of an input of `b ≥ 2` bits can be written with `κ = ⌊b/64⌋ + 1` words an entry, in `β ≤ 128 κ b ≤ b⁹`
bits in total; so a factor `β^C` in a bound is at most `b^(9C)`. This serves the statements on tables of words; a
written input is measured by the length of its string (`strLen_le_digits`). -/
structure Padding : Prop where
  int : ∀ r c κ (M : Matrix (Fin r) (Fin c) ℤ), 1 ≤ κ → digits (M.map (↑)) ≤ 64 * κ →
    ∃ x : MatrixInMemory κ r c, x.mat = M ∧ bits (Crypto.toWords x) ≤ 64 * κ * digits (M.map (↑))
  rat : ∀ r c κ (M : Matrix (Fin r) (Fin c) ℚ), digits M < 64 * κ →
    ∃ x : RatWord κ r c, x.mat = M ∧ bits x.words ≤ 128 * κ * digits M
  total : ∀ b : ℕ, 2 ≤ b → 128 * (b / 64 + 1) * b ≤ b ^ 9

end QL.IntLat

/-! ## Ranks `k ≤ log^O(1) n`; the lower bound for the distance in Theorem B (c) -/

namespace QL.ModuleLattices

open Crypto Real

/-- `2^(576 C³ lg^(8b + 2) n) β^C` for `n = 2^a` and an input of `κ` words: quasi-polynomial in `n`, polynomial in
`β`. -/
@[expose] noncomputable def quasiSteps (C b a κ : ℕ) : ℝ := 2 ^ (576 * C ^ 3 * a ^ (8 * b + 2)) * (64 * κ) ^ C

/-- The ring degree is `n = 2^a ≥ 2`, and the rank is at most `lg^b n`. -/
structure ModuleLattice.IsSmall (Λ : ModuleLattice) (b a : ℕ) : Prop where
  degree : Λ.n = 2 ^ a
  one_le : 1 ≤ a
  rank : Λ.k ≤ a ^ b

/-- `y` solves SIVP on `Λ` within the factor `11 k n`. -/
abbrev ModuleLattice.IsLinearSivp (Λ : ModuleLattice) (y : List (Fin Λ.r → ℤ)) : Prop :=
  Λ.IsFull y ∧ ∀ j : Fin y.length,
    ‖latticePoint Λ.b y[j]‖ ≤ 11 * (Λ.k * Λ.n) * successiveMinimum (spannedLattice Λ.b) (j + 1)

/-- The first entry of `o` solves CVP on `Λ` for the target `τ` within the factor `22 k n`. -/
abbrev ModuleLattice.IsLinearCvp (Λ : ModuleLattice) (τ : Fin Λ.r → ℚ) (o : (Fin Λ.r → ℤ) × ℚ) : Prop :=
  ‖rationalPoint Λ.b τ - latticePoint Λ.b o.1‖ ≤
    22 * (Λ.k * Λ.n) * Metric.infDist (rationalPoint Λ.b τ) (spannedLattice Λ.b)

/-- P01 abstract: for ranks `k ≤ log^O(1) n` the programs compute the canonical filtration and approximate SIVP and CVP
within factors `O(kn)`, in quasi-polynomial time. -/
structure SmallRanks (P₀ P₁ P₂ : Prog Empty Empty) (C₀ C₁ C₂ : ℕ) : Prop where
  filtration : ∀ b a (Λ : ModuleLattice) κ, Λ.IsSmall b a → 1 ≤ κ →
    SolvesWithin P₀ κ Λ.data (quasiSteps C₀ b a κ) fun o : List (List (Fin Λ.r → ℤ)) × List Bool =>
      Λ.HasFiltration o.1
  sivp : ∀ b a (Λ : ModuleLattice) κ, Λ.IsSmall b a → 1 ≤ κ →
    SolvesWithin P₁ κ Λ.data (quasiSteps C₁ b a κ) Λ.IsLinearSivp
  cvp : ∀ b a (Λ : ModuleLattice) (τ : Fin Λ.r → ℚ) κ, Λ.IsSmall b a → 1 ≤ κ →
    SolvesWithin P₂ κ (Λ.data, τ) (quasiSteps C₂ b a κ) (Λ.IsLinearCvp τ)

/-- The remark after Example 13.3. The number `𝖫² = s` that the program `P` of Theorem B (c) returns is determined by
the input and `𝖫 ≤ dist(t, M)`; `Q` returns it with a string from which the classical algorithm `V` verifies it. -/
@[expose] def BoundVerified (P : Prog Empty Empty) (C : ℕ) (Q V : Prog Empty Empty) (C' : ℕ) : Prop :=
  ∀ (Λ : ModuleLattice) (τ : Fin Λ.r → ℚ), ∃ s : ℚ,
    √s ≤ Metric.infDist (rationalPoint Λ.b τ) (spannedLattice Λ.b) ∧ ∀ κ, 1 ≤ κ →
      SolvesWithin P κ (Λ.data, τ) (steps C Λ.n (Λ.k + 1) κ) (fun o : (Fin Λ.r → ℤ) × ℚ => o.2 = s) ∧
      SolvesVerifiably Q V C' κ (Λ.data, τ) (steps C' Λ.n (Λ.k + 1) κ) (certBits C' Λ.n (Λ.k + 1) κ) 1 (· = s)

end QL.ModuleLattices

/-! ## Widths, factors and ranks in the words of the abstract -/

namespace QL

open Crypto Real IntLat

/-- P01 abstract, the Overview: `A₀` computes data `χ` with which `A₁` samples from the discrete Gaussian on `Λ♯` of any
width `s ≥ 6 max(m, log(1/ε))^(1/2)`, which is `6 √m` for `ε ≥ e^(-m)`; here `σ = s²`, and `N m β` bounds steps and
qubits. -/
@[expose] def IntLat.SamplesFromWidth (A₀ A₁ : Prog Empty Empty) (N : ℕ → ℕ → ℝ) (e₀ e : ℕ) : Prop :=
  ∀ m ≥ 1, ∀ G : Matrix (Fin m) (Fin m) ℤ, Matrix.PosDef G →
    Program.VegasGiven A₀ G (N m) (N m) fun χ : Matrix (Fin m) (Fin m) ℤ => leafCount χ ≤ (leafCount G + 2) ^ e₀ ∧
      ∀ (ε : ℚ) c (σ : ℚ), SmallEps ε → 36 * max (m : ℝ) (log (1 / ε)) ≤ σ →
        let Sg : Matrix (Fin m) (Fin m) ℚ := σ • 1
        let x := (G, χ, ε, Sg, c)
        Program.ReturnsAfter A₁ (G, ε, Sg, c) x (N m) (N m) (Program.Samples x e id (gaussProb G Sg c) ε)

/-- The bound `√(kn) q^(d/k)` in Minkowski's first theorem (text after Theorem D). -/
@[expose] noncomputable def minkowskiBound (q d k n : ℕ) : ℝ := √(k * n) * (q : ℝ) ^ ((d : ℝ) / k)

/-- P01 abstract, Module-SIS with `k` columns, of the program of Theorem D (a). -/
structure NearMinkowski (P : Prog Empty Empty) (C : ℕ) : Prop where
  minkowski : ∀ (a d k q : ℕ) (A : Matrix (Fin d) (Fin k) (NegacyclicMod (2 ^ a) q)), 1 ≤ k → 1 ≤ q →
    ∃ y, SIS.IsSolution A (minkowskiBound q d k (2 ^ a)) y
  /-- within the factor `11 √(kn)` of this bound, in quasi-polynomial time for `k ≤ lg^b n` -/
  finds : ∀ (b a d k q : ℕ) (A : Matrix (Fin d) (Fin k) (NegacyclicMod (2 ^ a) q)) κ,
    1 ≤ a → 1 ≤ d → d < k → k ≤ a ^ b → 2 ≤ q → 1 ≤ κ → SolvesWithin P κ (q, A) (ModuleLattices.quasiSteps C b a κ)
      (SIS.IsSolution A (11 * √(k * (2 ^ a : ℕ)) * minkowskiBound q d k (2 ^ a)))
  /-- for sufficiently large moduli the solutions are shorter than the trivial ones, which have norm `q` -/
  large : ∀ d k n q : ℕ, 1 ≤ q → 11 * (k * n) < (q : ℝ) ^ (1 - (d : ℝ) / k) → 11 * √(k * n) * minkowskiBound q d k n < q

open Pair in
/-- P01 abstract, integral lattices of rank `m` that are `R`-modules of rank `u ≤ log₂ m`: in quasi-polynomial time the
program of Theorem 31.5 lists `R`-linear isometries only and, with probability at least `1 - ε`, at least one if there
is one. -/
@[expose] def Iso.SmallModules [Means] [Sines] [∀ r ν, (smithTask r ν).Method] [Lagrange.Program] [Exchange.Numbering]
    (P : Prog Empty Empty) (C : ℕ) : Prop := ∃ books : Books,
  ∀ (u a : ℕ) (q : Exchange.OrdersQuery), 1 ≤ u → q.m = u * 2 ^ a → u ≤ logb 2 q.m → Matrix.PosDef q.G →
    Matrix.PosDef q.G' →
    q.Z ^ 2 ^ a = -1 → q.Z' ^ 2 ^ a = -1 → SmallEps q.ε →
    let isom := Exchange.IsomPi (ratM q.G) (integerVectors _) (ratM q.Z) (ratM q.G') (integerVectors _) (ratM q.Z')
    Five.SolvesAs P books (q.m, u) (q.G, q.G', q.Z, q.Z', q.ε)
      ((Exchange.orders q).subst (.either Five.calls.hull Five.calls.any)) Exchange.unmark
      ((q.m : ℝ) ^ (12 * logb 2 q.m) * · ^ C) (T C 1 q.m) q.ε (∀ φ ∈ ·.1, φ ∈ isom) (isom.Nonempty → ·.1 ≠ [])

namespace NumberFields

open NumberField Module Euclid

/-- `y` solves approximate SVP and SIVP on `I` with the factor `γ`: linearly independent vectors of `I`, each of norm at
most `γ` times every successive minimum `λ_j(I)`, in particular `λ₁(I)` and `λ_n(I)`. -/
structure IsApproxSivp {K : Type} [Field K] [NumberField K] (γ : ℝ) (I : FractionalIdealOf K)
    (y : Fin (finrank ℚ K) → K) :
    Prop where
  indep : LinearIndependent ℚ y
  mem : ∀ i, y i ∈ I
  le : ∀ i j, 1 ≤ j → j ≤ finrank ℚ K → canonicalNorm (y i) ≤ γ * successiveMinimum (lat I) j

/-- P01 abstract, in the conventions of Theorem 26.3 (b): the factor is `2 C n²` times the root discriminant; `P` takes
`n^(lg n) N n β` steps on average and `N n β` qubits. -/
@[expose] def ApproximatesInIdeals (P : Prog Empty Empty) (C : ℝ) (N : ℕ → ℕ → ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [GaloisOverReal K], let n := finrank ℚ K
    ∀ (k : ℕ) (o : Basis (Fin n) ℤ (𝓞 K)) c (x : Tables n k) (B : Matrix (Fin n) (Fin n) ℚ) (I : FractionalIdealOf K),
    x.Gives o c → IsIdealBasis I (fun i => element o (B i)) →
    Program.VegasGiven P (x, B) (n ^ logb 2 n * N n ·) (N n) fun r : Matrix (Fin n) (Fin n) ℤ =>
      IsApproxSivp (2 * C * n ^ 2 * rootDiscr K) I fun i => ∑ j, r i j • element o (B j)

end NumberFields

end QL

/-! ## The worst-case problem of Langlois and Stehlé (Section 13.4)

A point of `K_ℝ` and an element of `R_q` are given by their coefficients. The group `R^∨ / q R^∨` is written as `R_q`:
the class of `t` stands for the class of `t / n`. -/

/-- Definition 13.4, Mod-GIVP: `y` consists of `N = rk M` linearly independent vectors of `M` of norm at most
`γ η_ε(M)`. -/
structure QL.LS15.IsGIVP {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ε γ : ℝ) (M : Submodule ℤ F)
    {N : ℕ} (y : Fin N → F) : Prop where
  card : N = latticeRank M
  mem : ∀ j, y j ∈ M
  indep : LinearIndependent ℝ y
  le : ∀ j, ‖y j‖ ≤ γ * Euclid.smoothingParameter ε M

/-- The vectors with the coordinates `y` solve Mod-GIVP on `Λ`. -/
@[expose] def QL.ModuleLattices.ModuleLattice.SolvesGIVP (Λ : ModuleLattice) (ε γ : ℝ) (y : List (Fin Λ.r → ℤ)) :
    Prop :=
  LS15.IsGIVP ε γ (spannedLattice Λ.b) fun j : Fin y.length => latticePoint Λ.b y[j]

namespace QL.LS15

open Crypto Filter MeasureTheory ProbabilityTheory Real ModuleLattices

section
variable (n : ℕ)

/-- The codifferent `R^∨ = (1/n) R` in `K_ℝ`. -/
@[expose] noncomputable def codiff : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  (Euclid.integerLattice (Fin n)).comap (LinearMap.lsmul ℤ _ n)

/-- `K_ℝ / R^∨`. -/
abbrev Torus : Type := Euclid.Torus (codiff n)

/-- `R_q^d`. -/
abbrev Vec (q d : ℕ) : Type := Fin d → Fin n → ZMod q

/-- The samples `(a, b)`. -/
abbrev Sample (q d : ℕ) : Type := Vec n q d × Torus n

variable {n}

/-- The elliptical Gaussian distribution on `K_ℝ` with the widths `r j` in the canonical embedding: the density is
proportional to `∏ ρ_{r j}(σ_j x)`. -/
@[expose] noncomputable def ellipt (r : Fin n → ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume.withDensity fun x => .ofReal (∏ j, exp (-π * ‖canon x j‖ ^ 2 / r j ^ 2)))[|Set.univ]

/-- The same, reduced modulo `R^∨`. -/
@[expose] noncomputable def elliptMod (r : Fin n → ℝ) : Measure (Torus n) := (ellipt r).map (Euclid.pr _)

variable (n) in
/-- Definition 13.4, the set `Ψ_{≤ α}`. The embeddings `j` and `n - 1 - j` are complex conjugates and have one width. -/
@[expose] def Psi (α : ℝ) : Set (Measure (Torus n)) :=
  {ψ | ∃ r : Fin n → ℝ, (∀ j, 0 < r j ∧ r j ≤ α ∧ r j.rev = r j) ∧ ψ = elliptMod r}

variable [NeZero n] {q d m : ℕ}

/-- The class of `(1/q) ∑ aᵢ sᵢ` in `K_ℝ / R^∨`. -/
@[expose] noncomputable def phase (a s : Vec n q d) : Torus n :=
  Euclid.pr _ (.toLp 2 fun j => ((∑ i, ofCoefficients (a i) * ofCoefficients (s i)).coefficients j).val / (q * n))

/-- Definition 13.4, the law of a sample `(a, (1/q) ∑ aᵢ sᵢ + e)`: `a` is uniform and `e` has the distribution `ψ`. -/
@[expose] noncomputable def sampleLaw (s : Vec n q d) (ψ : Measure (Torus n)) : Measure (Sample n q d) :=
  ((uniformOn Set.univ).prod ψ).map fun p => (p.1, phase p.1 s + p.2)

/-- The probability that the randomized map `𝒜` returns `s` from `m` independent samples. -/
@[expose] noncomputable def success (𝒜 : ProbabilityTheory.Kernel (Fin m → Sample n q d) (Vec n q d)) (s : Vec n q d)
    (ψ : Measure (Torus n)) : ℝ :=
  (𝒜 ∘ₘ Measure.pi fun _ : Fin m => sampleLaw s ψ).real {s}

variable (n q d) in
/-- Definition 13.4, M-SLWE: some randomized map computes the secret from at most `M` samples with probability at least
`p`, for all secrets and all `ψ ∈ Ψ_{≤ α}`. Every algorithm, of any running time, defines such a map. -/
@[expose] def Determined (α : ℝ) (M : ℕ) (p : ℝ) : Prop :=
  ∃ m ≤ M, ∃ 𝒜 : ProbabilityTheory.Kernel (Fin m → Sample n q d) (Vec n q d), IsMarkovKernel 𝒜 ∧
    ∀ s, ∀ ψ ∈ Psi n α, p ≤ success 𝒜 s ψ

end

/-- The statistical distance of `μ` and `ν` is at most `ε`. -/
@[expose] def Within {Ω : Type} [MeasurableSpace Ω] (ε : ℝ) (μ ν : Measure Ω) : Prop :=
  ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ ε

/-- `f(n) = ω(√(log n))`, where `n` ranges over the powers of two. -/
@[expose] def IsOmegaSqrtLog (f : ℕ → ℝ) : Prop := Tendsto (fun a : ℕ => f (2 ^ a) / √(log (2 ^ a : ℕ))) atTop atTop

/-- The hypotheses of [LS15, Theorem 4.7] on `α` and `q`: `α ∈ (0, 1)`, `α q > 2 √d · ω(√log n)`, with `f` for `ω(√log
n)`. -/
structure InRange (d q : ℕ) (f α : ℝ) : Prop where
  pos : 0 < α
  lt_one : α < 1
  modulus : 2 * √d * f < α * q

/-- The factor `γ = √(8 N d) · ω(√log n) / α`, `N = n d`, of [LS15, Theorem 4.7], with `f` for `ω(√log n)`. -/
@[expose] noncomputable def gamma (n d : ℕ) (f α : ℝ) : ℝ := √(8 * (n * d) * d) * f / α

/-- Text after Definition 13.4, the instances of [LS15]: a finitely generated module of rank `d` in `K^d` is `(1/m) M`
with `M ⊆ R^d` of finite index. With the norm induced by the canonical embedding it is a module lattice of ring degree
`n` and rank `d`, whose matrix `Z` is that of the multiplication by `ζ`. -/
@[expose] def InstancesAreLattices : Prop :=
  ∀ (a d m : ℕ) (M : Submodule (Negacyclic ℤ (2 ^ a)) (Fin d → Negacyclic ℤ (2 ^ a))),
    1 ≤ d → 1 ≤ m → M.toAddSubgroup.index ≠ 0 → ∃ (Λ : ModuleLattice) (φ : (Fin Λ.r → ℤ) ≃+ M), Λ.n = 2 ^ a ∧ Λ.k = d ∧
      (∀ x, Λ.Z.mulVec (fun p => x p) = fun p => (φ.symm (Negacyclic.zeta ℤ (2 ^ a) • φ x) p : ℚ)) ∧
      ∀ x, ‖latticePoint Λ.b x‖ ^ 2 = ∑ i, ‖canon (.toLp 2 fun j => ((φ x).1 i).coefficients j / m)‖ ^ 2

/-- Proposition 13.5 (a), on the module lattices of ring degree `n` and rank `d`, with `N = n d`. It holds for every
real number `f` in the place of `f(n)` and every `ε ≤ 1/2`; the hypotheses `α < 1` and `α q > 2 √d f(n)` are not
needed. -/
@[expose] def Covered (P : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ (Λ : ModuleLattice) (f α ε : ℝ) κ, 9 ≤ Λ.r → 0 < α → α ≤ f / √Λ.n → 0 < ε → ε ≤ 1 / 2 → 1 ≤ κ →
    √8 * Λ.r ≤ gamma Λ.n Λ.k f α ∧ 3 / 2 * Phi Λ.r ≤ √8 * Λ.r ∧
      SolvesWithin P κ Λ.data (steps C Λ.n (Λ.k + 1) κ) (Λ.SolvesGIVP ε (gamma Λ.n Λ.k f α))

/-- Proposition 13.5 (b). For all `c`, `e` and all large `n`, if `α > f(n)/√n`: the spherical Gaussian of width `α` is
within `n^(-c)` of the uniform distribution, and no algorithm solves M-SLWE from `n^e` samples with probability
`n^(-c)`. -/
@[expose] def LargeRates : Prop :=
  ∀ f, IsOmegaSqrtLog f → ∀ c e : ℕ, ∀ᶠ a : ℕ in atTop, ∀ (d q : ℕ) (α : ℝ), 1 ≤ d → InRange d q (f (2 ^ a)) α →
    f (2 ^ a) / √(2 ^ a : ℕ) < α →
      (elliptMod fun _ => α) ∈ Psi (2 ^ a) α ∧
      Within (1 / (2 ^ a : ℕ) ^ c) (elliptMod fun _ : Fin (2 ^ a) => α) (Euclid.haar _) ∧
      ¬Determined (2 ^ a) q d α ((2 ^ a) ^ e) (1 / (2 ^ a : ℕ) ^ c)

/-- For ranks `d ≤ lg^b n` and all large `n`, `P` solves Mod-GIVP in quasi-polynomial time with the factor of [LS15,
Theorem 4.7] for every noise rate `α` at which `n^e` samples can determine the secret with probability `n^(-c)`;
`ε ≤ 1/2` covers `ε = N^(-ω(1))`. -/
@[expose] def AllRates (P : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ f, IsOmegaSqrtLog f → ∀ b c e : ℕ, ∀ᶠ a : ℕ in atTop, ∀ (Λ : ModuleLattice) (q κ : ℕ) (α ε : ℝ), Λ.IsSmall b a →
    InRange Λ.k q (f (2 ^ a)) α → Determined (2 ^ a) q Λ.k α ((2 ^ a) ^ e) (1 / (2 ^ a : ℕ) ^ c) → 0 < ε → ε ≤ 1 / 2 →
    1 ≤ κ → SolvesWithin P κ Λ.data (quasiSteps C b a κ) (Λ.SolvesGIVP ε (gamma Λ.n Λ.k (f Λ.n) α))

end QL.LS15

/-! ## Search Module-LWE with `d` samples -/

namespace QL

open Crypto MeasureTheory ProbabilityTheory Real

/-- The random instances of the abstract, with the constant `c`. That `A` is independent of `(s, e)` is not needed. -/
structure IsPlainInstance {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {d n : ℕ} (c q : ℕ) (σ : ℝ)
    (A : Ω → Fin (d * d) → Fin n → Fin q) (s e u : Ω → ModuleLattices.Rows d n) : Prop where
  prime : q.Prime
  one_le : 1 ≤ σ
  large : c * d * σ ^ 2 * n ≤ q
  small : q ≤ 2 ^ n
  uniform : HasLaw A (uniformOn Set.univ) μ
  measurable : ∀ p, AEMeasurable (fun ω => allCoeffs (s ω) (e ω) p) μ
  independent : iIndepFun (fun p ω => allCoeffs (s ω) (e ω) p) μ
  bounded : ∀ p, ∀ᵐ ω ∂μ, |(allCoeffs (s ω) (e ω) p : ℝ)| ≤ σ
  /-- `u ≡ A s + e` -/
  sample : ∀ ω, IsModuleSample q (ModuleLattices.lift (A ω)) (s ω) (e ω) (u ω)

variable (P : Prog Empty Empty) (C : ℕ)

/-- At the degree `n = 2^a`: `P` solves random instances of rank `d ≤ lg^b n` with `d` samples within
`2^(400 C lg^(8b + 2) n) β^C` steps; it says «failure» with probability at most `1/2`, and it is wrong only with
probability `wrong d q` over the instance. -/
@[expose] def SolvesPlainAt (c b a : ℕ) (wrong : ℕ → ℕ → ℝ) : Prop :=
  ∀ d, 1 ≤ d → d ≤ a ^ b → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] q σ A
    (s e u : Ω → ModuleLattices.Rows d (2 ^ a)), IsPlainInstance μ c q σ A s e u →
    let Solves ω (good : Pair d d (2 ^ a) → Prop) := ∀ κ, 1 ≤ κ → SolvesWithin P κ
      (2 ^ a, d, d, q, ModuleLattices.lift (A ω), u ω) (2 ^ (400 * C * a ^ (8 * b + 2)) * (64 * κ) ^ C) good
    (∀ ω, Solves ω fun _ => True) ∧ μ.real {ω | ¬Solves ω (· = (s ω, e ω))} ≤ wrong d q

/-- P01 abstract, search Module-LWE, for ranks `d ≤ lg^b n`. -/
structure SolvesPlain (b : ℕ) : Prop where
  /-- for every `n ≥ 2`, with the probability of Theorem 9.1 -/
  all : ∀ a ≥ 1, SolvesPlainAt P C 1400000 b a fun d q => 13 * (9 / 4) ^ d * log (2 * q) * exp (-(2 ^ a : ℕ) / 10)
  /-- for all large `n`, with a smaller constant and an exponentially small probability -/
  large : ∀ᶠ a in Filter.atTop, SolvesPlainAt P C 18 b a fun _ _ => exp (-(2 ^ a : ℕ) / 20)

end QL
