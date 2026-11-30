/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.LS19
public import QLStatement.Base.Number.Description
public import QLStatement.Base.Routines.Basic
public import QLStatement.Base.Routines.Reduce

/-! TRUSTED; no machine here. The algorithm of Theorem 1.5 of Lenstra and Silverberg, Testing isomorphism of lattices
over CM-orders (LS19), which Corollary 39.8 of paper 1 runs. Each of its algorithms is a text whose marks carry, after
`1919`, the number of the algorithm and of the step, and a further number if the step records several values. What LS19
takes from other papers, or leaves to linear algebra over `ℤ`, is a field of `Routines` (`Cited/LS19`). LS17 is Lenstra
and Silverberg, Lattices with symmetry; the marks `[1919, 15, ..]` are those of its Algorithms 15.1 to 15.3, and
`[1919, 3, 0, ·]`, `[1919, 5, 1, ·]` belong to Sections 3 and 5 of LS19. A default value (`getD 0`, `elim ⊤`) stands
where LS19 proves that the search succeeds (10.4, 14.6, 16.4); it is never taken. -/

public section

namespace QL.LS

open Module Matrix
open scoped ComplexConjugate Pointwise

section

variable (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K]

noncomputable scoped instance (priority := low) qcoordK : QCoord K := ⟨rank K, (basisQ K).equivFun⟩

/-- The ideal `2 ^ (n + 1) A`. -/
@[expose] def twoIdeal : Ideal (order K) := .span {2 ^ (rank K + 1)}

variable {K}

/-- The ideal `𝔞` of `A` as a fractional ideal. -/
abbrev toFrac (𝔞 : Ideal (order K)) : Submodule (order K) K := IsLocalization.coeSubmodule K 𝔞

namespace IdealLattice

variable (L : IdealLattice K)

/-- The inner product `⟨x, y⟩ = Tr(x ȳ / w)`. -/
@[expose] noncomputable def inner (x y : K) : ℚ := Algebra.trace ℚ K (x * star y * Ring.inverse L.weight)

/-- The lattice `L_(uI, u ū w)`, which is the image of `L` under multiplication by `u`. -/
@[expose] def scale (u : K) : IdealLattice K := (u • L.ideal, u * star u * L.weight)

/-- The sublattice `𝔞 L`. -/
@[expose] def sub (𝔞 : Ideal (order K)) : IdealLattice K := (𝔞 • L.ideal, L.weight)

end IdealLattice

end

/-! ## How they are written: an element carries the description of the order

This is the form of recorded values only; the input is `Eight.CMData`. The length is polynomial in that of the tables
and the coordinates (`QL/Consistency/Written`). -/

section
variable (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K]

/-- The multiplication table of the given basis. -/
@[expose] noncomputable def table (k : Fin (rank K)) : Matrix (Fin (rank K)) (Fin (rank K)) ℤ := of fun l j =>
  ((basisQ K).repr (basisQ K k * basisQ K j) l).num

/-- The matrix of `x ↦ x̄` in the given basis. -/
@[expose] noncomputable def starMat : Matrix (Fin (rank K)) (Fin (rank K)) ℤ := of fun l k =>
  ((basisQ K).repr (star (basisQ K k)) l).num

variable {K} in
/-- The coordinates in the given basis. -/
noncomputable abbrev coordQ (x : K) : Fin (rank K) → ℚ := (basisQ K).equivFun x

variable {K}

noncomputable scoped instance (priority := low) encK : Enc K :=
  ⟨fun x => enc (orderHeader (basisQ K) (table K, starMat K), coordQ x)⟩

noncomputable scoped instance : Enc (order K) := ⟨fun x => enc (x : K)⟩

noncomputable scoped instance {V : Type} [AddCommGroup V] [Module (order K) V] [Module ℚ V] [QCoord V] [Enc V] :
    Enc (Submodule (order K) V) := ⟨fun X => enc (X.restrictScalars ℤ)⟩

noncomputable scoped instance : Enc (Ideal (order K)) := ⟨fun 𝔞 => enc (toFrac 𝔞)⟩

/-- A lattice is held with `1 / w`, that is, with its map `φ`, which is thus computed once (LS19, Remark 10.12). -/
noncomputable scoped instance : Enc (IdealLattice K) := ⟨fun L => enc (L.ideal, L.weight, Ring.inverse L.weight)⟩

end

/-! ## Numbers and records -/

/-- The number `c(n)` of LS19, Definition 15.1. -/
@[expose] def smallBound (n : ℕ) : ℕ := if n = 1 then 2 else n ^ 2

/-- The extended Euclidean algorithm on a list: the greatest common divisor, and coefficients that represent it. -/
@[expose] def bezout {S : Interface} (line l : List ℕ) : Alg S (ℕ × List ℤ) := do
  let u ← .euclid (line ++ [1]) fun i => (l.get i : ℤ)
  .step (line ++ [2]) ((u ⬝ᵥ fun i => (l.get i : ℤ)).toNat, List.ofFn u)

section
variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K]

/-- A lattice with a reduced basis and `m` vectors that represent cosets. -/
structure Pointed (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] (m : ℕ) where
  /-- the lattice -/
  lattice : IdealLattice K
  /-- the reduced basis -/
  basis : Fin (rank K) → K
  /-- the vectors -/
  point : Fin m → K

noncomputable scoped instance {m : ℕ} : Enc (Pointed K m) := ⟨fun P => enc (P.lattice, P.basis, P.point)⟩

end

section
variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K]

/-- The lattice `e L` over `e A`. -/
@[expose] def Factor.lattice (F : Factor K) (L : IdealLattice K) : IdealLattice F.carrier :=
  (.span _ (F.proj '' (L.ideal : Set K)), F.proj L.weight)

end

/-- The matrix of the trace form, from the matrices of the multiplications by the basis (`traceMatrix_eq`). -/
@[expose] def traceMat {n : ℕ} (t : Fin n → Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  of fun i j => (t i * t j).trace

/-- The Gram matrix of the standard lattice; `c` is the matrix of `x ↦ x̄`. -/
@[expose]
def gramOf {n : ℕ} (t : Fin n → Matrix (Fin n) (Fin n) ℤ) (c : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  traceMat t * c

attribute [local instance] Input.action

/-! ## The algorithms -/

open Routines Alg

variable {S : Interface} {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K]

local notation "n" => rank K

/-- LS19, Section 5: an LLL-reduced basis of `L`, by the LLL algorithm for the HNF basis. -/
@[expose] noncomputable def reduced (L : IdealLattice K) : Alg S (Fin n → K) := do
  let e : Fin n → K ← .step [1919, 5, 1, 1] (rankBasis n (L.ideal.restrictScalars ℤ))
  let Γ ← .step [1919, 5, 1, 2] (of fun i j => L.inner (e i) (e j))
  let U ← lllText Γ
  .step [1919, 5, 1, 3] fun i => latticePoint e (U i)

/-- LS19, Algorithm 6.2 (i): the element of the coset of `c` that the nearest plane algorithm finds with the basis
`b`. -/
@[expose] noncomputable def nearShortest (L : IdealLattice K) (b : Fin n → K) (c : K) : Alg S K := do
  let Γ ← .step [1919, 6, 2, 1, 1] (of fun i j => L.inner (b i) (b j))
  let t ← .step [1919, 6, 2, 1, 2] (Γ⁻¹ *ᵥ fun i => L.inner (b i) c)
  let z ← planeText Γ t
  .step [1919, 6, 2, 1, 3] (c - latticePoint b z)

/-- LS19, Algorithm 6.2: the vector `y` of the coset `c + 𝔞 L` with `⟨y, y⟩ = n`, if there is one. -/
@[expose] noncomputable def shortIn (L : IdealLattice K) (𝔞 : Ideal (order K)) (c : K) : Alg S (Option K) := do
  let b ← reduced (L.sub 𝔞)
  let y ← nearShortest L b c
  let norm ← .step [1919, 6, 2, 2] (L.inner y y)
  .step [1919, 6, 2, 3] (if norm = n then some y else none)

variable [Routines] {m : ℕ}

/-- LS17, Algorithm 15.1 (i): the element `e₂` by which the lattice is realized as `L_(I,w)`. -/
@[expose] noncomputable def Pointed.realizer (P : Pointed K m) : K :=
  represent P.basis (Ideal.span {(2 : order K)} • P.lattice.ideal)
    ((generator (.span {(2 : order K)}) P.lattice.ideal).getD 0)

/-- LS17, Algorithm 15.1 (i): the lattice `L_(I,w)`, which `a ↦ a e₂` maps onto the given one, and the vectors in it. -/
@[expose] noncomputable def Pointed.realize (P : Pointed K m) : Alg S (IdealLattice K × (Fin m → K)) := do
  let e ← .step [1919, 15, 1, 1, 1] P.realizer
  let u ← .step [1919, 15, 1, 1, 2] (Ring.inverse e)
  .step [1919, 15, 1, 1, 3] (P.lattice.scale u, fun i => P.point i * u)

/-- LS19, Theorem 13.1 (i), (ii), by LS17, Algorithms 15.1 (ii) and 15.2: `L ⊗ M`, and `d_i ⊗ f_i` modulo `𝔞_i`, for
lattices that have been realized. -/
@[expose] noncomputable def tensor (𝔞 : Fin m → Ideal (order K)) (p q : IdealLattice K × (Fin m → K)) :
    Alg S (Pointed K m) := do
  let L ← .step [1919, 15, 1, 2] (p.1 * q.1)
  let b ← reduced L
  let d ← .step [1919, 15, 2, 2] fun i => represent b (𝔞 i • L.ideal) (p.2 i * q.2 i)
  return ⟨L, b, d⟩

/-- LS19, Theorem 13.1 (iii), by LS17, Algorithm 15.3: `L ^ r`, and `d_i ^ r` modulo `𝔞_i`, along the binary digits of
`r`; each lattice is realized once. Here and below `b` is the reduced basis by which `L` is given. -/
@[expose] noncomputable def power (𝔞 : Fin m → Ideal (order K)) (L : IdealLattice K) (b : Fin (rank K) → K)
    (d : Fin m → K) (r : ℕ) : Alg S (Pointed K m) := do
  let P : Pointed K m ← .step [1919, 15, 3, 0] ⟨L, b, d⟩
  let p ← P.realize
  forEach r.bits.reverse.tail P fun bit Q => do
    let Q ← .step [1919, 15, 3, 1] Q
    let q ← Q.realize
    let square ← tensor 𝔞 q q
    if bit then square.realize >>= (tensor 𝔞 · p) else return square

section
variable (𝔟 : Ideal (order K))

open Classical in
/-- LS19, Algorithm 14.5 (iii)-(v): a root of unity `α` of degree one in `B` and its residue `t` modulo `𝔟 I`, or
"no". The order `B` is recorded by its element `1`, which carries its tables. Here and below `𝔟` is the ideal
`2 ^ (n + 1) A`. -/
@[expose] noncomputable def degreeOne {r : ℕ} (B : Graded K r) (I : IdealLattice K) : Alg S (Option (order K)) := do
  let _ ← .step [1919, 14, 5, 3] (1 : B.carrier)
  let ζ ← .step [1919, 14, 5, 4] (unity B.carrier)
  let deg ← .step [1919, 14, 5, 5, 1] (ζ.map fun z : order B.carrier =>
    (List.finRange r).findIdx fun i => B.coeff z i ≠ 0)
  let found ← bezout [1919, 14, 5, 5, 2] (r :: deg)
  if found.1 ≠ 1 then return none
  let α ← .step [1919, 14, 5, 5, 3]
    (List.zipWith (fun (z : order B.carrier) (a : ℤ) => z ^ (a % r).toNat) ζ found.2.tail).prod
  .step [1919, 14, 5, 5, 4] (some (divide (𝔟 • I.ideal) 1 (∑ i : Fin r, if (i : ℕ) = 1 then B.coeff α i else 0)))

/-- LS19, Algorithm 14.5, for `r ≥ 2`: from a short vector in `s ε ^ r + 𝔟 L ^ r` to `t` with a short vector in `t ε + 𝔟
L`. -/
@[expose] noncomputable def descend (L : IdealLattice K) (r : ℕ) (ε : K) (s : order K) : Alg S (Option (order K)) := do
  let q ← .step [1919, 14, 5, 1, 1] ((Submodule.span (order K) {ε}).toAddSubgroup.relIndex L.ideal.toAddSubgroup)
  let e ← .step [1919, 14, 5, 1, 2] ((generator (.span {(q : order K)}) L.ideal).getD 0)
  let u ← .step [1919, 14, 5, 1, 3] (Ring.inverse ε)
  let I ← .step [1919, 14, 5, 1, 4] (L.scale u)
  let w ← .step [1919, 14, 5, 1, 5] (I.weight ^ r)
  let β ← .step [1919, 14, 5, 1, 6] (e * u)
  let J ← .step [1919, 14, 5, 1, 7] fun i : Fin (r + 1) => (1 ⊔ .span _ {β ^ (i : ℕ)} : Submodule (order K) K)
  let ν ← shortIn (J (.last r), w) 𝔟 s
  degreeOne 𝔟 (graded J I.weight (ν.getD 0)) I

end

variable (K) in
open Classical in
/-- LS19, Algorithm 16.3: the set `S₀` and the sets `S_t`; these differ from `S₀`, as `h_𝔭(t) = 0` on `S_t`. The list
`h` holds each `t` with the numbers `h_𝔭(t)`, in the order of `M`. -/
@[expose] noncomputable def usable : Alg S (List (Ideal (order K)) × List (List (Ideal (order K)))) := do
  let minimal ← .step [1919, 16, 3, 1] (minSpec K)
  let β ← .step [1919, 16, 3, 2] (nearBound (minimal.map fun 𝔯 => finrank ℤ (order K ⧸ 𝔯)))
  let over ← mapA ((List.range (β + 1)).filter Nat.Prime) fun p => .step [1919, 16, 3, 3, 1] (maximalOver K p)
  let M ← .step [1919, 16, 3, 3, 2] over.flatten
  let marked ← .step [1919, 16, 3, 3, 3] (M.map fun 𝔭 => (𝔭, minimal.filter fun 𝔯 => 𝔯 ≤ 𝔭))
  let small ← .step [1919, 16, 3, 4, 1] ((List.range (smallBound n + 1)).filter Nat.Prime)
  let N ← .step [1919, 16, 3, 4, 2] (M.map fun 𝔭 => 𝔭.cardQuot - 1)
  let T ← .step [1919, 16, 3, 4, 3] (coprimeBase (small ++ N))
  let h ← .step [1919, 16, 3, 4, 4] (T.map fun t => (t, N.map (padicValNat t)))
  let S₀ ← .step [1919, 16, 3, 5, 1] (M.filter fun 𝔭 => 2 ∈ 𝔭)
  let T'' ← .step [1919, 16, 3, 5, 2] (h.filter fun t => t.1 ∉ small ∧ ∃ x ∈ M.zip t.2, x.1 ∈ S₀ ∧ 0 < x.2)
  if T'' = [] then return (S₀, [])
  let sets ← .step [1919, 16, 3, 6] (T''.map fun t => (minimal.map fun 𝔯 =>
    ((marked.zip t.2).find? fun m => m.2 = 0 ∧ 𝔯 ∈ m.1.2).elim ⊤ (·.1.1)).dedup).dedup
  return (S₀, sets)

/-- The number `k(𝔞)` of LS19, Definition 17.1, for `𝔞 = ∏ 𝔭 ^ t` over the `𝔭` in `P`. -/
@[expose] noncomputable def exponent (P : List (Ideal (order K))) (t : ℕ) : ℕ :=
  (P.map fun 𝔭 => (𝔭.cardQuot - 1) * ringChar (order K ⧸ 𝔭) ^ (t - 1)).foldr Nat.lcm 1

/-- The number `k(2 ^ (n + 1) A)` of LS19, Definition 17.1. -/
@[expose] noncomputable def twoExponent (S₀ : List (Ideal (order K))) : ℕ :=
  2 ^ (2 * n) * (S₀.map fun 𝔭 => 𝔭.cardQuot - 1).foldr Nat.lcm 1 / (S₀.map Submodule.cardQuot).prod

variable (K) in
/-- LS19, Algorithm 17.3: the triples `(𝔞, k(𝔞), f(𝔞))` for `𝔞 ≠ 𝔟`, the number `k(𝔟)`, and `k`. -/
@[expose] noncomputable def auxiliary : Alg S (List (Ideal (order K) × ℕ × ℤ) × ℕ × ℕ) := do
  let sets ← usable K
  let U ← .step [1919, 17, 3, 2, 1] (sets.2.map fun P => ((P.map (· ^ (n * (n + 1)))).prod, exponent P (n * (n + 1))))
  let k₂ ← .step [1919, 17, 3, 2, 2] (twoExponent sets.1)
  let found ← bezout [1919, 17, 3, 3] (k₂ :: U.map (·.2))
  return (List.zipWith (fun u f => (u.1, u.2, f)) U found.2.tail, k₂, found.1)

section
variable (𝔟 : Ideal (order K))

/-- LS19, Algorithm 17.5 (iii) for one ideal `𝔞`: the pair `(s_𝔞, g(𝔞))`, or "no". -/
@[expose] noncomputable def residue (L : IdealLattice K) (b : Fin (rank K) → K) (e₂ : K) (k₂ : ℕ)
    (𝔞 : Ideal (order K)) (k : ℕ) (f : ℤ) : Alg S (Option (order K × ℕ)) := do
  let e ← .step [1919, 17, 5, 3, 1] ((generator 𝔞 L.ideal).getD 0)
  let P ← power ![𝔞, 𝔟] L b ![e, e₂] k
  match ← shortIn P.lattice 𝔞 (P.point 0) with
  | none => return none
  | some ν =>
    let s ← .step [1919, 17, 5, 3, 2] (divide (𝔟 • P.lattice.ideal) (P.point 1) ν)
    let g ← .step [1919, 17, 5, 3, 3] (((f - 1) % k₂).toNat + 1)
    return some (s, g)

/-- LS19, Algorithm 17.5 (iii) for all ideals `𝔞 ≠ 𝔟`. -/
@[expose] noncomputable def residues (L : IdealLattice K) (b : Fin (rank K) → K) (e₂ : K) (k₂ : ℕ)
    (U : List (Ideal (order K) × ℕ × ℤ)) : Alg S (List (order K × ℕ) ⊕ Unit) :=
  forEachUntil U [] fun u found => do
    let found ← .step [1919, 17, 5, 3, 4] found
    match ← residue 𝔟 L b e₂ k₂ u.1 u.2.1 u.2.2 with
    | none => return .inr ()
    | some p => return .inl (found ++ [p])

open Classical in
/-- LS19, Algorithm 17.5 (v), (vi): does the coset `s e₂ ^ k + 𝔟 L ^ k` contain a short vector? -/
@[expose] noncomputable def hasShort (L : IdealLattice K) (b : Fin (rank K) → K) (e₂ : K) (k : ℕ) (s : order K) :
    Alg S Bool := do
  let P ← power ![𝔟] L b ![e₂] k
  let c ← .step [1919, 17, 5, 6, 1] (s * P.point 0)
  let w ← shortIn P.lattice 𝔟 c
  .step [1919, 17, 5, 6, 2] (w.elim false fun y => decide (P.lattice.Short y))

/-- LS19, Algorithm 17.5: `k`, `e₂` and `s` such that `s e₂ ^ k + 𝔟 L ^ k` contains a short vector, or "no". -/
@[expose] noncomputable def topCoset (L : IdealLattice K) (b : Fin (rank K) → K) :
    Alg S (Option (ℕ × K × order K)) := do
  let (U, k₂, k) ← auxiliary K
  let e₂ ← .step [1919, 17, 5, 2] ((generator (.span {(2 : order K)}) L.ideal).getD 0)
  match ← residues 𝔟 L b e₂ k₂ U with
  | .inr () => return none
  | .inl found =>
    let s ← .step [1919, 17, 5, 4] (prodPow 𝔟 found)
    if ← hasShort 𝔟 L b e₂ k s then return some (k, e₂, s) else return none

/-- LS19, Algorithm 18.1 (ii), one round: from `q` and `t` to `q / p` and the next `t`, or "no". -/
@[expose] noncomputable def lower (L : IdealLattice K) (b : Fin (rank K) → K) (e₂ : K) (p q : ℕ) (t : order K) :
    Alg S (ℕ × order K ⊕ Unit) := do
  let q ← .step [1919, 18, 1, 2, 1] (q / p)
  let P ← power ![𝔟] L b ![e₂] q
  match ← descend 𝔟 P.lattice p (P.point 0) t with
  | none => return .inr ()
  | some t => return .inl (q, t)

/-- LS19, Algorithm 18.1 (ii): the rounds for the prime factors of `k`. -/
@[expose] noncomputable def lowerAll (L : IdealLattice K) (b : Fin (rank K) → K) (e₂ : K) (k : ℕ) (s : order K) :
    Alg S (ℕ × order K ⊕ Unit) := do
  let primes ← .step [1919, 18, 1, 2, 2] k.primeFactorsList
  forEachUntil primes (k, s) fun p state => do
    let state ← .step [1919, 18, 1, 2, 3] state
    lower 𝔟 L b e₂ p state.1 state.2

end

/-- LS19, Algorithm 18.1: a short vector of an invertible lattice over a connected order, or "no". The reduced basis of
the input and the ideal `𝔟` of Algorithms 14.5, 17.3 and 17.5 are computed first. -/
@[expose] noncomputable def shortConnected (L : IdealLattice K) : Alg S (Option K) := do
  let b ← reduced L
  let 𝔟 ← .step [1919, 17, 3, 2, 3] (twoIdeal K)
  match ← topCoset 𝔟 L b with
  | none => return none
  | some (k, e₂, s) =>
    match ← lowerAll 𝔟 L b e₂ k s with
    | .inr () => return none
    | .inl (_, t) => shortIn L 𝔟 (t * e₂)

variable (K) in
/-- An idempotent `e` and a lattice over `e A`. -/
abbrev Summand : Type := Σ e : order K, IdealLattice (factor e).carrier

/-- It is held with the basis of `e A`, as elements of `A`. -/
noncomputable scoped instance : Enc (Summand K) :=
  ⟨fun p => enc (p.1, (fun j => (factor p.1).incl (basisQ (factor p.1).carrier j)), p.2)⟩

/-- LS19, Algorithm 18.6 (iii) for one part: a short vector of it is added to `z`. -/
@[expose] noncomputable def shortPart (p : Summand K) (z : K) : Alg S (K ⊕ Unit) := do
  let z ← .step [1919, 18, 6, 3, 1] z
  match ← shortConnected p.2 with
  | none => return .inr ()
  | some y => return .inl (z + (factor p.1).incl y)

/-- LS19, Algorithm 18.6 (ii), (iii): a short vector of an invertible lattice, or "no". -/
@[expose] noncomputable def shortVector (L : IdealLattice K) : Alg S (Option K) := do
  let E ← .step [1919, 18, 6, 2, 1] (idempotents K)
  let parts : List (Summand K) ← .step [1919, 18, 6, 2, 2] (E.map fun e => ⟨e, (factor e).lattice L⟩)
  let sum ← forEachUntil parts (0 : K) shortPart
  .step [1919, 18, 6, 3, 2] sum.getLeft?

open Classical in
/-- LS19, Algorithm 10.10: `e₂` and the lattice `L_(I,1/z)`, which `a ↦ a e₂` maps onto the given one, or "no".
`T` is the inverse of the matrix `Tr(α_i α_j)`. -/
@[expose] noncomputable def realize {x : Eight.CMData} (X : Input x)
    (T : Matrix (Fin (rank X.carrier)) (Fin (rank X.carrier)) ℚ) :
    Alg S (Option ((Fin x.m → ℚ) × IdealLattice X.carrier)) := do
  if ← .step [1919, 10, 10, 1] (decide (x.m ≠ rank X.carrier)) then return none
  match ← .step [1919, 10, 10, 2] (generator (.span {(2 : order X.carrier)}) X.lattice) with
  | none => return none
  | some e =>
    let I ← .step [1919, 10, 10, 3]
      (X.lattice.comap ((LinearMap.toSpanSingleton X.carrier _ e).restrictScalars (order X.carrier)))
    let z ← .step [1919, 10, 10, 4]
      ((basisQ X.carrier).equivFun.symm (T *ᵥ fun i => (ratM x.G).bilin (basisQ X.carrier i • e) e))
    .step [1919, 10, 10, 5] (if I * conjugate I * .span _ {z} = 1 then some (e, (I, Ring.inverse z)) else none)

/-- LS19, Algorithm 18.6: an isomorphism of the lattice onto the standard one, or "none". The output is the inverse of
the map `a ↦ a z` that the algorithm finds, in the basis `b` of the input. -/
@[expose] noncomputable def toStandard {x : Eight.CMData} (X : Input x) (b : Fin x.n → X.carrier)
    (T : Matrix (Fin (rank X.carrier)) (Fin (rank X.carrier)) ℚ) : Alg S (Option (Matrix (Fin x.n) (Fin x.m) ℚ)) := do
  match ← realize X T with
  | none => return none
  | some (e, L) =>
    match ← shortVector L with
    | none => return none
    | some z => .step [1919, 18, 6, 3, 3] (some (pinv (of fun i k => ((b k * z) • e) i)))

/-- LS19, Theorem 1.5. Section 3: the Gram matrix of `A`, the LLL algorithm, the tables for the reduced basis (which
the element `1` carries), the coordinates of the given basis in it and the inverse of the matrix of the trace form;
then Algorithm 18.6, which reduces the basis of each part of the lattice. -/
@[expose] noncomputable def isomorphism (x : Eight.CMData) : Alg S (Option (Matrix (Fin x.n) (Fin x.m) ℚ)) := do
  let Γ ← .step [1919, 3, 0, 1] (gramOf x.table x.bar)
  let U ← lllTextInt Γ
  let held ← .step [1919, 3, 0, 2]
    ((1 : (input x U).carrier), (input x U).basis, (Algebra.traceMatrix ℚ (basisQ (input x U).carrier))⁻¹)
  toStandard (input x U) held.2.1 held.2.2

end QL.LS
