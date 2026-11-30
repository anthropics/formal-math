/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.Lattice.PT18
public import QLStatement.P01.Text.Five.Sharp
public import PaperDetails.P01.Splitting

/-! TRUSTED; no machine here. The algorithms of Section 39 of paper 1: Proposition 39.3, Theorems 31.1, 31.2 (b) and
39.6, Corollary 39.8 and Remark 39.9. -/

public section

namespace QL.Eight

open Matrix QL.Pair Alg Module
open Lagrange (squaresSig)
open scoped Kronecker Pointwise

/-! ## The lattice `J(L, N)` -/

section
variable {ι ι' κ : Type}

/-- The eight components of `V^8 = V^4 × V^4`. -/
abbrev Oct : Type := Fin 4 ⊕ Fin 4

/-- `X^(8)` -/
@[expose] def eight (X : Matrix ι' ι ℚ) : Matrix (Oct × ι') (Oct × ι) ℚ := (1 : Matrix Oct Oct ℚ) ⊗ₖ X

/-- `X ↦ X^(8)` as a homomorphism of groups. -/
@[expose] def eightHom (ι : Type) : Matrix ι ι ℚ →ₗ[ℤ] Matrix (Oct × ι) (Oct × ι) ℚ where
  toFun := eight
  map_add' := kronecker_add 1
  map_smul' c X := by ext; simp [eight, mul_left_comm]

/-- A left inverse of `X ↦ X^(8)`: the first diagonal block. -/
@[expose] def corner (Y : Matrix (Oct × ι') (Oct × ι) ℚ) : Matrix ι' ι ℚ := Y.submatrix (.inl 0, ·) (.inl 0, ·)

/-- The component `y_a`. -/
@[expose] def comp (y : κ × ι → ℚ) (a : κ) : ι → ℚ := fun i => y (a, i)

/-- `N^κ` -/
@[expose] def power (κ : Type) (N : Submodule ℤ (ι → ℚ)) : Submodule ℤ (κ × ι → ℚ) where
  carrier := {y | ∀ a, comp y a ∈ N}
  zero_mem' _ := N.zero_mem
  add_mem' ha hb a := N.add_mem (ha a) (hb a)
  smul_mem' c _ ha a := N.smul_mem c (ha a)

variable [Fintype ι] [DecidableEq ι]

/-- `1 ⊗ E_ab` -/
@[expose]
def unit (ι : Type) [DecidableEq ι] (a b : Oct) : Matrix (Oct × ι) (Oct × ι) ℚ := single a b 1 ⊗ₖ (1 : Matrix ι ι ℚ)

/-- `x ↦ (x, x Q)` -/
@[expose] def graph (ι : Type) [DecidableEq ι] (Q : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Oct × ι) (Fin 4 × ι) ℚ :=
  fromRows 1 (Q.map (↑))ᵀ ⊗ₖ (1 : Matrix ι ι ℚ)

open Classical in
/-- Definition 39.1: `det N`, the Gram determinant of the integral lattice `N`, taken in some basis. -/
@[expose] noncomputable def discr (S : Matrix ι ι ℚ) (N : Submodule ℤ (ι → ℚ)) : ℕ :=
  if h : ∃ e : Fin (Fintype.card ι) → ι → ℚ, IsBasis e N ℚ then (gramOn S.bilin h.choose).det.num.natAbs else 0

/-- Definition 39.1: `J(L, N) = N^8 + {(x, x Q) : x ∈ (L^♯)^4}`. For an integral lattice `Λ`, `Λ^♮` is `hull S Λ Λ
Q`. -/
@[expose]
def hull (S : Matrix ι ι ℚ) (L N : Submodule ℤ (ι → ℚ)) (Q : Matrix (Fin 4) (Fin 4) ℤ) : Submodule ℤ (Oct × ι → ℚ) :=
  power Oct N ⊔ act (graph ι Q) (power (Fin 4) (sharp S L))

/-- `{X ∈ 𝔮 : X^† ∈ 𝔮}` -/
@[expose] noncomputable def both (S : Matrix ι ι ℚ) (q : Submodule ℤ (Matrix ι ι ℚ)) : Submodule ℤ (Matrix ι ι ℚ) where
  carrier := {X | X ∈ q ∧ adj S X ∈ q}
  zero_mem' := ⟨q.zero_mem, by simp [adj]⟩
  add_mem' {a b} ha hb := ⟨q.add_mem ha.1 hb.1, by
    rw [adj, transpose_add, mul_add, add_mul]; exact q.add_mem ha.2 hb.2⟩
  smul_mem' c a ha := ⟨q.smul_mem c ha.1, by
    rw [adj, transpose_smul, mul_smul_comm, smul_mul_assoc]; exact q.smul_mem c ha.2⟩

/-- Proposition 39.5: `𝔮^♮ = {X^(8) : X ∈ 𝔮, X^† ∈ 𝔮}`. -/
@[expose] noncomputable def natural (S : Matrix ι ι ℚ) (q : Submodule ℤ (Matrix ι ι ℚ)) :
    Submodule ℤ (Matrix (Oct × ι) (Oct × ι) ℚ) := (both S q).map (eightHom ι)

/-- The members of `Oct`. -/
@[expose] def octs : List Oct := (List.finRange 4).map .inl ++ (List.finRange 4).map .inr

/-- The 64 sets `{1 ⊗ E_ab}`, as lists. -/
@[expose] def unitLists (ι : Type) [DecidableEq ι] : List (List (Matrix (Oct × ι) (Oct × ι) ℚ)) :=
  (octs ×ˢ octs).map fun p => [unit ι p.1 p.2]

/-- Proposition 39.5: `Ω^♮`, as lists. -/
@[expose] noncomputable def natLists (S : Matrix ι ι ℚ) (Ω : List (List (Matrix ι ι ℚ))) :
    List (List (Matrix (Oct × ι) (Oct × ι) ℚ)) :=
  Ω.map (List.map eight) ++ (Ω.filter (·.dedup.length = 1)).map (List.map fun ω => eight (adj S ω)) ++ unitLists ι

/-- The numbers `dim 𝔮_j / 𝔮_(j+1)` for a list `𝔮_0, …, 𝔮_(j₀)`. -/
@[expose] noncomputable def dims (q : List (Submodule ℤ (Matrix ι ι ℚ))) : List ℕ :=
  (List.range (q.length - 1)).map fun j => dimTwo (q.getD j ⊥) (q.getD (j + 1) ⊥)

/-! ## Proposition 39.3 -/

/-- Left multiplication by the quaternion `α₁ + α₂ i + α₃ j + α₄ k` in the basis `1, i, j, k`. -/
@[expose] def quat {R : Type*} [CommRing R] (α : Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  !![α 0, -α 1, -α 2, -α 3; α 1, α 0, -α 3, α 2; α 2, α 3, α 0, -α 1; α 3, -α 2, α 1, α 0]

/-- The number `⌈lg (1 / ε)⌉` of executions. -/
@[expose] def squaresRuns (ε : ℚ) : ℕ := Nat.clog 2 ⌈1 / ε⌉₊

/-- The matrix of left multiplication by a quaternion of norm `n - 1`. A call is one execution of the algorithm of
[PT18], Section 4, for at most `2 t` steps. -/
@[expose] def squares (n : ℕ) (ε : ℚ) : Alg squaresSig (Option (Matrix (Fin 4) (Fin 4) ℤ)) :=
  if n = 1 then .step [39, 3, 0] (some (quat 0)) else do
    let o ← (Alg.ask (S := squaresSig) (n - 1)).tries (squaresRuns ε)
    Alg.step [39, 3, 2] (o.map fun x => quat (Quaternion.equivTuple ℤ x))

/-- A family of `8r` vectors of `V^8`. -/
abbrev Frame (ι : Type) [Enumeration ι] : Type := Fin (Enumeration.card (Oct × ι)) → Oct × ι → ℚ

/-- The matrix `Q`, a basis of `J`, a full-rank set in `J^♯`. -/
abbrev HullOut (ι : Type) [Enumeration ι] : Type := Matrix (Fin 4) (Fin 4) ℤ × Frame ι × Frame ι

/-- The input of Proposition 39.3, with the name of its type of coordinates. -/
structure HullQuery where
  ix : Ix
  S : Matrix ix.T ix.T ℚ
  (L N : Submodule ℤ (ix.T → ℚ))
  ε : ℚ

/-- The answer is "failure", or `Q`, a basis of `J` and a full-rank set in `J^♯`. -/
@[expose, reducible] def hullSig : Interface := ⟨HullQuery, fun q => Option (HullOut q.ix.T)⟩

/-- The oracles: short dual vectors and four squares. -/
abbrev Pre : Interface := dualSig ⊞ squaresSig

variable [Enumeration ι] (S : Matrix ι ι ℚ) (L N : Submodule ℤ (ι → ℚ)) (ε : ℚ) in
/-- Proposition 39.3: the algorithm of the proof. -/
@[expose] noncomputable def hullAlg [Enc ι] : Alg Pre (Option (HullOut ι)) := do
  let d ← Alg.step [39, 3, 1] (discr S N)
  (squares d (ε / 2)).inr.andThen fun Q => do
    let e : Frame ι ← Alg.step [39, 3, 3] (rankBasis _ (hull S L N Q))
    let G ← Alg.step [39, 3, 4] ((gramOn (eight S).bilin e).map Rat.num)
    let o ← (ask (S := dualSig) ⟨_, G, ε / 2⟩).inl
    Alg.step [39, 3, 5] (o.map fun X => (Q, e, ratM X * (ratM G)⁻¹ * of e))

/-! ## Theorem 39.6 -/

/-- The parameters and the input of the circuit of Theorem 36.3, for `J = Λ^♮`, `Ω = Ω^♮`, their ring `r` and the
chain `q`. -/
@[expose] noncomputable def natQuery [Enumeration ι] (S : Matrix ι ι ℚ) (J : Submodule ℤ (Oct × ι → ℚ))
    (Ω : List (List (Matrix (Oct × ι) (Oct × ι) ℚ))) (r : Submodule ℤ (Matrix (Oct × ι) (Oct × ι) ℚ))
    (q : List (Submodule ℤ (Matrix (Oct × ι) (Oct × ι) ℚ))) (v : Frame ι) :
    GenQuery (Enumeration.card (Oct × ι)) (Oct × ι) :=
  let e : Frame ι := rankBasis _ J
  { D := finrank ℤ r, D₂ := dimTwo r (q.getD 0 ⊥), μ := (dims q).map (max 1), R₁sq := (96 * Fintype.card ι) ^ 2
    Rsq := (96 * Fintype.card ι) ^ 4, S := eight S, L := J, N := J, Ω := Ω, chain := q, v := v, v' := v
    b := e, b' := e }

/-- The input of Theorem 39.6, with the name of its type of coordinates. -/
structure AnyQuery where
  ix : Ix
  S : Matrix ix.T ix.T ℚ
  Λ : Submodule ℤ (ix.T → ℚ)
  Ω : List (List (Matrix ix.T ix.T ℚ))
  chain : List (Submodule ℤ (Matrix ix.T ix.T ℚ))
  Q : Matrix (Fin 4) (Fin 4) ℤ
  v : Frame ix.T
  ε : ℚ

/-- The answer is a list of matrices. -/
@[expose, reducible] def anySig : Interface := ⟨AnyQuery, fun q => List (Matrix q.ix.T q.ix.T ℚ)⟩

/-- The name of `Oct × I`. -/
abbrev octIx (I : Ix) : Ix := .prod (.sum (.fin 4) (.fin 4)) I

/-- Theorem 39.6: the algorithm of the proof. -/
@[expose] noncomputable def anyGens (I : Ix) (S : Matrix I.T I.T ℚ) (Λ : Submodule ℤ (I.T → ℚ))
    (Ω : List (List (Matrix I.T I.T ℚ))) (q : List (Submodule ℤ (Matrix I.T I.T ℚ))) (Q : Matrix (Fin 4) (Fin 4) ℤ)
    (v : Frame I.T) (ε : ℚ) : Alg genSig (List (Matrix I.T I.T ℚ)) := do
  let q' ← .step [39, 6, 1] (q.map (natural S))
  let J ← .step [39, 6, 2] (hull S Λ Λ Q)
  let Ω' ← .step [39, 6, 3] (natLists S Ω)
  let r ← .step [39, 6, 4] (rr J J (endStr Ω'))
  let x ← .step [39, 6, 5] (natQuery S J Ω' r q' v)
  let l ← repeated [39, 6, 6] ε (· ++ ·) (ask (S := genSig) (x.call (octIx I)))
  .step [39, 6, 7] (l.map corner)

/-! ## Theorems 31.2 (b) and 31.1 -/

variable [Enumeration ι] (S : Matrix ι ι ℚ) (L N : Submodule ℤ (ι → ℚ))

/-- A positive integer `a` with `a b(L, N) ⊆ ℤ`. -/
@[expose] noncomputable def denominator : ℕ := ∏ i, ∏ j, (S.bilin (zBasis L i) (zBasis N j)).den

/-- The parameters and the input of the decomposition circuit, for the pair `J ⊆ J' = J^♯` and `Ω^♮`; `e` is the basis
of `J`. -/
@[expose] noncomputable def splitQuery (J J' : Submodule ℤ (Oct × ι → ℚ)) (e v : Frame ι) :
    GenQuery (Enumeration.card (Oct × ι)) (Oct × ι) :=
  { D := Fintype.card ι ^ 2, D₂ := Fintype.card ι ^ 2, μ := [], R₁sq := (96 * Fintype.card ι) ^ 2
    Rsq := (96 * Fintype.card ι) ^ 4, S := eight S, L := J', N := J, Ω := unitLists ι
    chain := [(2 : ℤ) • rr J' J (endStr (unitLists ι))], v := v, v' := v, b := rankBasis _ J', b' := e }

/-- `p L` from `P = p^(8) J^♯`: the `y ∈ L` with `(y, 0, …, 0) ∈ P`. -/
@[expose] def back (P : Submodule ℤ (Oct × ι → ℚ)) : Submodule ℤ (ι → ℚ) :=
  L ⊓ P.comap (((1 : Matrix (Oct × ι) (Oct × ι) ℚ).submatrix id (.inl 0, ·)).mulVecLin.restrictScalars ℤ)

end

/-- The oracles: the algorithm of Proposition 39.3 and the decomposition circuit. -/
abbrev Dec : Interface := hullSig ⊞ split2Sig

/-- The call to the algorithm of Proposition 39.3, with the form `S` in place of `b`. -/
abbrev hullCall (q : PairQuery) (S : Matrix (Fin q.r) (Fin q.r) ℚ) : HullQuery := ⟨.fin q.r, S, q.L, q.N, q.ε / 2⟩

/-- Theorem 31.2 (b): the algorithm of the proof; `J` is the lattice with the basis that Proposition 39.3 returns. -/
@[expose] noncomputable def summands (q : PairQuery) : Alg Dec (List (Submodule ℤ (Fin q.r → ℚ))) := do
  let a ← .step [31, 2, 2, 1] (denominator q.S q.L q.N)
  let S ← .step [31, 2, 2, 2] ((a : ℚ) • q.S)
  match ← (ask (S := hullSig) (hullCall q S)).inl with
  | none => return []
  | some x =>
    let J ← .step [31, 2, 2, 3] (Submodule.span ℤ (Set.range x.2.1))
    let J' ← .step [31, 2, 2, 4] (Pair.sharp (eight S) J)
    let c ← .step [31, 2, 2, 5] (splitQuery S J J' x.2.1 x.2.2, UnaryNumber.mk (kOf q.L q.N))
    let l ← (repeated [31, 2, 2, 6] (q.ε / 2) longer
      (ask (S := split2Sig) (c.1.call (octIx (.fin q.r)), c.2.n))).inr
    .step [31, 2, 2, 7] (l.map (back q.L))

section
variable {m : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) (l : List (Submodule ℤ (Fin m → ℚ)))

/-- The summands, and the orthogonal complement of their sum in `ℤ^m`. (If they span the space, it is `0` and
contributes no column.) -/
@[expose] def parts : List (Submodule ℤ (Fin m → ℚ)) := l ++ [ℤ^m ⊓ G.bilin.perp (l.foldr (· ⊔ ·) ⊥)]

/-- Bases of the parts, each vector with the number of its part. -/
@[expose] noncomputable def columns : List ((Fin m → ℚ) × ℕ) :=
  (parts G l).zipIdx.flatMap fun P => (List.ofFn (zBasis P.1)).map (·, P.2)

/-- The matrix `U` with these columns. -/
@[expose] noncomputable def blocksOf : Blocks m :=
  let c := columns G l
  (of fun i j => ((c.getD j (0, 0)).1 i).num, fun j => (c.getD j (0, 0)).2)

end

/-- Theorem 31.1: the algorithm of the proof. -/
@[expose] noncomputable def decompose (q : GramQuery) : Alg summandsSig (Blocks q.m) := do
  let L ← .step [31, 1, 1] ℤ^q.m
  let l ← ask (S := summandsSig) ⟨q.m, q.G, L, L, q.ε⟩
  .step [31, 1, 2] (blocksOf q.G l)

/-! ## Corollary 39.8 -/

/-- Definition 39.7: `A` is connected if it has exactly two idempotents, `0` and `1`. -/
structure IsConnected (A : Type) [CommRing A] : Prop where
  ne : (0 : A) ≠ 1
  idem : ∀ e : A, e * e = e → e = 0 ∨ e = 1

/-- The answer is an isomorphism onto the standard `A`-lattice, or "none". -/
@[expose, reducible] def lsSig : Interface := ⟨CMData, fun x => Option (Matrix (Fin x.n) (Fin x.m) ℚ)⟩

/-- The input of Corollary 39.8. -/
structure CMQuery extends CMData where
  ε : ℚ

instance : Enc CMQuery := ⟨fun q => enc (q.toCMData, q.ε)⟩

/-- `u = m / n` -/
abbrev CMQuery.u (q : CMQuery) : ℕ := q.m / q.n

/-- The answer is a map `Λ → A^u`. -/
@[expose, reducible] def standardSig : Interface := ⟨CMQuery, fun q => Matrix (Fin q.u × Fin q.n) (Fin q.m) ℚ⟩

/-- The algorithms of Proposition 39.3 and Theorem 39.6, as oracles. -/
abbrev Gen : Interface := hullSig ⊞ anySig

namespace CMData

variable (x : CMData) (p : Matrix (Fin x.m) (Fin x.m) ℚ)

/-- The sets `{ω}`. -/
@[expose] def lists : List (List (Matrix (Fin x.m) (Fin x.m) ℚ)) := List.ofFn fun k => [ratM (x.mul k)]

/-- A basis of `P = p Λ`, as columns. -/
@[expose]
noncomputable def basis : Matrix (Fin x.m) (Fin (finrank ℤ (act p (integerVectors _)))) ℚ :=
  (of (zBasis (act p (integerVectors _))))ᵀ

/-- This basis, its Gram matrix, and the matrix that gives the coordinates of `p y` in it. -/
@[expose] noncomputable def frame :=
  let B := x.basis p
  let G := Bᵀ * ratM x.G * B
  (B, G, G⁻¹ * Bᵀ * ratM x.G)

/-- The data of the `A`-lattice with the basis `B`, its Gram matrix `G` and the matrix `T` of the coordinates. -/
@[expose, reducible] def part {r : ℕ} (B : Matrix (Fin x.m) (Fin r) ℚ) (G : Matrix (Fin r) (Fin r) ℚ)
    (T : Matrix (Fin r) (Fin x.m) ℚ) : CMData :=
  { x with m := r, G := G.map Rat.num, mul := fun k => (T * ratM (x.mul k) * B).map Rat.num }

end CMData

/-- The call to the algorithm of Proposition 39.3, for `N = L = Λ`. -/
abbrev CMQuery.hullCall (q : CMQuery) : HullQuery := ⟨.fin q.m, ratM q.G, integerVectors _, integerVectors _, q.ε / 2⟩

/-- The call to the algorithm of Theorem 39.6, for the chain that consists of `c`. -/
abbrev CMQuery.chainCall (q : CMQuery) (c : Submodule ℤ (Matrix (Fin q.m) (Fin q.m) ℚ)) (x : HullOut (Fin q.m)) :
    AnyQuery := ⟨.fin q.m, ratM q.G, integerVectors _, q.lists, [c], x.1, x.2.2, q.ε / 2⟩

/-- The component `φ_p p`. The query is recorded and then named again, as the type of the answer depends on it. -/
@[expose] noncomputable def CMData.component (x : CMData) (p : Matrix (Fin x.m) (Fin x.m) ℚ) :
    Alg lsSig (Matrix (Fin x.n) (Fin x.m) ℚ) := do
  let (B, G, T) ← .step [39, 8, 4, 1] (x.frame p)
  let _ ← .step [39, 8, 4, 2] (x.part B G T)
  let φ ← ask (S := lsSig) (x.part B G T)
  .step [39, 8, 5] (φ.getD 0 * T)

/-- Corollary 39.8: the algorithm of the proof; the map `0` is returned on "failure". -/
@[expose] noncomputable def standard (q : CMQuery) : Alg (Gen ⊞ lsSig) (Matrix (Fin q.u × Fin q.n) (Fin q.m) ℚ) := do
  match ← (ask (S := hullSig) q.hullCall).inl.inl with
  | none => return 0
  | some x =>
    let c ← .step [39, 8, 1] ((2 : ℤ) • rr (integerVectors _) (integerVectors _) (endStr q.lists))
    let g ← (ask (S := anySig) (q.chainCall c x)).inr.inl
    let h ← .step [39, 8, 2] (halves g)
    let lists ← .step [39, 8, 3] (h.scanl splitBy [])
    let f ← (mapA (lists.getLastD []) q.component).inr
    .step [39, 8, 6] (of fun k j => f.getD k.1 0 k.2 j)

/-! ## Remark 39.9 -/

/-- `X` on each of `u` components. -/
@[expose]
def copies (u : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℚ →+* Matrix (Fin u × ι) (Fin u × ι) ℚ where
  toFun X := (1 : Matrix (Fin u) (Fin u) ℚ) ⊗ₖ X
  map_one' := one_kronecker_one
  map_mul' X Y := by rw [← mul_kronecker_mul, Matrix.one_mul]
  map_zero' := kronecker_zero _
  map_add' := kronecker_add _

section
variable {n u : ℕ} {κ : Type} (table : Fin n → Matrix (Fin n) (Fin n) ℤ) (bar : Matrix (Fin n) (Fin n) ℤ)
  (H : Matrix (Fin u) (Fin u) (Fin n → ℚ)) (g : κ → Fin u × Fin n → ℚ)

/-- Multiplication by the element with the coordinates `a`. -/
@[expose] def mulBy (a : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ := ∑ k, a k • ratM (table k)

/-- The products of the generators `a i j` of the ideals of a pseudo-basis with its vectors `e i`. -/
@[expose] noncomputable def pseudoGens {r : Type} (a : r → κ → Fin n → ℚ) (e : r → Fin u × Fin n → ℚ) (p : r × κ) :
    Fin u × Fin n → ℚ := copies u _ (mulBy table (a p.1 p.2)) *ᵥ e p.1

/-- The matrix of `Tr h` on `K^u`. -/
@[expose] def traceGram : Matrix (Fin u × Fin n) (Fin u × Fin n) ℚ :=
  of fun p q => (ratM (table p.2) * mulBy table (H p.1 q.1) * mulBy table fun l => bar l q.2).trace

/-- The group that the `b_k g_j` generate. -/
@[expose] noncomputable def genLattice : Submodule ℤ (Fin u × Fin n → ℚ) :=
  .span ℤ (Set.range fun p : Fin n × κ => copies u _ (ratM (table p.1)) *ᵥ g p.2)

/-- Its basis, as columns. -/
@[expose] noncomputable def genBasis : Matrix (Fin u × Fin n) (Fin (finrank ℤ (genLattice table g))) ℚ :=
  (of (zBasis (genLattice table g)))ᵀ

/-- This basis, and the matrix that gives the coordinates in it. -/
@[expose] noncomputable def genFrame :=
  let B := genBasis table g
  (B, (Bᵀ * B)⁻¹ * Bᵀ)

/-- Remark 39.9: the Gram matrix over `ℤ` of `Tr h` and the matrices of the action of `A`, for the basis `B` and the
matrix `T` of the coordinates. -/
@[expose, reducible]
def cmDataOf {r : ℕ} (B : Matrix (Fin u × Fin n) (Fin r) ℚ) (T : Matrix (Fin r) (Fin u × Fin n) ℚ) :
    CMData where
  n := n
  table := table
  bar := bar
  m := r
  G := (Bᵀ * traceGram table bar H * B).map Rat.num
  mul k := (T * copies u _ (ratM (table k)) * B).map Rat.num

end

/-- The multiplication table of `b` and a pseudo-basis `(𝔞_i, e_i)`: `k` generators of each ideal, and the vectors. For
a pseudo-Gram matrix the `e_i` are the unit vectors. -/
structure PseudoBasis where
  (n u k : ℕ)
  table : Fin n → Matrix (Fin n) (Fin n) ℤ
  a : Fin u → Fin k → Fin n → ℚ
  e : Fin u → Fin u × Fin n → ℚ

instance encPseudoBasis : Enc PseudoBasis :=
  ⟨fun x => enc (UnaryNumber.mk x.n, UnaryNumber.mk x.u, UnaryNumber.mk x.k, x.table, x.a, x.e)⟩

/-- The multiplication table of `b` and the matrix of `x ↦ x̄`; the matrix of `h`, generators of the module `M`,
and `ε`. -/
structure ModuleQuery where
  (n u k : ℕ)
  table : Fin n → Matrix (Fin n) (Fin n) ℤ
  bar : Matrix (Fin n) (Fin n) ℤ
  H : Matrix (Fin u) (Fin u) (Fin n → ℚ)
  g : Fin k → Fin u × Fin n → ℚ
  ε : ℚ

instance encModuleQuery : Enc ModuleQuery :=
  ⟨fun q => enc (UnaryNumber.mk q.n, UnaryNumber.mk q.u, UnaryNumber.mk q.k, q.table, q.bar, q.H, q.g, q.ε)⟩

/-- The input of Corollary 39.8, for the basis `B` and the matrix `T` of the coordinates. -/
abbrev ModuleQuery.callIn (q : ModuleQuery) {r : ℕ} (B : Matrix (Fin q.u × Fin q.n) (Fin r) ℚ)
    (T : Matrix (Fin r) (Fin q.u × Fin q.n) ℚ) : CMQuery := ⟨cmDataOf q.table q.bar q.H B T, q.ε⟩

/-- The input of Corollary 39.8 for `M`. -/
noncomputable abbrev ModuleQuery.call (q : ModuleQuery) : CMQuery :=
  q.callIn (genFrame q.table q.g).1 (genFrame q.table q.g).2

/-- The conversion of the input alone: the first two lines of `moduleLip`. -/
@[expose] noncomputable def ModuleQuery.convert (q : ModuleQuery) : Alg noInterface CMQuery := do
  let b ← .step [39, 9, 1] (genFrame q.table q.g)
  .step [39, 9, 2] (q.callIn b.1 b.2)

/-- The answer: the images of the generators, as columns. -/
@[expose, reducible]
noncomputable def moduleSig : Interface := ⟨ModuleQuery, fun q => Matrix (Fin q.call.u × Fin q.n) (Fin q.k) ℚ⟩

/-- Remark 39.9: the input is converted, and the algorithm of Corollary 39.8 is executed. The query is recorded and then
named again, as the type of the answer depends on it. -/
@[expose] noncomputable def moduleLip (q : ModuleQuery) : Alg standardSig (moduleSig.Answer q) := do
  let b ← .step [39, 9, 1] (genFrame q.table q.g)
  let _ ← .step [39, 9, 2] (q.callIn b.1 b.2)
  let φ ← Alg.ask (S := standardSig) (q.callIn b.1 b.2)
  .step [39, 9, 3] (φ * (b.2 * (of q.g)ᵀ))

end QL.Eight
