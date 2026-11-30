/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.WordBits
public import QLStatement.P01.Keys.Search
public import QLStatement.P01.Text.Decoding.Lists

/-! TRUSTED; no machine here. The algorithms of Section 12 of paper 1, for Module-LWE: Corollary 12.2, Theorems C and
9.1; how their inputs are read and their outputs are written. The lines `[0, 3, ·]` are those of Theorem C and its
proof. -/

public section

namespace QL.MLWE

open Matrix Negacyclic

/-! ## The lattice `Λ_A^ω` in coordinates (text after Definition 12.1) -/

section
variable {n q d m : ℕ} [NeZero n]

/-- The representative with coefficients in `[0, q)`. -/
@[expose] noncomputable def liftQ (x : NegacyclicMod n q) : Negacyclic ℤ n :=
  ofCoefficients fun j => ((x.coefficients j).val : ℤ)

/-- The columns are `(f, Â f)` and `(0, q f')`. -/
@[expose] noncomputable def basisOf (q : ℕ) (Â : Matrix (Fin m) (Fin d) (Negacyclic ℤ n)) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) (Negacyclic ℤ n) := fromBlocks 1 0 Â (diagonal fun _ => (q : Negacyclic ℤ n))

/-- The basis of `Λ_A` over `R` for the representative with coefficients in `[0, q)`. -/
@[expose] noncomputable def basisR (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) (Negacyclic ℤ n) := basisOf q (A.map liftQ)

/-- The numbering of the basis vectors. -/
@[expose] def ix (d m n : ℕ) : Fin ((d + m) * n) ≃ (Fin d ⊕ Fin m) × Fin n :=
  ((finSumFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv).symm

/-- The coefficients of the basis vectors of `Λ_A` over `ℤ`, as columns. -/
@[expose] noncomputable def basisQ (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) :
    Matrix ((Fin d ⊕ Fin m) × Fin n) (Fin ((d + m) * n)) ℚ :=
  (expand ((basisR A).map toRat)).submatrix id (ix d m n)

variable (B : Matrix ((Fin d ⊕ Fin m) × Fin n) (Fin ((d + m) * n)) ℚ)

/-- The Gram matrix for `‖·‖_ω` of the basis `B = basisQ A`. -/
@[expose] noncomputable def gramA (ωsq : ℚ) : Matrix (Fin ((d + m) * n)) (Fin ((d + m) * n)) ℚ :=
  Bᵀ * diagonal (fun p => Sum.elim (fun _ => ωsq) (fun _ => 1) p.1) * B

/-- The matrix of `ζ` in this basis. -/
@[expose] noncomputable def zetaMat (d m n : ℕ) [NeZero n] : Matrix (Fin ((d + m) * n)) (Fin ((d + m) * n)) ℚ :=
  (expand (scalar _ (zeta ℚ n))).submatrix (ix d m n) (ix d m n)

/-- The coordinates of `t = (0, u)` in this basis. -/
@[expose] noncomputable def target (d : ℕ) (u : Fin m → NegacyclicMod n q) (l : Fin ((d + m) * n)) : ℚ :=
  Sum.elim (fun _ => 0) (fun i => ((liftQ (u i)).coefficients (ix d m n l).2 : ℚ) / q) (ix d m n l).1

/-- The element of `Λ_A` with the coordinates `x` in the basis `B = basisQ A`; its coefficients are integers. -/
@[expose] noncomputable def pointOf (x : Fin ((d + m) * n) → ℤ) : Fin d ⊕ Fin m → Negacyclic ℤ n :=
  fun i => ofCoefficients fun j => ((B *ᵥ fun l => (x l : ℚ)) (i, j)).num

/-- The solution that (12.1) attaches to the point with the coordinates `x`. -/
@[expose] noncomputable def solutionOf (u : Fin m → NegacyclicMod n q) (x : Fin ((d + m) * n) → ℤ) :
    (Fin d → Negacyclic ℤ n) × (Fin m → Negacyclic ℤ n) :=
  (fun j => pointOf B x (.inl j), fun i => liftQ (u i) - pointOf B x (.inr i))

/-- `Λ_A^ω` by the Gram matrix and the matrix of `ζ` in the basis `B = basisQ A`. -/
@[expose] noncomputable def givenA (ωsq : ℚ) : Given ((d + m) * n) := ⟨gramA B ωsq, zetaMat d m n⟩

/-- Pairs `(s, e)`. -/
abbrev Sol (n d m : ℕ) : Type := (Fin d → Negacyclic ℤ n) × (Fin m → Negacyclic ℤ n)

/-- The HNF basis of the sublattice `W` of `Λ_A`, which is given in the coordinates of `B = basisQ A`. -/
@[expose] noncomputable def basisPairs (W : Submodule ℤ (Fin ((d + m) * n) → ℤ)) : List (Sol n d m) :=
  (ModuleLattices.basisRows W).map fun x => (fun j => pointOf B x (.inl j), fun i => pointOf B x (.inr i))

/-- The outputs: a list of pairs, or a basis of a sublattice of `Λ_A^ω`. -/
abbrev Answer (n d m : ℕ) : Type := List (Sol n d m) ⊕ List (Sol n d m)

end

/-! ## The algorithms -/

/-- Proof of Theorem C (a): from `q`, `d`, `m`, `ω²`, `γ₀` and `η` a rational `ϱ²` with
`e^(-η/3) λ_q ≤ γ₀ ϱ ≤ e^(-η/4) λ_q`. -/
@[expose] def radiusTask : Common.Search (ℕ × ℕ × ℕ × ℚ × ℚ × ℚ) fun _ => ℚ where
  IsInstance _ := True
  IsSolution p R := ∀ x : ModuleLattices.Numbers, p = (x.q, x.d, x.m, x.ωsq, x.γ₀, x.η) → x.HasRadius √R

section
variable {n q d m : ℕ} [NeZero n] [radiusTask.Method] (A₁ : Matrix (Fin d) (Fin d) (NegacyclicMod n q))
  (u₁ : Fin d → NegacyclicMod n q) (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) (u : Fin m → NegacyclicMod n q)

/-- The first member of a list; `(0, 0)` for the empty list and for a sublattice. -/
@[expose] noncomputable def firstPair (y : Answer n d m) : Sol n d m := y.elim (·.headD 0) fun _ => 0

/-- The secrets `B (u₁ - s)` of the members `(s, e)` of a list, for `B = A₁⁻¹`. -/
@[expose] noncomputable def secretsOf (B : Matrix (Fin d) (Fin d) (NegacyclicMod n q)) (u₁ : Fin d → NegacyclicMod n q)
    (y : Answer n d m) :
    List (Fin d → NegacyclicMod n q) :=
  y.elim (·.map fun p => B *ᵥ (u₁ - reduceVector q p.1)) fun _ => []

/-- Corollary 12.2: the algorithm, given `ω²`, `J` and `R = ϱ²`. It is Construction 11.13 for `Λ_A^ω` and `t = (0, u)`,
followed by (12.1). -/
@[expose] noncomputable def solutions (ωsq : ℚ) (J : ℕ) (R : ℚ) : Alg filtSig (Answer n d m) := do
  let B ← Alg.step [12, 2, 0] (basisQ A)
  let X ← Alg.step [12, 2, 1] (givenA B ωsq)
  let t ← Alg.step [12, 2, 2] (target d u)
  let y ← decode n X t R J
  Alg.step [12, 2, 3] (y.map (·.map (solutionOf B u)) (basisPairs B))

/-- Theorem C (a): the algorithm, given `ω²`, `γ₀` and `η`. -/
@[expose] noncomputable def listDecode (ωsq γ₀ η : ℚ) : Alg filtSig (Answer n d m) := do
  let J ← searchJ γ₀
  let R ← Alg.step [0, 3, 1] (radiusTask.run (q, d, m, ωsq, γ₀, η))
  solutions A u ωsq J R

/-- Theorem 9.1: the algorithm, that of Theorem C (a) for `ω = 1`, `γ₀ = 21/10` and `η = 1/2`. -/
@[expose] noncomputable def searchText : Alg filtSig (Sol n d m) := do
  let y ← listDecode A u 1 (21 / 10) (1 / 2)
  Alg.step [9, 1, 1] (firstPair y)

/-- The algorithm of Theorem C (b), given the samples `(A₁, u₁)` and `(A, u)`. It returns the output of the algorithm of
part (a) for `-A A₁⁻¹` and `u - A A₁⁻¹ u₁`, and the secrets. -/
@[expose] noncomputable def secretsText (ωsq γ₀ η : ℚ) :
    Alg filtSig (Answer n d m × List (Fin d → NegacyclicMod n q)) := do
  let B ← Alg.step [0, 3, 2] A₁⁻¹
  let C ← Alg.step [0, 3, 3] (A * B)
  let x ← Alg.step [0, 3, 4] (-C, u - C *ᵥ u₁)
  let y ← listDecode x.1 x.2 ωsq γ₀ η
  let s ← Alg.step [0, 3, 5] (secretsOf B u₁ y)
  pure (y, s)

end

/-! ## Rows of coefficients and bits -/

section
variable {D m n : ℕ}

/-- A pair by its rows of coefficients. -/
@[expose] noncomputable def rowsOf [NeZero n] (p : Sol n D m) : Pair D m n :=
  (.of fun j => (p.1 j).coefficients, .of fun i => (p.2 i).coefficients)

/-- The output for one key. -/
@[expose] def keyBits (κ : ℕ) (p : Pair D m n) : List Bool := rowsBits κ (List.ofFn (pairRows p))

/-- The output for a list of keys. -/
@[expose] def listBits (κ : ℕ) (l : List (Pair D m n)) : List Bool :=
  rowsBits κ (1 :: l.flatMap fun p => List.ofFn (pairRows p))

end

/-- The algorithm `t` on the instance `(q, A, b)` that the bits `x` spell; nothing is written if `q < 2`. -/
@[expose] noncomputable def onInstance (a κ D m : ℕ)
    (t : ∀ q : ℕ, Matrix (Fin m) (Fin D) (NegacyclicMod (2 ^ a) q) → (Fin m → NegacyclicMod (2 ^ a) q) →
      Alg filtSig (List Bool)) (x : List Bool) : Alg filtSig (List Bool) :=
  let q := matAt κ x 0 1 1 0 0
  if 2 ≤ q then t q.toNat (matOfRows q.toNat (matAt κ x 1 (m * D) (2 ^ a)))
    (reduceVector q.toNat (Negacyclic.ofRows (matAt κ x (1 + m * D * 2 ^ a) m (2 ^ a))))
  else .pure []

/-- The algorithm of Theorem 9.1 with a filtration oracle, on the bits `x` of the input; its output is written as a
key. -/
@[expose] noncomputable def search [radiusTask.Method] (a κ D m : ℕ) : List Bool → Alg filtSig (List Bool) :=
  onInstance a κ D m fun _ A u => (searchText A u).bind fun p => .pure (keyBits κ (rowsOf p))

end QL.MLWE

namespace QL.ModuleLattices

open MLWE
open Negacyclic (reduceVector)

section
variable {n q d m l : ℕ} [NeZero n]

/-- The output in rows of coefficients. -/
@[expose] noncomputable def answerRows (y : MLWE.Answer n d m) : Answer d m n := y.map (·.map rowsOf) (·.map rowsOf)

/-- The algorithm of Corollary 12.2 on rows of coefficients, given `ω²`, `J` and `R = ϱ²`. -/
@[expose] noncomputable def solutionRows (q : ℕ) (A : Rows (m * d) n) (u : Rows m n) (ωsq : ℚ) (J : ℕ) (R : ℚ) :
    Alg filtSig (Answer d m n) :=
  (solutions (matOfRows q A) (reduceVector q (Negacyclic.ofRows u)) ωsq J R).bind fun y => .pure (answerRows y)

/-- The coefficients in `[0, q)` of a vector over `R_q`. -/
@[expose] noncomputable def residues (s : Fin l → NegacyclicMod n q) : Rows l n :=
  .of fun i => (liftQ (s i)).coefficients

/-- The output in rows of coefficients: every member of a list with its secret. -/
@[expose] noncomputable def secretRows (y : MLWE.Answer n d m × List (Fin d → NegacyclicMod n q)) :
    SecretAnswer d m n :=
  (answerRows y.1).map (·.zip (y.2.map residues)) id

end

/-- The inputs of Theorem C (a). -/
abbrev Samples : Type := Σ x : Numbers, Rows (x.m * x.d) x.n × Rows x.m x.n

namespace Samples

variable [radiusTask.Method] (p : Samples)

/-- What is given. -/
abbrev data := (p.1.data, p.2)

/-- What is returned. -/
abbrev Out : Type := Answer p.1.d p.1.m p.1.n

/-- The algorithm of Theorem C (a). -/
@[expose] noncomputable def text : Alg filtSig p.Out :=
  (listDecode (matOfRows p.1.q p.2.1) (reduceVector p.1.q (Negacyclic.ofRows p.2.2)) p.1.ωsq p.1.γ₀ p.1.η).bind
    fun y => .pure (answerRows y)

end Samples

/-- The inputs of Theorem C (b): the numbers and the `m + d` samples `(A₁, u₁)`, `(A, u)`. -/
abbrev AllSamples : Type := Σ x : Numbers, Rows (x.d * x.d) x.n × Rows x.d x.n × Rows (x.m * x.d) x.n × Rows x.m x.n

namespace AllSamples

variable [radiusTask.Method] (p : AllSamples)

/-- What is given. -/
abbrev data := (p.1.data, p.2)

/-- What is returned. -/
abbrev Out : Type := SecretAnswer p.1.d p.1.m p.1.n

/-- The algorithm of Theorem C (b). -/
@[expose] noncomputable def text : Alg filtSig p.Out :=
  (secretsText (matOfRows p.1.q p.2.1) (reduceVector p.1.q (Negacyclic.ofRows p.2.2.1)) (matOfRows p.1.q p.2.2.2.1)
    (reduceVector p.1.q (Negacyclic.ofRows p.2.2.2.2)) p.1.ωsq p.1.γ₀ p.1.η).bind fun y => .pure (secretRows y)

end AllSamples

end QL.ModuleLattices
