/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Five.Copy
public import QLStatement.P01.Text.Five.Sieve
public import QLStatement.P01.Text.Five.Strings
public import PaperDetails.P01.Splitting

/-! TRUSTED; no machine here. Paper 1: the circuit of Theorem 36.3 and the decomposition circuit. -/

public section

namespace QL

namespace Pair

open Matrix Adjoint Stab
open F2 (V)

variable {r D n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι]

/-- The basis in Hermite normal form. -/
noncomputable abbrev hermiteBasis {M : Type} [AddCommGroup M] [ZGen M] (X : Submodule ℤ M) : List M := .ofFn (zgen X)

namespace GenQuery

variable (β : ℕ) (q : GenQuery r ι)

/-- The Hermite normal forms of `L`, `N` and the terms of the chain (for the linear algebra over `ℤ` in Step 3 of the
proof of Theorem 36.3), the input `D` of Theorem 34.3 for `M = 2^κ N`, the bases `(e_i)` and `(e'_i)` as in that
theorem, with `(ẽ'_i)`, `(n_l)` and the matrices `forms`, and a basis of `𝔯` are computed; both parts `R` of the circuit
read them. -/
@[expose] noncomputable def withBases {Y : Type}
    (R : GenQuery r ι → Input ι r × Bases ι r → Submodule ℤ (Matrix ι ι ℚ) → Trial Y) : Trial Y :=
  .knowing (hermiteBasis q.L, hermiteBasis q.N, q.chain.map hermiteBasis) fun (L, N, chain) =>
    let q : GenQuery r ι := { q with L := spannedBy L, N := spannedBy N, chain := chain.map spannedBy }
    .knowing (q.toInput.Ω, q.toInput.v', q.toInput.b') fun (Ω, v', b') =>
      let D : Input ι r := { q.toInput with Ω, v', b' }
      .knowing (D.S.bilin.dualFamily D.b') fun u => .knowing (D.flags u) fun F => .knowing (D.coefficients u F) fun μ =>
        .knowing (μ.map reducingRows reducingRows) fun N => .knowing (D.bases u F N) fun b =>
          .knowing (planes D.S b.2) fun p => .knowing (forms D.S b.1) fun G =>
            .knowing (hermiteBasis q.ring) fun 𝔯 => R q (D, ⟨b.1, p, G⟩) (spannedBy 𝔯)

open Classical Staged in
/-- Part 2, for the bases `b` and strings that refer to the basis `(x_t)`: the `𝗆_ij`; for each `γ` in turn the
vectors `c_i`, `ỹ_i`, `y_i`, the map `h`, and `h` if it is retained. The list has `μ_Σ` places, each with one member
or none. -/
@[expose] noncomputable def readOut (b : Bases ι r) (x : Fin D → Matrix ι ι ℚ) (ε : Fin D → ℕ) (l : List (V n)) :
    Trial (List (Matrix ι ι ℚ)) :=
  .keeping <| .born (given (gsCoeffs q.S b.e) fun m =>
    let vectors (a : V n) := imageRounds q.S m b.planes fun i => (1 + ofBits (kap q.Rsq) x ε a) *ᵥ b.e i
    let place (γ : List (V n)) := given (γ.map vectors) fun v =>
      given (v.map fun s => mapOf b.forms.2 fun i => (s i).2) fun h =>
        writes (fun _ => h.filter (Retains q.S q.L (endStr q.Ω) (q.term 0))) id
    givenBy (appending (fun k _ => place l[k]?.toList) (muSum q.D q.μ q.Rsq)) fun retained =>
      writes (fun _ => retained.flatten) id) id

variable [Means] [Sines]

/-- The register of `Prep`. -/
abbrev Reg : Type := CopyReg r (prepBits β q.Rsq) (nu r q.Rsq) (aSq r q.Rsq) (eps₁ r q.Rsq / 2)

/-- `Prep`: the circuit of Theorem 34.3 for the input `D`, with the error bound `ε₁ / 2`. -/
@[expose] noncomputable def prep (D : Input ι r) : Staged Unit (q.Reg β) :=
  D.prep (prepBits β q.Rsq) (dd r q.Rsq) (nu r q.Rsq) (aSq r q.Rsq) q.R₁sq (eps₁ r q.Rsq / 2)

/-- `U`: the element `1 + X̄` acts on this register. -/
@[expose] noncomputable def action (b : Input ι r × Bases ι r) (x : Fin D → Matrix ι ι ℚ) (ε : Fin D → ℕ) (n : ℕ) :
    Action (V n) (q.Reg β) :=
  fun a => b.1.move b.2 (1 + ofBits (kap q.Rsq) x ε a)

variable [∀ r ν, (smithTask r ν).Method]

/-- The circuit of Theorem 36.3. Part 1: the series associated with the chain (Definition 35.4), from a Smith normal
form; the circuit of Theorem 32.16, in the case (Central) if `j₀ = 0` and in the case (General) otherwise. -/
@[expose] noncomputable def generatorsTrial : Trial (List (Matrix ι ι ℚ)) :=
  q.withBases fun q b 𝔯 => .knowing (smithOf q.D 𝔯 (q.term 0)) fun s =>
    .knowing (basisFrom 𝔯 s, epsFrom s, q.spans) fun (x, ε, X) =>
      let φ j (z : V (gens q.D q.μ j)) :=
        toBits (kap q.Rsq) x ε q.n (chainSum x (fun j t => (X.getD j []).getD t 0) q.μ.length j z)
      let partOne := (strings (kap q.Rsq) x ε q.n).stabilizer (Adjoint.len q.μ q.Rsq) φ (decide (q.μ.length = 0))
        (if q.μ.length = 0 then 1 else dd r q.Rsq) (q.action β b x ε q.n) (q.prep β b.1)
      partOne.bind (q.readOut b.2 x ε)

end GenQuery

/-- The round for `h = h_a`: the projection `q_a = (1 - h_a) / 2`, and the list of projections `p` split by it. -/
@[expose] def splitRound (s : Matrix ι ι ℚ × List (Matrix ι ι ℚ)) (h : Matrix ι ι ℚ) :
    Matrix ι ι ℚ × List (Matrix ι ι ℚ) :=
  let q := (1 / 2 : ℚ) • (1 - h)
  (q, splitBy s.2 q)

/-- Construction 36.4, over a circuit `𝒢` whose outputs have at most `n` entries: a round for each entry; then the
sorted list of the sublattices `p L`, each given by the Hermite normal form of a basis. -/
@[expose] noncomputable def splittingTrial (n : ℕ) (L : Submodule ℤ (ι → ℚ)) (𝒢 : Trial (List (Matrix ι ι ℚ))) :
    Trial (List (List (ι → ℚ))) :=
  𝒢.bind fun l => .fold n l splitRound (0, []) fun s => (sortedImages L s.2).map hermiteBasis

/-- The input in a query; the terms of its chain are given by their HNF bases. -/
@[expose] noncomputable def GenQuery.given {ι : Type} [Enumeration ι] (q : GenQuery r ι) : GenInput r ι :=
  ⟨q.S, q.b, q.b', q.Ω, q.chain.map hermiteBasis, q.v, q.v'⟩

end Pair

end QL
