/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Lattice
public import QLStatement.P01.Text.Five.Pairs
public import QLStatement.P01.Text.One.Loop

/-! TRUSTED; no machine here. Paper 1: the algorithms of Theorems 31.2 (a) and 31.4 and of Section 38. -/

public section

namespace QL.Pair

open Matrix Alg
open scoped Pointwise

/-- `t` is executed `⌈½ lg (1/ε)⌉` times; each output is merged into the list that is kept, in the line `line`. -/
@[expose] def repeated {S : Interface} {α : Type} [Enc α] (line : List ℕ) (ε : ℚ) (merge : List α → List α → List α)
    (t : Alg S (List α)) : Alg S (List α) :=
  forEach (List.range (repeats ε)) [] fun _ l => t.bind fun a => .step line (merge l a)

/-! ## Theorem 31.2 (a) (end of Section 37.7) -/

/-- The parameters and the input of the decomposition circuit: `Ω = ∅`, `j₀ = 0`, `D = D₂ = r²`. -/
@[expose] noncomputable def FrameQuery.toGen (q : FrameQuery) : GenQuery q.r (Fin q.r) where
  D := q.r ^ 2
  D₂ := q.r ^ 2
  μ := []
  R₁sq := gsNormSq q.S q.v
  Rsq := q.RSq
  S := q.S
  L := q.L
  N := q.N
  Ω := []
  chain := [(2 : ℤ) • nn q.L q.N]
  v := q.v
  v' := q.v'
  b := q.b
  b' := q.b'

/-- The algorithm: a list with the largest number of members among those from `⌈½ lg (1/ε)⌉` executions of the
decomposition circuit. -/
@[expose] noncomputable def frames (q : FrameQuery) : Alg split2Sig (List (Submodule ℤ (Fin q.r → ℚ))) := do
  let x ← Alg.step [31, 2, 0] (q.toGen, UnaryNumber.mk (kOf q.L q.N))
  repeated [31, 2, 1] q.ε longer (ask (S := split2Sig) (x.1.call (.fin q.r), x.2.n))

/-! ## Theorem 31.4 (end of Section 36.2) -/

namespace GroupQuery

variable (q : GroupQuery)

/-- `𝔯` -/
abbrev ring : Submodule ℤ (Matrix (Fin q.r) (Fin q.r) ℚ) := rr q.L q.N (Pair.endStr q.Ω)

variable (𝔯 : Submodule ℤ (Matrix (Fin q.r) (Fin q.r) ℚ))

/-- The chain of powers of `𝔮`, by the recursion `𝔮_(j+1) = 𝔮_j 𝔮_j + 2𝔯`. -/
@[expose] noncomputable def powers {S : Interface} (j₀ : ℕ) :
    Alg S (List (Submodule ℤ (Matrix (Fin q.r) (Fin q.r) ℚ))) :=
  forEach (List.range j₀) [q.q] fun _ l => .step [31, 4, 2] (l ++ [l.getLastD q.q * l.getLastD q.q ⊔ (2 : ℤ) • 𝔯])

/-- The parameters and the input of the circuit of Theorem 36.3 for a chain of length `j₀`, with `μ_j = D`. -/
@[expose] noncomputable def input (j₀ : ℕ) (chain : List (Submodule ℤ (Matrix (Fin q.r) (Fin q.r) ℚ))) :
    GenQuery q.r (Fin q.r) where
  D := Module.finrank ℤ 𝔯
  D₂ := dimTwo 𝔯 q.q
  μ := List.replicate j₀ (Module.finrank ℤ 𝔯)
  R₁sq := gsNormSq q.S q.v
  Rsq := q.RSq
  S := q.S
  L := q.L
  N := q.N
  Ω := q.Ω
  chain := chain
  v := q.v
  v' := q.v'
  b := q.b
  b' := q.b'

end GroupQuery

/-- The algorithm of Theorem 31.4: the ring `𝔯`, the least `f' ≥ 1` with `𝔮^f' ⊆ 2𝔯`, the chain of length `⌈lg f'⌉`; the
union of the lists from `⌈½ lg (1/ε)⌉` executions of the circuit. -/
@[expose] noncomputable def groups (q : GroupQuery) : Alg genSig (List (Matrix (Fin q.r) (Fin q.r) ℚ)) := do
  let 𝔯 ← Alg.step [31, 4, 0] q.ring
  let f ← Alg.step [31, 4, 1] (UnaryNumber.mk (nilIndex 𝔯 q.q))
  let chain ← q.powers 𝔯 (Nat.clog 2 f.n)
  let x ← Alg.step [31, 4, 3] (q.input 𝔯 (Nat.clog 2 f.n) chain)
  repeated [31, 4, 4] q.ε (· ++ ·) (ask (S := genSig) (x.call (.fin q.r)))

end QL.Pair

/-! ## Section 38 -/

namespace QL.Sharp

open Matrix Alg Pair

section
variable {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (ε : ℚ)

/-- Proposition 38.2 (b): the algorithm of Proposition 7.5 with `2 a` in place of `a`. -/
noncomputable abbrev dual : Alg Sampler.drawSig (Option (Matrix (Fin m) (Fin m) ℤ)) := Sampler.dualBy true G ε

/-- Theorem 38.3 (a): the algorithm of Proposition 38.2 (b) with `ε = 1/2` until its output is not "failure", and the
basis of `Λ♯` that Lemma A.1 gives; `H` is the Gram matrix of the dual basis. -/
@[expose] noncomputable def dualBases : Alg dualSig (Matrix (Fin m) (Fin m) ℤ × Matrix (Fin m) (Fin m) ℤ) := do
  let X ← retry (ask (S := dualSig) ⟨m, G, 1 / 2⟩)
  let H ← Alg.step [38, 3, 0] (ratM G)⁻¹
  let V ← basisOfFullRankText H X
  Alg.step [38, 3, 1] (X, V)

/-- Corollary 38.4 (a): `𝒜₀` is the algorithm of Theorem 38.3 (a); the data are the full-rank set. -/
@[expose] noncomputable def prepare : Alg dualSig (Matrix (Fin m) (Fin m) ℤ) := do
  let p ← dualBases G
  Alg.step [38, 4, 0] p.1

end

export Sieve (UnitsQuery)

/-- The query holds the Gram matrix, `(χ_i)`, `R₁²` and `ε`; the answer is a list of sublattices. -/
@[expose, reducible] def unitsSig : Interface := ⟨UnitsQuery, fun q => List (Submodule ℤ (Fin q.r → ℚ))⟩

/-- Theorem 38.3 (d): the algorithm of Theorem 31.2 (a) is applied to the pair `Λ ⊆ Λ♯`, with `(χ_i)` as the full-rank
set in `L` and in `N♯`; `Λ♯` is given by the dual basis. -/
@[expose] noncomputable def units (q : UnitsQuery) : Alg framesSig (unitsSig.Answer q) := do
  let x ← Alg.step [38, 3, 2] (dualLat q.G, dualRows (κ := Fin q.r) q.G 1, dualRows q.G q.W)
  ask (S := framesSig)
    ⟨⟨q.r, ratM q.G, x.1, integerVectors _, q.ε⟩, x.2.2, x.2.2, x.2.1, (1 : Matrix (Fin q.r) (Fin q.r) ℚ)⟩

end QL.Sharp
