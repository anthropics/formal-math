/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Formats
public import QLStatement.Base.Lattice.Coordinates
public import QLStatement.Base.Data.WordBits
public import QLStatement.P01.Text.One.Decoder
public import QLStatement.P01.Text.One.Prep
public import QLStatement.P01.Text.One.Regev
public import QLStatement.P01.Text.One.Sieve
public import PaperDetails.P01.Splitting

/-! TRUSTED; no machine here. Paper 1: the circuits of Theorem 5.2, Corollary 5.3, Propositions 6.3 and 7.3. -/

public section

namespace QL

open Matrix Staged

namespace IntLat

variable {m : ℕ}

/-- The Hermite normal form of a basis of `P`, followed by zero rows. -/
@[expose] noncomputable def padded (P : Submodule ℤ (Fin m → ℤ)) : Matrix (Fin m) (Fin m) ℤ := .of (rankBasis m P)

/-- The bit string that represents `P`, with `κ` words an entry. -/
@[expose] noncomputable def latBits (κ : ℕ) (P : Submodule ℤ (Fin m → ℤ)) : List Bool :=
  MLWE.rowsBits κ (List.ofFn (padded P).row)

/-- The list, sorted by the bit strings with as many words an entry as the list has bits. -/
@[expose] noncomputable def sortBits (l : List (Submodule ℤ (Fin m → ℤ))) : List (Submodule ℤ (Fin m → ℤ)) :=
  l.insertionSort fun P Q => latBits (leafCount l) P ≤ latBits (leafCount l) Q

end IntLat

variable [Means] [Elimination]

namespace Sieve

variable {r : ℕ} (β : ℕ) (R ε : ℚ) (G W : Matrix (Fin r) (Fin r) ℤ)

/-- Theorem 5.2, Step 1 for one `x`, with the inverses `I` of `W` and `G`: the `n_ij`, the map `p`, and `p` if it is
retained. -/
@[expose] noncomputable def projecting {k : ℕ} (I : Matrix (Fin r) (Fin r) ℚ × Matrix (Fin r) (Fin r) ℚ)
    (x : Gamma G k) : Staged Unit (Option (Matrix (Fin r) (Fin r) ℤ)) :=
  given (pairings W x) fun n => given (mapWith G I.1 n) fun p => writes (fun _ => retain G I.2 p) id

/-- Theorem 5.2, Step 2 for the projection `q_a`: the next list of idempotents, from the last of the lists so far. -/
@[expose] noncomputable def splitting (q : List (Matrix (Fin r) (Fin r) ℤ)) (a : ℕ)
    (lists : List (List (Matrix (Fin r) (Fin r) ℤ))) : Staged Unit (List (Matrix (Fin r) (Fin r) ℤ)) :=
  writes (fun _ => q[a]?.elim (lists.getLastD []) (Pair.splitBy (lists.getLastD []))) id

/-- Theorem 5.2: the inverses of `W` and `G`, for the maps `p` and the test of `p J♯ ⊆ J`; Step 1 for each member `x` of
the list, and after that Step 2: the family `(q_a)`, the lists of idempotents, the sublattices, and their sorted list,
which is the output. An entry `0`, which pads the list (Step 3), gives `p = 0`, which does not change these lists. -/
@[expose] noncomputable def readTrial {k : ℕ} (L : Fin r → Gamma G k) : Trial (List (Submodule ℤ (Fin r → ℤ))) :=
  .keeping <| .born (given ((ratM W)⁻¹, (ratM G)⁻¹) fun I =>
    givenBy (appending (fun l _ => projecting G W I ((List.ofFn L).getD l 1)) r) fun p =>
      given p.reduceOption fun q => givenBy (appending (splitting q) r) fun lists =>
        given ((lists.getLastD []).map image) fun l => writes (fun _ => IntLat.sortBits l) id) id

/-- A bound for the total bit length of the input, `R` and `ε = 1 / (16 N)` in the proof of Theorem 5.2. -/
@[expose] def classBits (r β : ℕ) (R : ℚ) : ℕ := 2 * β + leafCount (1 / (16 * parN r R) : ℚ)

/-- The circuit of Theorem 5.2: Algorithm 4.10 with the parameters of Table 5.1, where `Prep` is the circuit of
Proposition 3.8 for `ε = 1 / (16 N)` and this bound in place of `β`; Steps 1 and 2. An execution has the name `1`. -/
@[expose] noncomputable def unitsTrial : Trial (List (Submodule ℤ (Fin r → ℤ))) :=
  let k := parKappa r R - 1
  let lists := lifting (classAction G k _)
    (prepCircuit (classBits r β R) R (parD r R) (k + 1) (1 / (16 * parN r R)) G W) Elimination.basis
  let run := lists.bind (readTrial G W)
  { run with circuit := .named 1 run.circuit }

/-- The circuit of Corollary 5.3: `⌈½ lg (1/ε)⌉` executions, and a longest list. -/
@[expose] noncomputable def amplifyTrial : Trial (List (Submodule ℤ (Fin r → ℤ))) :=
  (Trial.each (Decoder.runs ε) fun _ => unitsTrial β R G W).compute longest

end Sieve

namespace Decoder

variable {m : ℕ}

/-- The circuit of Proposition 6.3; the output is the first `z` with `‖z‖ < 1/2`. -/
@[expose] noncomputable def decoderTrial (β : ℕ) (ε : ℚ) (G W : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ) :
    Trial (Option (Fin m → ℚ)) :=
  let units J χ := executions (runs ε) (Sieve.unitsTrial (instBits m β) (145 * m ^ 2) J χ)
  foundTrial (den m) G (1 / 2) W t units fun lists =>
    lists.bind fun z => .returning (firstError G (List.ofFn z).flatten)

end Decoder

/-- The circuit `𝒞` in the proof of Proposition 7.3: the decoder, with `δ = ε²/2⁴`, on the representative of the
coset. -/
@[expose] noncomputable def Sampler.Draw.decoding (q : Sampler.Draw) (β : ℕ) : (q.step β).OnCosets :=
  (q.step β).onCosets (Decoder.decoderTrial (Sampler.decBits q.m β q.ε) (q.ε ^ 2 / 2 ^ 4) q.G q.X)

end QL
