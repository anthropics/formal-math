/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Draw
public import QLStatement.Base.Routines.Universal
public import QLStatement.Base.Routines.Chain

/-! TRUSTED. Paper 2, Sections 19 and 20: the points of the grid `𝔾 = R⁻¹ X^*`, `R = 2^l`, and of `X` over `ℚ`; samples
from `D_(𝔾, s)`; the procedure of Corollary 19.7; the vectors of a re-randomization; decoders from Fact 19.2. -/

public section

namespace QL.P02

section

open Matrix

variable {d k k' q : ℕ}

/-- The coefficients of a point of `𝔾`. -/
@[expose] def gridCoef (B : List (QVec d)) (l : ℕ) (y : QVec d) : Coefficients B.length :=
  fun c => (2 ^ l * (y ⬝ᵥ B[c])).num

/-- The point of `𝔾` with the coefficients `e`. -/
@[expose] noncomputable def gptQ (B : List (QVec d)) (l : ℕ) (e : Coefficients B.length) : QVec d :=
  Common.dualOf (rowsOf B)ᵀ *ᵥ fun j => (e j : ℚ) / 2 ^ l

/-- The point of `X` with the coefficients `y`. -/
@[expose] def xptQ (B : List (QVec d)) (y : Coefficients B.length) : QVec d := (fun j => (y j : ℚ)) ᵥ* rowsOf B

/-- The representative of a coset in `𝔾/X^*`. -/
@[expose] noncomputable def cosetRep (B : List (QVec d)) (l : ℕ) (c : Coset B.length l) : QVec d :=
  gptQ B l fun j => (c j).val

/-- The coefficients of a sample from a distribution within `2^(-p)` of `D_(𝔾, s)`, for `s² = sq`: the algorithm of
Lemma A.2 (a) for the basis `R⁻¹ (b_j^*)`, which is given by its Gram matrix. -/
@[expose]
noncomputable def drawG [Draw.Reals] (B : List (QVec d)) (l : ℕ) (sq : ℚ) (p : ℕ) :
    Alg coinSig (Coefficients B.length) :=
  Draw.kleinZ (fineGram B l) 0 sq p

open Classical in
/-- The procedure of P02 Corollary 19.7: `N` runs of `t`; up to `i` outputs of squared norm at most `b` that are new to
the span are kept. -/
@[expose]
noncomputable def keepShort {K : Type} [Field K] [LinearOrder K] {S : Interface} (t : Alg S (QVec d)) (b : K)
    (i N : ℕ) :
    Alg S (List (QVec d)) :=
  .forEach (List.replicate N ()) [] fun _ U => t.bind fun y =>
    .step [19, 7, 1] (if U.length < i ∧ (normSq y : K) ≤ b ∧ y ∉ listSpan ℚ U then U ++ [y] else U)

/-- A call to QSample. -/
@[expose, reducible] def onceSig (k : ℕ) : Interface := ⟨Unit, fun _ => Coefficients k⟩

/-- The vectors `a''` and `𝐳` of a re-randomization. -/
abbrev Rerand (k m q : ℕ) : Type := (Fin m → Fin k → ZMod q) × (Fin k → ZMod q)

/-- The vectors `a'' ∈ ℤ_q^(k - k')` are held as vectors of `ℤ_q^k` whose first `k'` coordinates are zero. -/
@[expose] def Rerand.of {m : ℕ} (k' : ℕ) (a'' : Fin m → Fin (k - k') → ZMod q) (z : Fin k → ZMod q) : Rerand k m q :=
  (fun i j => if h : j.1 < k' then 0 else a'' i ⟨j - k', by omega⟩, z)

/-- The vector `(a, a'')`; of `a''` only the last `k - k'` coordinates are read. -/
@[expose] def extend (a : Fin k' → ZMod q) (a'' : Fin k → ZMod q) : Fin k → ZMod q :=
  fun j => if h : j.1 < k' then a ⟨j, h⟩ else a'' j

end

/-! ## Decoders from Fact 19.2 (Fact 2.2 of paper 3) -/

/-- The unitary implementation of the decoding algorithm `P`, with the registers of a decoder. -/
@[expose]
def decoding {k l : ℕ} (P : Coset k l → Printed (Coefficients k)) :
    Construction := fun _ _ 𝓢 _ o' 𝓢' => ∃ w, o' = k * w ∧
  implementing (fun c => .ofFn (vecBits l c)) (fun _ y => coefOf k w fun i => y.getD i false) P True ⊤ 𝓢 𝓢'

end QL.P02
