/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Lists

/-! TRUSTED; no machine here. Gama, Izabachène, Nguyen and Xie, «Structural lattice reduction» (Eurocrypt 2016)
[GINX16]: Algorithms 2 and 4, in the form in which paper 3 runs them (Remark 18.7).

A basis is held by its Gram matrix `G`, a new basis `C = U B` by the integer matrix `U` of its rows, and `C^*` by the
squared norms `‖c_j^*‖²`; `C_[s,n]` has the indices from `s` on, counted from `0`. The marks `[2016, a, l, ..]` belong
to line `l` of Algorithm `a` (`[2016, 2, 8]` to lines 4 to 8, `[2016, 2, 3]` to lines 2 and 3); `[86, ..]` are those
of size reduction (`Base/Routines/Reduce`). -/

public section

namespace QL.GINX16

open Matrix Finset Alg P02

variable {r n : ℕ} {S : Interface}

/-! ## Algorithm 2: unbalanced reduction; the comparisons in lines 2 and 3 are `<` and `≥` -/

/-- The norms `‖c_j^*‖`, from their squares `B`. -/
@[expose] noncomputable def norms (B : Fin r → ℚ) (j : Fin r) : ℝ := √(B j)

/-- [GINX16, (2)]: the cubicity-defect `δ_σ` of the block from `s` on, for the Gram-Schmidt norms `y`. -/
@[expose] noncomputable def defect (y : Fin r → ℝ) (s : ℕ) (σ : ℝ) : ℝ := ∏ j : Fin r with s ≤ j.1, max 1 (y j / σ)

/-- The index before `j`. -/
@[expose] def pred (j : Fin r) : Fin r := ⟨j - 1, (Nat.sub_le ..).trans_lt j.2⟩

/-- The value that `|μ_(j,i) + α|` aims at in line 7; it is `0` in the case of line 5. -/
@[expose] noncomputable def aim (y : Fin r → ℝ) (σ : ℝ) (i j : Fin r) : ℝ := y j / y i * √((y i / σ) ^ 2 - 1)

/-- Lines 4 to 8, for `i + 1 = j`; `D` holds `U`, `μ` and the `‖c_l^*‖²`. -/
@[expose] noncomputable def alpha (D : LLL.Data r ℚ) (σ : ℝ) (i j : Fin r) : ℤ :=
  if norms D.B i ≤ σ then round (-D.μ j i) else ⌈-(D.μ j i : ℝ) + aim (norms D.B) σ i j⌉

/-- Line 9: `(u_i, u_j) ← (u_j + α u_i, u_i)`, and the update of `μ` and `C^*`. First `α u_i` is added to `u_j`; then
the two are exchanged, by the formulas [LLL82, (1.22)]. -/
@[expose] def update (D : LLL.Data r ℚ) (i j : Fin r) (α : ℤ) : LLL.Data r ℚ :=
  LLL.Data.exchange ⟨D.b.updateRow j (D.b j + α • D.b i), D.μ.updateRow j (D.μ j + (α : ℚ) • D.μ i), D.B⟩ i j

/-- Lines 2 and 3: the last index `k` of the block from `s` on with `‖c_k^*‖ ≥ σ`, if there is one. -/
@[expose] noncomputable def lastLong (B : Fin r → ℚ) (σ : ℝ) (s : ℕ) : Option (Fin r) :=
  ((List.finRange r).filter fun j => s ≤ j.1 ∧ σ ≤ norms B j).getLast?

/-- The loop of line 3 for the block from `s` on; the round `i` has `j = i + 1`. -/
@[expose] noncomputable def rounds (D : LLL.Data r ℚ) (σ : ℝ) (s : ℕ) (k : Fin r) : Alg S (LLL.Data r ℚ) :=
  forEach (((List.finRange r).take (k + 1)).drop (s + 1)).reverse D fun j D => do
    let α ← .step [2016, 2, 8] (alpha D σ (pred j) j)
    .step [2016, 2, 9] (update D (pred j) j α)

/-- Algorithm 2 on the block from `s` on. -/
@[expose]
noncomputable def unbal (G : Matrix (Fin r) (Fin r) ℚ) (σ : ℝ) (s : ℕ) : Alg S (Matrix (Fin r) (Fin r) ℤ) := do
  let D : LLL.Data r ℚ ← .step [2016, 2, 1] ⟨1, 1 + of (gsMu G), gsSq G⟩
  let some k ← .step [2016, 2, 3] (lastLong D.B σ s) | return D.b
  return (← rounds D σ s k).b

/-! ## Algorithm 4: structural lattice reduction -/

/-- Line 4: the least `ℓ ≥ σ` with `ℓ δ_ℓ ≤ Q`. -/
@[expose] noncomputable def target (y : Fin r → ℝ) (s : ℕ) (σ Q : ℝ) : ℝ := sInf {ℓ | σ ≤ ℓ ∧ ℓ * defect y s ℓ ≤ Q}

/-- The target `ℓ`, which need not be rational, is held as a pair `(j, ℓ^(2j))`. If `ℓ > σ`, then `ℓ δ_ℓ = Q`, that is,
`ℓ^(m-1) Q` is the product of the `m` norms of the block that are at least `ℓ`. -/
@[expose] noncomputable def targetPower (B : Fin r → ℚ) (s : ℕ) (σ Q : ℚ) : ℕ × ℚ :=
  let ℓ := target (norms B) s σ Q
  let long : Finset (Fin r) := {l | s ≤ l.1 ∧ ℓ ≤ norms B l}
  if ℓ = σ then (1, σ ^ 2) else (#long - 1, (∏ l ∈ long, B l) / Q ^ 2)

/-- The number `ℓ` that is held as `(j, ℓ^(2j))`. -/
@[expose] noncomputable def root (p : ℕ × ℚ) : ℝ := (p.2 : ℝ) ^ ((2 * p.1 : ℕ) : ℝ)⁻¹

/-- Lines 4 to 6, for the Gram matrix `C` of the present basis and the squared norms `y` of `C^*`. In line 5 the basis
is size-reduced and Algorithm 2 is called with the target `ℓ`. -/
@[expose] noncomputable def call (G C : Matrix (Fin r) (Fin r) ℚ) (y : Fin r → ℚ) (σ : ℚ) (q i : ℕ)
    (U : Matrix (Fin r) (Fin r) ℤ) : Alg S (Matrix (Fin r) (Fin r) ℤ) := do
  let ℓ ← .step [2016, 4, 4] (targetPower y i σ (q * σ / (r - i : ℕ)))
  let A ← sizeRedText C
  let W ← .step [2016, 4, 5] (A * U)
  let H ← .step [2016, 4, 5, 1] (rowsGram G W)
  let V ← unbal H (root ℓ) i
  .step [2016, 4, 6] (V * W)

/-- Lines 3 to 6; `.inr` is the return in line 3. -/
@[expose] noncomputable def oneRound (G : Matrix (Fin r) (Fin r) ℚ) (σ : ℚ) (q i : ℕ) (U : Matrix (Fin r) (Fin r) ℤ) :
    Alg S (Matrix (Fin r) (Fin r) ℤ ⊕ Matrix (Fin r) (Fin r) ℤ) := do
  let C ← .step [2016, 4, 3, 1] (rowsGram G U)
  let y ← .step [2016, 4, 3, 2] (gsSq C)
  if ← .step [2016, 4, 3] (decide (∀ j : Fin r, i ≤ j.1 → y j ≤ σ ^ 2)) then return .inr U
  return .inl (← call G C y σ q i U)

/-- `(c_1 / q_1, …, c_k / q_k, c_(k+1), …, c_n)` -/
@[expose] def divide (qs : List ℕ) (C : List (QVec n)) : List (QVec n) := C.mapIdx fun i c => (qs.getD i 1 : ℚ)⁻¹ • c

/-- Algorithm 4 for the group `ℤ_(q_1) × ⋯ × ℤ_(q_k)`. -/
@[expose] noncomputable def structuralText (B : List (QVec n)) (σ : ℚ) (qs : List ℕ) : Alg S (List (QVec n)) := do
  let G ← .step [2016, 4, 1] (gramL B)
  let U ← forEachUntil (List.range qs.length) 1 fun i => oneRound G σ (qs.getD i 1) i
  .step [2016, 4, 8] (divide qs (combine B (U.elim id id)))

end QL.GINX16
