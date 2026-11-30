/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.One.Layer

/-! TRUSTED; no machine here. Paper 1, Section 4: Construction 4.3, the circuits `U_i` of Corollary 4.6 and
Algorithm 4.10, over a circuit `Prep` and a circuit for the action `Δ` on its register `Λ`; `k = κ - 1`. -/

public section

namespace QL.Sieve

open F2 Staged Stab Gamma

variable {r k : ℕ} {G : Matrix (Fin r) (Fin r) ℤ}

instance Tree.enc {Λ : Type} [Enc Λ] : ∀ n, Enc (Tree r Λ n)
  | 0 => ‹_›
  | n + 1 => have : Enc (Tree r Λ n) := Tree.enc n; inferInstanceAs (Enc (Node r _))

variable {Λ : Type} (Δ : Action (Gamma G k) Λ) (prep : Staged Unit Λ)

/-- The action on this register: `Δ(g) = ∑ y, |y⟩⟨y| ⊗ ⨂ j, Δ_j(g)^(y_j)` (Construction 4.3). -/
@[expose] noncomputable def treeAction : ∀ n, Action (Gamma G k) (Tree r Λ n)
  | 0 => Δ
  | n + 1 => .onNode 1 (r * r) fun _ => treeAction n

/-- `U_(k-n)` (proof of Corollary 4.6): `U_k` is `Prep`; `U_i` applies `U_(i+1)` to `w` sets of fresh qubits, and then
the operations 1 and 2 of Construction 4.3. The copies of `Prep` are named `0`. -/
@[expose] noncomputable def sourceCircuit : ∀ n, Staged Unit (Tree r Λ n)
  | 0 => named 0 prep
  | n + 1 => map (fun _ _ => ()) ⨾ each (r * r + 1) (fun _ => sourceCircuit n) ⨾ map (fresh (r * r)) ⨾
      central (digit G k (k - (n + 1))) fun _ => treeAction Δ n

variable [Enc Λ]

/-- `U_i` on fresh qubits and Fourier sampling with respect to `F`, which ends with a measurement (Definition 4.7). -/
@[expose] noncomputable def sampling {D : ℕ} (i : ℕ) (F : V D → Gamma G k) : Trial (V D) :=
  let C := sourceCircuit Δ prep (k - i) ⨾ map (0, ·) ⨾ estimate (treeAction Δ (k - i)) F
  ((Trial.born C Prod.fst).leaving fun t : _ × Tree r Λ (k - i) => (enc t).bitAt).measured enc

/-- The same, `μ` times; some qubits hold the outcomes. -/
@[expose] noncomputable def samplings {D : ℕ} (i : ℕ) (F : V D → Gamma G k) : Trial (Fin (outcomes r (k + 1)) → V D) :=
  (Trial.each _ fun _ => sampling Δ prep i F).shown enc

variable (basis : (Fin (outcomes r (k + 1)) → V (r * r)) → List (V (r * r)))

/-- Step 2 of Algorithm 4.10, for `i = j + 2`: the outcomes for each member of `𝓛_(i-1)`. -/
@[expose] noncomputable def nextSamplings (j : ℕ) (L : Fin r → Gamma G k) :
    Trial (Fin r → Fin (outcomes r (k + 1)) → V (r * r + 1)) :=
  .each r fun l => samplings Δ prep (j + 2) (liftMap (L l) (j + 1))

/-- Algorithm 4.10. Step 1: the outcomes, the basis, the list `𝓛_1`. Step 2, for `i = 2, …, k`: the outcomes, the
vectors `z`, the list `𝓛_i`. The output is `𝓛_k`. -/
@[expose] noncomputable def lifting : Trial (Fin r → Gamma G k) :=
  (samplings Δ prep 1 (digit G k 0)).bind fun o => .knowing (basis o) fun b =>
    .rounds (nextSamplings Δ prep) (fun _ o l => solution (o l)) (fun j L z l => nextEntry (L l) (j + 1) (z l))
      (k - 1) 0 (firstList G k b)

end QL.Sieve
