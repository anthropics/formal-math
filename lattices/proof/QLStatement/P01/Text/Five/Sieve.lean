/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.One.Layer

/-! TRUSTED; no machine here. Paper 1, Section 32.5: Algorithm 32.14 and the circuit of Theorem 32.16. The indices start
at `0`: `μ j`, `φ j` and `𝒰 j` are `μ_(j+1)`, `φ_(j+1)` and `𝒰_(j+1)` of the paper. -/

public section

namespace QL.Stab

open Staged Sieve F2

/-- Definition 32.13: `μ_(<i+1) = μ_1 + ⋯ + μ_i`; for `i = ℓ` this is `μ_Σ`. -/
@[expose] def muBelow (μ : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, μ j

/-- Algorithm 32.14: the number `μ̄ = max_i μ_i + ⌈lg(16 ℓ (1 + μ_Σ))⌉` of outcomes for one `g`. -/
@[expose] def muBar (ℓ : ℕ) (μ : ℕ → ℕ) : ℕ := (Finset.range ℓ).sup μ + Nat.clog 2 (16 * ℓ * (1 + muBelow μ ℓ))

/-- The number under which the applications of `Prep` are counted. -/
abbrev prepName : ℕ := 0

/-- Proof of Theorem 32.16, Step 1, the circuit `𝒰_ℓ`: `Prep`, and the embedding of `U`. -/
@[expose]
noncomputable def embedded {n : ℕ} {Λ : Type} [Enc Λ] (U : Action (V n) Λ) (prep : Staged Unit Λ) : Preparation (V n) :=
  ⟨Λ, named prepName prep ⨾ embedding U, enc⟩

namespace Strings

variable {n m : ℕ} (S : Strings n)

/-! ## Algorithm 32.14 -/

section
variable (c : ℕ) (𝒰 : Preparation (V n)) (φ : V m → V n)

/-- `F_g(a, z) = φ(z) g^a` on `𝔽₂ × 𝔽₂^μ`, with the coordinate `a` first. -/
@[expose] def lift (g : V n) (v : V (m + 1)) : V n := if v 0 = 1 then S.mul (φ (Fin.tail v)) g else φ (Fin.tail v)

/-- A state is prepared, Fourier sampling with respect to `F` is applied to the distinguished group register, and the
outcome is measured. -/
@[expose] noncomputable def sample (F : V m → V n) : Trial (V m) :=
  let C := 𝒰.circuit ⨾ onFst fun _ => map (0, ·) ⨾ estimate S.regular F
  ((Trial.born C (·.1.1)).leaving fun x => (enc (x.1, 𝒰.code x.2)).bitAt).measured enc

/-- Item 1 for one `g`: the `c` outcomes. -/
@[expose] noncomputable def outcomes (g : V n) : Trial (Fin c → V (m + 1)) :=
  .each c fun _ => S.sample 𝒰 (S.lift φ g)

/-- Item 2: the `φ(z) g` for the `g` in `𝓛` whose basis in `B` has a vector `(1, z)`, and the `φ(z)` for the vectors
`(0, z)` of the basis `B₁` for `g = 1`. -/
@[expose] def next (𝓛 : List (V n)) (B₁ : List (V (m + 1))) (B : List (List (V (m + 1)))) : List (V n) :=
  ((𝓛.zip B).filterMap fun p => (p.2.find? fun v => v 0 = 1).map fun v => S.mul (φ (Fin.tail v)) p.1) ++
    (B₁.filter fun v => v 0 = 0).map fun v => φ (Fin.tail v)

/-- From the outcomes `o₁` for `g = 1` and `o` for the members of `𝓛`: the bases of the `𝒵'_g` in reduced row echelon
form, and item 2. -/
@[expose] noncomputable def reading {c M : ℕ} (𝓛 : List (V n)) (o₁ : Fin c → V (m + 1))
    (o : Fin M → Fin c → V (m + 1)) : Trial (List (V n)) :=
  .knowing (perpBasis _ (List.ofFn o₁)) fun B₁ => .knowing (List.ofFn fun l => perpBasis _ (List.ofFn (o l))) fun B =>
    .returning (S.next φ 𝓛 B₁ B)

/-- Items 1 and 2 for one `i`; the list `𝓛_(i-1)` is extended to the length `M` (proof of Proposition 32.15). -/
@[expose] noncomputable def round (M : ℕ) (𝓛 : List (V n)) : Trial (List (V n)) :=
  (S.outcomes c 𝒰 φ S.one).bind fun o₁ =>
    (Trial.each M fun l => S.outcomes c 𝒰 φ (𝓛.getD l S.one)).bind (S.reading φ 𝓛 o₁)

end

variable {μ : ℕ → ℕ} (ℓ : ℕ) (φ : ∀ j, V (μ j) → V n)

/-- Algorithm 32.14. -/
@[expose] noncomputable def find (𝒰 : ℕ → Preparation (V n)) : Trial (List (V n)) :=
  Trial.iter (S := fun _ => List (V n)) (.keeping (.pure [])) (fun i => S.round (muBar ℓ μ) (𝒰 i) (φ i) (muBelow μ i)) ℓ

/-! ## The circuit of Theorem 32.16 -/

variable (isCentral : Bool) (d : ℕ)

/-- Proof of Theorem 32.16, Step 1, `𝒰_(ℓ-h)`: the circuit `start` for `h = 0`; then `w = μ + d` applications of the
circuit before, and conversion. -/
@[expose] noncomputable def tower (start : Preparation (V n)) : ℕ → Preparation (V n)
  | 0 => start
  | h + 1 => (tower start h).node (μ (ℓ - 1 - h) + d) (conversion S.one isCentral d (φ (ℓ - 1 - h)) S.regular)

/-- Proof of Theorem 32.16, Step 2: the circuit is Algorithm 32.14 with these preparation circuits. -/
@[expose]
noncomputable def stabilizer {Λ : Type} [Enc Λ] (U : Action (V n) Λ) (prep : Staged Unit Λ) : Trial (List (V n)) :=
  S.find ℓ φ fun j => S.tower ℓ φ isCentral d (embedded U prep) (ℓ - 1 - j)

end Strings

end QL.Stab
