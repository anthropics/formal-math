/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.One.Sieve
public import QL.P01.Stab.Conversion.Layer
public import QL.P01.Sieve.Group.Gamma
public import Mathlib.Algebra.Module.ZMod
import QL.Quantum.Built.Simon.Fourier

/-! # Subgroup state conversion (Section 4.1)

The product `H Γ_i` is `H ⊔ Γ_i`, as `Γ_i` is normal. -/

public section

namespace QL.Sieve

open F2 Crypto Crypto.Quantum Matrix QL.Ket Gamma
open scoped Kronecker Pointwise

variable {r k i : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} {Y : Type} [Fintype Y] [DecidableEq Y]

variable (k) in
/-- `H Γ_i` -/
abbrev upTo (hG : Matrix.PosDef G) (i : ℕ) : Subgroup (Gamma G k) := hidden k hG ⊔ layer G k i

theorem mem_upTo {hG : Matrix.PosDef G} {g : Gamma G k} :
    g ∈ upTo k hG i ↔ ∃ h ∈ hidden k hG, ∃ γ ∈ layer G k i, g = h * γ := by
  simp only [Subgroup.mem_sup_of_normal_right, eq_comm]

theorem closure_signs (hG : Matrix.PosDef G) : Subgroup.closure (signs G k) = hidden k hG := (hidden k hG).closure_eq

theorem closure_signs_union (hG : Matrix.PosDef G) : Subgroup.closure (signs G k ∪ multiples G k i) = upTo k hG i :=
  (Subgroup.closure_union ..).trans (congrArg₂ max (closure_signs hG) (layer G k i).closure_eq)

/-- The head of Section 4: `H Γ_k = H`. -/
theorem upTo_self (hG : Matrix.PosDef G) : upTo k hG k = hidden k hG := by rw [upTo, layer_self, sup_bot_eq]

theorem upTo_succ_sup (hG : Matrix.PosDef G) : upTo k hG (i + 1) ⊔ layer G k i = upTo k hG i := by
  rw [sup_assoc, sup_eq_right.2 (layer_anti i.le_succ)]

/-- By 2.5 (c), `Γ_i ⊇ Γ_(i+1)` with `z ↦ 2^i z` is a layer. -/
theorem isLayer_digit : Stab.IsLayer (layer G k i) (layer G k (i + 1)) (digit G k i) :=
  ⟨normal_layer, normal_layer, layer_anti i.le_succ, digit_mem_layer, digit_add, fun _ => exists_digit⟩

/-! ## Lemma 4.2 -/

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Δ : Gamma G k →* H ≃ₗᵢ[ℂ] H} {Ξ Ξ' : H}

private theorem act_act (g g' : Gamma G k) (Ξ : H) : Δ g (Δ g' Ξ) = Δ (g * g') Ξ := by rw [map_mul]; rfl

private theorem neg_one_pow_val (b : ZMod 2) : (-1 : ℂ) ^ b.val = sgn b := by
  have integers : ∀ b : ZMod 2, (-1) ^ b.val = sgn b := by decide
  exact_mod_cast integers b

private theorem isotypicPart_eq (η : V (r * r)) (Ξ : H) :
    isotypicPart Δ i η Ξ = ((2 : ℂ) ^ (r * r))⁻¹ • ∑ z, (sgn (η ⬝ᵥ z) : ℂ) • Δ (digit G k i z) Ξ := by
  simp only [isotypicPart, neg_one_pow_val, sq]

/-- The operators `P_η` have the sum `1`. -/
private theorem sum_isotypicPart (Ξ : H) : ∑ η, isotypicPart Δ i η Ξ = Ξ := by
  simp only [isotypicPart_eq]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Int.cast_sum, sum_sgn_univ]
  simp [smul_smul]

variable (Δ i) in
/-- `Ξ` lies in the space `ℋ'` of the vectors that `Δ(Γ_(i+1))` fixes. -/
@[expose] def Fixed (Ξ : H) : Prop := ∀ γ ∈ layer G k (i + 1), Δ γ Ξ = Ξ

namespace Fixed

variable (h : Fixed i Δ Ξ)
include h

/-- `Γ` acts on `ℋ'` through `Γ / Γ_(i+1)`, … -/
private theorem act_eq {g g' : Gamma G k} (e : g⁻¹ * g' ∈ layer G k (i + 1)) : Δ g' Ξ = Δ g Ξ := by
  conv_rhs => rw [← h _ e, act_act, mul_inv_cancel_left]

/-- … and maps it to itself, as `Γ_(i+1)` is normal. -/
private theorem act (g : Gamma G k) : Fixed i Δ (Δ g Ξ) := fun γ hγ =>
  (act_act ..).trans (h.act_eq (by simpa [mul_assoc] using normal_layer.conj_mem' γ hγ g))

/-- By 2.5 (c), on `ℋ'` the operators `Δ(2^i z)` form a representation of `𝔽₂^(r × r)`, … -/
private theorem digit_digit (z z' : V (r * r)) :
    Δ (digit G k i z) (Δ (digit G k i z') Ξ) = Δ (digit G k i (z + z')) Ξ :=
  (act_act ..).trans (h.act_eq (digit_add z z'))

/-- … and all `Δ(g)` commute with them. -/
private theorem act_digit (g : Gamma G k) (z : V (r * r)) :
    Δ g (Δ (digit G k i z) Ξ) = Δ (digit G k i z) (Δ g Ξ) := by
  rw [act_act, act_act, h.act_eq (commutator_mem_layer (digit_mem_layer z) g)]

/-- So the `P_η` commute with `Δ(Γ)`, … -/
private theorem act_part (g : Gamma G k) (η : V (r * r)) :
    Δ g (isotypicPart Δ i η Ξ) = isotypicPart Δ i η (Δ g Ξ) := by
  simp only [isotypicPart, map_smul, map_sum, h.act_digit]

private theorem part (η : V (r * r)) : Fixed i Δ (isotypicPart Δ i η Ξ) := fun γ hγ => by
  rw [h.act_part, h γ hγ]

private theorem digit_part (η v : V (r * r)) :
    Δ (digit G k i v) (isotypicPart Δ i η Ξ) = (sgn (η ⬝ᵥ v) : ℂ) • isotypicPart Δ i η Ξ := by
  have twice z : v + (v + z) = z := by rw [← add_assoc, ZModModule.add_self, zero_add]
  rw [isotypicPart_eq, map_smul, map_sum, smul_comm (sgn _ : ℂ), ← Equiv.sum_comp (Equiv.addLeft v)]
  simp [h.digit_digit, twice, AddChar.map_add_eq_mul, mul_smul, Finset.smul_sum]

/-- … they are projections with pairwise products zero, … -/
private theorem part_part (η η' : V (r * r)) :
    isotypicPart Δ i η (isotypicPart Δ i η' Ξ) = if η = η' then isotypicPart Δ i η Ξ else 0 := by
  have signs z : (sgn (η ⬝ᵥ z) : ℂ) * sgn (η' ⬝ᵥ z) = sgn (z ⬝ᵥ (η + η')) := by
    simp [AddChar.map_add_eq_mul, dotProduct_comm z]
  have same : η + η' = 0 ↔ η = η' := by rw [add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]
  rw [isotypicPart_eq]
  simp only [h.digit_part, smul_smul, signs, ← Finset.sum_smul, ← Int.cast_sum, sum_sgn_univ, same]
  split
  · subst η'
    simp
  · simp

/-- … and they are orthogonal projections. -/
private theorem inner_part (η : V (r * r)) (Ξ' : H) :
    inner ℂ (isotypicPart Δ i η Ξ) Ξ' = inner ℂ Ξ (isotypicPart Δ i η Ξ') := by
  have adjoint z : inner ℂ (Δ (digit G k i z) Ξ) Ξ' = inner ℂ Ξ (Δ (digit G k i z) Ξ') := by
    rw [← (Δ (digit G k i z)).inner_map_map, h.digit_digit, ZModModule.add_self, digit_zero, map_one]
    rfl
  simp [isotypicPart_eq, inner_smul_left, inner_smul_right, sum_inner, inner_sum, adjoint, map_ofNat]

/-- The display in the proof: `⟨P_η Φ, Δ(g) P_η Φ⟩ = ⟨Φ, Δ(g) P_η Φ⟩ = 2^(-r²) ∑ z, (-1)^(η·z) ⟨Φ, Δ(g * 2^i z) Φ⟩`. -/
private theorem coefficient (η : V (r * r)) (g : Gamma G k) :
    inner ℂ (isotypicPart Δ i η Ξ) (Δ g (isotypicPart Δ i η Ξ)) =
      ((2 : ℂ) ^ (r * r))⁻¹ * ∑ z, (sgn (η ⬝ᵥ z) : ℂ) * inner ℂ Ξ (Δ (g * digit G k i z) Ξ) :=
  calc _ = inner ℂ Ξ (Δ g (isotypicPart Δ i η Ξ)) := by
        rw [h.inner_part, ← (h.part η).act_part, h.part_part, ite_eq_left rfl]
    _ = _ := by simp only [isotypicPart_eq, map_smul, map_sum, act_act, inner_smul_right, inner_sum]

end Fixed

/-- After Lemma 4.2: on the space of the vectors that `Δ(Γ_(i+1))` fixes, `P_η` is the orthogonal projection onto the
isotypic component for the character `2^i z ↦ (-1)^(η·z)`. -/
theorem isotypicPart_projects (η : V (r * r)) (hΞ : ∀ γ ∈ layer G k (i + 1), Δ γ Ξ = Ξ) :
    let component := {Ψ | (∀ γ ∈ layer G k (i + 1), Δ γ Ψ = Ψ) ∧
      ∀ z, Δ (digit G k i z) Ψ = (-1 : ℂ) ^ (η ⬝ᵥ z).val • Ψ}
    isotypicPart Δ i η Ξ ∈ component ∧ ∀ Ψ ∈ component, inner ℂ Ψ (Ξ - isotypicPart Δ i η Ξ) = 0 := by
  simp only [neg_one_pow_val]
  refine ⟨⟨Fixed.part hΞ η, Fixed.digit_part hΞ η⟩, fun Ψ ⟨fixed, character⟩ => ?_⟩
  have square (b : ZMod 2) : (sgn b : ℂ) * sgn b = 1 := mod_cast (by decide : ∀ b, sgn b * sgn b = 1) b
  have kept : isotypicPart Δ i η Ψ = Ψ := by
    simp [isotypicPart_eq, character, smul_smul, square, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [inner_sub_right, ← Fixed.inner_part fixed, kept, sub_self]

variable {hG : Matrix.PosDef G} {Φ : H} (h : HidesIn Δ (upTo k hG (i + 1)) Φ)
include h

/-- `ℋ'` contains `Φ`, as `Γ_(i+1) ⊆ K`. -/
private theorem HidesIn.fixed_layer : Fixed i Δ Φ := fun γ hγ => by
  simpa using (h.cosets γ 1).1 (QuotientGroup.eq.2 (by simpa using Subgroup.mem_sup_right hγ))

/-- Lemma 4.2 (a). -/
theorem HidesIn.components_sum :
    (Pairwise fun η η' => inner ℂ (isotypicPart Δ i η Φ) (isotypicPart Δ i η' Φ) = 0) ∧
      ∑ η, isotypicPart Δ i η Φ = Φ :=
  ⟨fun η η' ne => (h.fixed_layer.inner_part ..).trans <| by
    rw [h.fixed_layer.part_part, ite_eq_right ne, inner_zero_right], sum_isotypicPart Φ⟩

open Classical in
/-- For `g ∈ K * 2^i v` we have `g * 2^i z ∈ K` if and only if `z ∈ v + S`, `S = {z : 2^i z ∈ K}`; so the number is
`(-1)^(η·v) 2^(-r²) ∑ z ∈ S, (-1)^(η·z)`. -/
private theorem HidesIn.coefficient_inside (η v : V (r * r)) {a : Gamma G k} (ha : a ∈ upTo k hG (i + 1)) :
    inner ℂ (isotypicPart Δ i η Φ) (Δ (a * digit G k i v) (isotypicPart Δ i η Φ)) = sgn (η ⬝ᵥ v) *
      (((2 : ℂ) ^ (r * r))⁻¹ * ∑ z with digit G k i z ∈ upTo k hG (i + 1), (sgn (η ⬝ᵥ z) : ℂ)) := by
  have coset z : a * digit G k i v * digit G k i z ∈ upTo k hG (i + 1) ↔
      digit G k i (v + z) ∈ upTo k hG (i + 1) := by
    rw [mul_assoc, Subgroup.mul_mem_cancel_left _ ha, isLayer_digit.mul_mem_iff le_sup_right]
  have term g : inner ℂ Φ (Δ g Φ) = if g ∈ upTo k hG (i + 1) then 1 else 0 := by simpa using h.inner_act 1 g
  have twice z : v + (v + z) = z := by rw [← add_assoc, ZModModule.add_self, zero_add]
  rw [h.fixed_layer.coefficient, mul_left_comm, Finset.sum_filter, Finset.mul_sum _ _ (sgn _ : ℂ),
    ← Equiv.sum_comp (Equiv.addLeft v)]
  simp only [term, coset]
  simp [twice, AddChar.map_add_eq_mul]

/-- Lemma 4.2 (b). -/
theorem HidesIn.components_coeff (η : V (r * r)) (g : Gamma G k) :
    (∀ v, g ∈ (upTo k hG (i + 1) : Set (Gamma G k)) * {digit G k i v} →
      inner ℂ (isotypicPart Δ i η Φ) (Δ g (isotypicPart Δ i η Φ)) =
        (-1) ^ (η ⬝ᵥ v).val * ‖isotypicPart Δ i η Φ‖ ^ 2) ∧
    (g ∉ upTo k hG i → inner ℂ (isotypicPart Δ i η Φ) (Δ g (isotypicPart Δ i η Φ)) = 0) := by
  refine ⟨?_, fun outside => ?_⟩
  · rintro v ⟨a, ha, _, rfl, rfl⟩
    have norm := h.coefficient_inside η 0 (one_mem _)
    rw [digit_zero, mul_one, map_one, LinearIsometryEquiv.coe_one, id, inner_self_eq_norm_sq_to_K] at norm
    rw [h.coefficient_inside η v ha, neg_one_pow_val]
    exact congrArg _ (by simpa using norm.symm)
  · have vanishes z : inner ℂ Φ (Δ (g * digit G k i z) Φ) = 0 := h.zero _ fun inside => outside <| by
      rw [← upTo_succ_sup hG]
      simpa using mul_mem (Subgroup.mem_sup_left inside) (Subgroup.mem_sup_right (inv_mem (digit_mem_layer (i := i) z)))
    simp only [h.fixed_layer.coefficient, vanishes, mul_zero, Finset.sum_const_zero]

end Hilbert

section
variable {hG : Matrix.PosDef G} {Δ : Representation (Gamma G k) Y} {Φ : Y → ℂ}

variable (Δ i) in
/-- `P_η` on a register. -/
noncomputable abbrev proj (η : V (r * r)) : Matrix Y Y ℂ := component Δ (digit G k i) η

private theorem isotypicPart_onSpace (η : V (r * r)) :
    isotypicPart Δ.onSpace i η (.toLp 2 Φ) = .toLp 2 (proj i Δ η *ᵥ Φ) := by
  rw [isotypicPart_eq, component_mulVec]
  ext
  simp [Representation.onSpace]

/-- Lemma 4.2 (a) on a register. -/
theorem components_sum (h : Hides Δ (upTo k hG (i + 1)) Φ) :
    (Pairwise fun η η' => braket (proj i Δ η *ᵥ Φ) (proj i Δ η' *ᵥ Φ) = 0) ∧ ∑ η, proj i Δ η *ᵥ Φ = Φ := by
  have ⟨orthogonal, sum⟩ := (hidesIn_onSpace.2 h).components_sum
  simp only [isotypicPart_onSpace, inner_toLp] at orthogonal sum
  exact ⟨orthogonal, by simpa using congrArg WithLp.ofLp sum⟩

/-- Lemma 4.2 (b) on a register. -/
theorem components_coeff (h : Hides Δ (upTo k hG (i + 1)) Φ) (η : V (r * r)) (g : Gamma G k) :
    (∀ v, g ∈ (upTo k hG (i + 1) : Set (Gamma G k)) * {digit G k i v} →
      braket (proj i Δ η *ᵥ Φ) (Δ.act g *ᵥ proj i Δ η *ᵥ Φ) = sgn (η ⬝ᵥ v) * nsq (proj i Δ η *ᵥ Φ)) ∧
    (g ∉ upTo k hG i → braket (proj i Δ η *ᵥ Φ) (Δ.act g *ᵥ proj i Δ η *ᵥ Φ) = 0) := by
  have coefficient := (hidesIn_onSpace.2 h).components_coeff η g
  rw [isotypicPart_onSpace] at coefficient
  simpa only [neg_one_pow_val, ← braket_self, ← inner_toLp, inner_self_eq_norm_sq_to_K] using! coefficient

end

/-! ## Construction 4.3 and Proposition 4.4 -/

/-- Operation 1 writes `η` beside `P_η Φ`. -/
theorem sampleOp_digit (Δ : Representation (Gamma G k) Y) (Φ : Y → ℂ) :
    sampleOp Δ (digit G k i) *ᵥ tensorOfTwo (ket 0) Φ = ∑ η, tensorOfTwo (ket η) (proj i Δ η *ᵥ Φ) := by
  ext x
  simp [sampleOp_mulVec, proj, component, tensorOfTwo_apply, Pi.single_apply]

section
variable {Y : Fin (r * r + 1) → Type}

/-- `Φ_1 ⊗ ⋯ ⊗ Φ_w` with the fresh qubits. -/
@[expose] def nodeIn (Φ : ∀ j, Y j → ℂ) : Stab.Nodes (r * r) Y → ℂ :=
  tensorOfTwo (ket 0) (tensorOfFamily fun j => tensorOfTwo (ket 0) (Φ j))

variable [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

/-- Construction 4.3, the operations 1 and 2: the operator of `Stab.central`. -/
noncomputable abbrev nodeOp (i : ℕ) (Δ : ∀ j, Representation (Gamma G k) (Y j)) :
    Matrix (Stab.Nodes (r * r) Y) (Stab.Nodes (r * r) Y) ℂ :=
  Stab.centralOp leastRel (digit G k i) Δ

/-- Construction 4.3, the representation: `Δ_j(g)` on the registers `j` with `y_j = 1`. -/
abbrev nodeRep {Γ : Type} [Group Γ] (Δ : ∀ j, Representation Γ (Y j)) : Representation Γ (Stab.Nodes (r * r) Y) :=
  Stab.nodeRep (r * r) Δ

/-- Construction 4.3: the formula for `Δ(g)`. -/
theorem nodeRep_mulVec (Δ : ∀ j, Representation (Gamma G k) (Y j)) (g y) (φ : _ → _ → ℂ) (Φ : ∀ j, Y j → ℂ) :
    (nodeRep Δ).act g *ᵥ tensorOfTwo (ket y) (tensorOfFamily fun j => tensorOfTwo (φ j) (Φ j)) =
      tensorOfTwo (ket y)
        (tensorOfFamily fun j => tensorOfTwo (φ j) (if y j = 1 then (Δ j).act g *ᵥ Φ j else Φ j)) := by
  refine (Stab.nodeRep_mulVec ..).trans (congrArg _ (congrArg _ (funext fun j => congrArg _ ?_)))
  split <;> simp [Representation.act_one]

/-- After Proposition 4.4: the operations are unitary. -/
theorem isUnitary_nodeOp (Δ : ∀ j, Representation (Gamma G k) (Y j)) : IsUnitary (nodeOp i Δ) :=
  Stab.isUnitary_centralOp ..

/-- Proposition 4.4. -/
theorem hides_nodeOp {hG : Matrix.PosDef G} {Δ : ∀ j, Representation (Gamma G k) (Y j)}
    {Φ : ∀ j, Y j → ℂ} (h : ∀ j, Hides (Δ j) (upTo k hG (i + 1)) (Φ j)) :
    Hides (nodeRep Δ) (upTo k hG i) (nodeOp i Δ *ᵥ nodeIn Φ) := by
  refine Stab.hides_centralOp_of_components (fun j => sampleOp_digit (Δ j) (Φ j))
    (isRelation_leastRel (Nat.lt_succ_self _)) (fun j => ?_) (fun g hg => ?_)
    fun g hg j η => (components_coeff (h j) η g).2 hg
  · rw [sum_nsq_of_orthogonal (components_sum (h j)).1, (components_sum (h j)).2, (h j).nsq_eq]
  · obtain ⟨a, ha, v, rfl⟩ := isLayer_digit.exists_mul le_sup_right (upTo_succ_sup hG ▸ hg)
    exact ⟨v, fun j η => (components_coeff (h j) η _).1 v ⟨a, ha, _, rfl, rfl⟩⟩

end

omit [DecidableEq Y] in
/-- Proof of Corollary 4.6: the errors of the `w` registers add up. -/
theorem knorm_nodeIn_sub_le {Φ Ψ : Fin (r * r + 1) → Y → ℂ} (hΦ : ∀ j, nsq (Φ j) ≤ 1) (hΨ : ∀ j, nsq (Ψ j) ≤ 1) :
    knorm (nodeIn Φ - nodeIn Ψ) ≤ ∑ j, knorm (Φ j - Ψ j) := by
  rw [nodeIn, nodeIn, knorm_tensorOfTwo_ket_sub]
  simpa [knorm_tensorOfTwo_ket_sub] using
    knorm_tensorOfFamily_sub_le (φ := fun j => tensorOfTwo (ket (0 : V (r * r))) (Φ j))
    (ψ := fun j => tensorOfTwo (ket 0) (Ψ j)) (by simpa) (by simpa)

/-! ## Corollary 4.6: the states that the circuits `U_i` prepare, at the height `n = k - i` -/

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

instance Tree.nonempty [Nonempty Λ] : ∀ n, Nonempty (Tree r Λ n)
  | 0 => ‹_›
  | n + 1 => have := Tree.nonempty n; inferInstanceAs (Nonempty (Node r _))

/-- The representation on the register of `U_(k-n)`. -/
@[expose] def treeRep {Γ : Type} [Group Γ] (Δ : Representation Γ Λ) : ∀ n, Representation Γ (Tree r Λ n)
  | 0 => Δ
  | n + 1 => nodeRep fun _ => treeRep Δ n

/-- `U_(k-n) |0⟩` for `ψ = Prep |0⟩`: `U_k` is `Prep`; `U_i` applies `U_(i+1)` to `w` sets of fresh qubits, and then
Construction 4.3. -/
@[expose] noncomputable def source (Δ : Representation (Gamma G k) Λ) (ψ : Λ → ℂ) : ∀ n, Tree r Λ n → ℂ
  | 0 => ψ
  | n + 1 => nodeOp (k - (n + 1)) (fun _ => treeRep Δ n) *ᵥ nodeIn fun _ => source Δ ψ n

private theorem onChosen_eq (Δ : Representation (Gamma G k) Λ) : onChosen Δ.act = (nodeRep fun _ => Δ).act := by
  ext g ⟨y, x⟩ ⟨y', x'⟩
  have factor j : (if y j = 1 then Δ.act g else 1) = Δ.act (if y j = 1 then g else 1) := by
    split <;> simp [Representation.act_one]
  simp [Stab.nodeRep_act, onChosen, ctl, piKron, ← factor, one_apply, Finset.prod_ite_zero, ite_and]

private theorem converted_eq (Δ : Representation (Gamma G k) Λ) (Φ : Λ → ℂ) :
    converted Δ.act i Φ = nodeOp i (fun _ => Δ) *ᵥ nodeIn fun _ => Φ := by
  rw [nodeIn, Stab.centralOp_mulVec fun _ => sampleOp_digit ..]
  ext ⟨y, x⟩
  rw [Finset.sum_apply, Fintype.sum_eq_single fun j => (x j).1]
  · simp [converted, fourierState_eq, sampleOp_mulVec, tensorOfTwo_apply, tensorOfFamily_apply, Pi.single_apply]
  · intro η ne
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [tensorOfTwo_apply, hj.symm]))

/-- The representation in the words of `PaperDetails`. -/
theorem treeOperator_eq (Δ : Representation (Gamma G k) Λ) : ∀ n, treeOperator Δ.act n = (treeRep Δ n).act
  | 0 => rfl
  | n + 1 => (congrArg (onChosen ·) (treeOperator_eq Δ n)).trans (onChosen_eq _)

/-- The state in the words of `PaperDetails`. -/
theorem treeState_eq (Δ : Representation (Gamma G k) Λ) (ψ : Λ → ℂ) : ∀ n, treeState Δ.act ψ n = source Δ ψ n
  | 0 => rfl
  | n + 1 => (congrArg₂ (converted · _ ·) (treeOperator_eq Δ n) (treeState_eq Δ ψ n)).trans (converted_eq ..)

variable {Δ : Representation (Gamma G k) Λ} {ψ Θ : Λ → ℂ}

theorem nsq_source (hψ : nsq ψ = 1) (n : ℕ) : nsq (source Δ ψ n) = 1 := by
  induction n with
  | zero => exact hψ
  | succ n ih => exact (nsq_mulVec_of_isometry _ (isUnitary_nodeOp _) _).trans (by simp [nodeIn, ih])

private theorem hides_source {hG : Matrix.PosDef G} (hΘ : Hides Δ (hidden k hG) Θ) {n : ℕ} (hn : n ≤ k) :
    Hides (treeRep Δ n) (upTo k hG (k - n)) (source Δ Θ n) := by
  induction n with
  | zero => exact (upTo_self hG).symm ▸ hΘ
  | succ n ih => exact hides_nodeOp fun _ => (show k - n = k - (n + 1) + 1 by omega) ▸ ih (by omega)

private theorem knorm_source_sub_le (hψ : nsq ψ = 1) (hΘ : nsq Θ = 1) (n : ℕ) :
    knorm (source Δ ψ n - source Δ Θ n) ≤ (r * r + 1) ^ n * knorm (ψ - Θ) := by
  induction n with
  | zero => exact (by simp : knorm (ψ - Θ) = _).le
  | succ n ih =>
    refine ((congrArg knorm (mulVec_sub ..)).symm.trans
      (knorm_mulVec_of_isometry _ (isUnitary_nodeOp _) _)).trans_le ?_
    refine (knorm_nodeIn_sub_le (fun _ => (nsq_source hψ n).le) fun _ => (nsq_source hΘ n).le).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun _ _ => ih).trans_eq ?_
    simp [pow_succ', mul_assoc]

variable (Δ ψ Θ) in
/-- The states that the `U_i` prepare from `Θ` may replace those that they prepare from `ψ`. -/
structure Replaces (hG : Matrix.PosDef G) (ε₁ : ℝ) : Prop where
  /-- From `Θ`, the class state together with the further qubits of `Prep`, one obtains a state that hides `H Γ_i`, … -/
  hides : ∀ n ≤ k, Hides (treeRep Δ n) (upTo k hG (k - n)) (source Δ Θ n)
  /-- … and `U_i` maps `|0⟩` to within `w^(k-i) ε₁` of it. -/
  near : ∀ n ≤ k, knorm (source Δ ψ n - source Δ Θ n) ≤ (r * r + 1) ^ n * ε₁

variable {hG : Matrix.PosDef G} {ε₁ : ℝ}

/-- Corollary 4.6: the state is within `w^n ε₁` of a state that hides `H Γ_(k-n)`. -/
theorem cor_sources.hides (hΘ : Hides Δ (hidden k hG) Θ) (hψ : nsq ψ = 1) (near : knorm (ψ - Θ) ≤ ε₁) :
    Replaces Δ ψ Θ hG ε₁ :=
  ⟨fun _ => hides_source hΘ, fun n _ => (knorm_source_sub_le hψ hΘ.nsq_eq n).trans (by gcongr)⟩

theorem Replaces.unit (h : Replaces Δ ψ Θ hG ε₁) : nsq Θ = 1 := (h.hides 0 k.zero_le).nsq_eq

theorem Replaces.nonneg (h : Replaces Δ ψ Θ hG ε₁) : 0 ≤ ε₁ := by
  simpa using (knorm_nonneg _).trans (h.near 0 k.zero_le)

end QL.Sieve
