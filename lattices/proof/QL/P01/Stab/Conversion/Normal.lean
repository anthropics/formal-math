/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Stab.Conversion.Layer
public import QL.P01.Stab.Conversion.EchelonOp
import QL.Algebra.AddChar.Basic
import QL.Data.Matrix.Basic
import QL.Quantum.Uniform.Staged.QAll
import QL.Quantum.Stages.Rules.Forms
import QL.Num.ZMod.Basic

/-! # Conversion for normal subquotients; Proposition 32.9 for the circuits -/

public section

namespace QL.Stab

open Crypto Crypto.Quantum Matrix QL.Ket QL.Sieve F2

/-! ## Subgroup state conversion for normal subquotients (Proposition 32.9 (b)) -/

section
variable {G : Type} [Group G] {μ w : ℕ} {Y : Fin w → Type} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

/-- The operations of Proposition 32.9 (b): phase estimation; the uniform superposition of the elements of `ker η`, by
the circuit of Lemma 32.2; the inverse of phase estimation. -/
@[expose] noncomputable def normalOp (φ : V μ → G) (Δ : ∀ j, Representation G (Y j)) :
    Matrix (Nodes μ Y) (Nodes μ Y) ℂ :=
  (phases φ Δ)ᴴ * (ctl fun x : ∀ j, V μ × Y j => solOp (Matrix.of fun j => (x j).1)ᵀ 0).submatrix Prod.swap Prod.swap *
    phases φ Δ

theorem isUnitary_normalOp (φ : V μ → G) (Δ : ∀ j, Representation G (Y j)) : IsUnitary (normalOp φ Δ) :=
  ((isUnitary_phases φ Δ).adj.mul ((isUnitary_ctl fun _ => isUnitary_solOp ..).submatrix (Equiv.prodComm ..))).mul
    (isUnitary_phases φ Δ)

theorem embeds_normalOp {Y' : Fin w → Type} [∀ j, Fintype (Y' j)] [∀ j, DecidableEq (Y' j)] {pad : ∀ j, Y j → Y' j}
    {Δ' : ∀ j, Representation G (Y' j)} {Δ : ∀ j, Representation G (Y j)}
    (acts : ∀ j g, Embeds (pad j) ((Δ' j).act g) ((Δ j).act g)) (φ : V μ → G) :
    Embeds (padNodes μ pad) (normalOp φ Δ') (normalOp φ Δ) :=
  have estimation := embeds_phases acts φ
  ((estimation.inv (isUnitary_phases ..) (isUnitary_phases ..)).mul (.ctl_swap ..)).mul estimation

/-! ### Characters of a product of groups -/

section Families

variable {J : Type} [Fintype J] [DecidableEq J] {M M' K : Subgroup G}

omit [Fintype J] [DecidableEq J] in
private def coords : (J → M) ≃* Subgroup.pi Set.univ fun _ : J => M where
  toFun v := ⟨fun j => v j, fun j _ => (v j).2⟩
  invFun v j := ⟨v.1 j, v.2 j trivial⟩
  map_mul' _ _ := rfl

/-- The element of `M^J` with the component `a` at `j` and `1` elsewhere. -/
private def single (j : J) : M →* Subgroup.pi Set.univ fun _ : J => M :=
  coords.toMonoidHom.comp (.mulSingle (fun _ => M) j)

omit [Fintype J] in
private theorem single_mem (j : J) {a : M} (ha : ↑a ∈ K) : (single j a).1 ∈ Subgroup.pi Set.univ fun _ : J => K :=
  fun i _ => by obtain rfl | ne := eq_or_ne i j <;> simp [single, coords, *]

/-- The character `(v_j)_j ↦ ∏ j, η_j(v_j)` of `M^J`. -/
private def piChar (η : J → M →* ℂˣ) : (Subgroup.pi Set.univ fun _ : J => M) →* ℂˣ :=
  .mk' (fun v => ∏ j, η j ⟨v.1 j, v.2 j trivial⟩) fun v v' =>
    (Finset.prod_congr rfl fun j _ => map_mul (η j) ⟨_, v.2 j trivial⟩ ⟨_, v'.2 j trivial⟩).trans
      Finset.prod_mul_distrib

private theorem piChar_single (η : J → M →* ℂˣ) (j : J) (a : M) : piChar η (single j a) = η j a :=
  (Fintype.prod_eq_single j fun i ne => by simp [Pi.mulSingle_eq_of_ne ne] :
    ∏ i, η i (Pi.mulSingle (M := fun _ => M) j a i) = _).trans (by simp)

private theorem trivialOn_piChar {η : J → M →* ℂˣ} :
    TrivialOn (piChar η) (.pi Set.univ fun _ => K) ↔ ∀ j, TrivialOn (η j) K :=
  ⟨fun t j a ha => (piChar_single η j a).symm.trans (t _ (single_mem j ha)),
    fun t _ hv => Finset.prod_eq_one fun j _ => t j _ (hv j trivial)⟩

/-- The characters of `M^J` that are trivial on `M'^J` are the families of characters of `M` that are trivial on
`M'`. -/
private def piChars : (J → Chars M M') ≃ Chars (.pi Set.univ fun _ : J => M) (.pi Set.univ fun _ => M') where
  toFun η := ⟨piChar fun j => (η j).1, trivialOn_piChar.2 fun j => (η j).2⟩
  invFun χ j := ⟨χ.1.comp (single j), fun _ ha => χ.2 _ (single_mem j ha)⟩
  left_inv _ := funext fun j => Subtype.ext (MonoidHom.ext (piChar_single _ j))
  right_inv _ := Subtype.ext <| (MonoidHom.cancel_right (f := (coords (M := M)).toMonoidHom) coords.surjective).1
    (MonoidHom.pi_ext (piChar_single _))

variable [Finite G] {Y : J → Type} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

/-- `P_η = ⨂ j, P_(η_j)`. -/
private theorem proj_piChar (Δ : ∀ j, Representation G (Y j)) (η : J → M →* ℂˣ) :
    proj (Representation.pi Δ) (piChar η) = piKron fun j => proj (Δ j) (η j) := by
  have := Fintype.ofFinite M
  have := Fintype.ofFinite (Subgroup.pi Set.univ fun _ : J => M)
  ext x y
  simp only [proj_eq, ← coords.toEquiv.sum_comp, ← Nat.card_congr coords.toEquiv, piKron, of_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun v _ => congrArg₂ _ ?_ rfl)
  exact Units.coe_prod ..

/-- A vector that `M^J` fixes is a linear combination of products of vectors that `M` fixes. -/
private theorem exists_products {Δ : ∀ j, Representation G (Y j)} {Ξ : (∀ j, Y j) → ℂ}
    (hΞ : (Representation.pi Δ).Fixes (.pi Set.univ fun _ => M) Ξ) :
    ∃ Φ : (∀ j, Y j) → ∀ j, Y j → ℂ, (∀ x j, (Δ j).Fixes M (Φ x j)) ∧ Ξ = ∑ x, Ξ x • tensorOfFamily (Φ x) := by
  let one : Chars M M := ⟨1, fun _ _ => rfl⟩
  refine ⟨fun x j => proj (Δ j) one.1 *ᵥ ket (x j), fun x j => fixes_proj one le_rfl, ?_⟩
  have fix : proj (Representation.pi Δ) (piChar fun _ => one.1) *ᵥ Ξ = Ξ :=
    (proj_mulVec_eq_iff _).2 fun v => by simpa [piChar, one] using hΞ v v.2
  simp only [← piKron_mulVec_tensorOfFamily, tensorOfFamily_single, ← mulVec_smul, ← mulVec_sum, ← proj_piChar]
  refine fix.symm.trans (congrArg _ (funext fun x => ?_))
  simp [Pi.single_apply]

end Families

/-! ### The registers of the `η_j` beside the registers `j` -/

/-- The vector `|η⟩ ⊗ Ξ`, up to the order of the registers. -/
private def beside (η : Fin w → V μ) (Ξ : (∀ j, Y j) → ℂ) : (∀ j, V μ × Y j) → ℂ :=
  fun x => tensorOfTwo (ket η) Ξ (fun j => (x j).1, fun j => (x j).2)

private theorem beside_tensorOfFamily {Y : Fin w → Type} (η : Fin w → V μ) (Φ : ∀ j, Y j → ℂ) :
    beside η (tensorOfFamily Φ) = tensorOfFamily fun j => tensorOfTwo (ket (η j)) (Φ j) := by
  ext x
  simp [beside, tensorOfTwo_apply, tensorOfFamily_apply, Pi.single_apply, Finset.prod_ite_zero, funext_iff]

private theorem beside_sum {Y : Fin w → Type} {A : Type} (η : Fin w → V μ) (s : Finset A) (Ξ : A → (∀ j, Y j) → ℂ) :
    beside η (∑ a ∈ s, Ξ a) = ∑ a ∈ s, beside η (Ξ a) := by
  ext x; simp [beside, tensorOfTwo_apply, Finset.mul_sum]

omit [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] in
private theorem beside_smul (η : Fin w → V μ) (c : ℂ) (Ξ : (∀ j, Y j) → ℂ) : beside η (c • Ξ) = c • beside η Ξ := by
  ext x; simp [beside, tensorOfTwo_apply, mul_left_comm]

/-- The qubits of the `η_j` in the state `|0⟩`. -/
private def pad (μ : ℕ) (x : V w × (∀ j, Y j)) : Nodes μ Y := (x.1, fun j => (0, x.2 j))

private theorem pad_injective {Y : Fin w → Type} : (pad μ : V w × (∀ j, Y j) → _).Injective := fun a b e => by
  simpa [pad, funext_iff, Prod.ext_iff] using e

private theorem pad_mulVec (ψ : V w × (∀ j, Y j) → ℂ) (x : Nodes μ Y) :
    (funMatrix (pad μ) *ᵥ ψ) x = beside 0 (fun z => ψ (x.1, z)) x.2 := by
  obtain ⟨y, x⟩ := x
  by_cases h : (fun j => (x j).1) = 0
  · rw [show x = fun j => (0, (x j).2) from funext fun j => Prod.ext (congrFun h j) rfl]
    refine (funMatrix_mulVec_apply pad_injective _ (y, fun j => (x j).2)).trans ?_
    simp [beside, tensorOfTwo_apply, ← Pi.zero_def]
  · rw [funMatrix_mulVec_of_ne fun a e => h (by cases e; rfl)]
    simp [beside, tensorOfTwo_apply, h]

/-- The representation controlled by `y` does not act on the qubits of the `η_j`. -/
private theorem within_pad {Δ : ∀ j, Representation G (Y j)} {K : Subgroup G} {δ : ℝ} {ψ : V w × (∀ j, Y j) → ℂ}
    (h : Within (byBits Δ) K δ ψ) : Within (nodeRep μ Δ) K δ (funMatrix (pad μ) *ᵥ ψ) := by
  have iso := funMatrix_isometry (pad_injective (μ := μ) (w := w) (Y := Y))
  exact add_zero δ ▸ h.map iso fun Φ hΦ =>
    (hΦ.map iso fun g => Intertwines.of_isometry pad_injective pad_injective (Representation.unitary ..)
    (Representation.unitary ..)
      (by simp [nodeRep, byBits, Representation.ctl, Representation.comp, Representation.pi, Representation.after,
        ctl, piKron, pad])).within

namespace IsLayer

variable {A A' K : Subgroup G} {φ : V μ → G} (h : IsLayer A A' φ)
include h

/-- Proof of 32.9: the characters of `M = A^w` that are trivial on `M' = A'^w` are the families `η = (η_j)_j`. -/
private noncomputable def families (w : ℕ) : {η : Fin w → V μ // ∀ j, IsChar A' φ (η j)} ≃
    Chars (.pi Set.univ fun _ : Fin w => A) (.pi Set.univ fun _ => A') :=
  Equiv.subtypePiEquivPi.trans ((Equiv.piCongrRight fun _ => h.charEquiv).trans piChars)

private theorem families_eq (η : {η : Fin w → V μ // ∀ j, IsChar A' φ (η j)}) :
    (h.families w η).1 = piChar fun j => (h.charEquiv ⟨η.1 j, η.2 j⟩).1 := rfl

omit h in
private theorem isChar_sum (η : {η : Fin w → V μ // ∀ j, IsChar A' φ (η j)}) (y : V w) :
    IsChar A' φ (∑ j, y j • η.1 j) := fun z hz => by simp [sum_dotProduct, η.2 _ z hz]

/-- Proof of 32.9 (b): the character `η ∘ ι_y` of `A` is `∑ j, y_j η_j`. -/
private theorem families_select (η : {η : Fin w → V μ // ∀ j, IsChar A' φ (η j)}) (y : V w) (a : A)
    (mem : select y (a : G) ∈ Subgroup.pi Set.univ fun _ => A) :
    (h.families w η).1 ⟨_, mem⟩ = (h.charEquiv ⟨_, isChar_sum η y⟩).1 a := by
  obtain ⟨z, hz⟩ := h.covers.exists_mk a.2
  have val (ξ) : ((h.charEquiv ξ).1 a : ℂ) = sgn (ξ.1 ⬝ᵥ z) := by
    rw [← char_eq _ (a := ⟨φ z, h.mem z⟩) hz, h.charEquiv_apply]
  refine Units.ext ?_
  rw [val, sum_dotProduct, AddChar.map_sum, Int.cast_prod, families_eq]
  refine (Units.coe_prod ..).trans (Finset.prod_congr rfl fun j _ => ?_)
  by_cases e : y j = 1
  · simpa [select, e] using val ⟨η.1 j, η.2 j⟩
  · simpa [select, (ZMod.two_cases _).resolve_right e, -map_one] using! map_one (h.charEquiv ⟨η.1 j, η.2 j⟩).1

/-- Proof of 32.9 (b): `Sol(η) = ker η ∖ 0`. -/
private theorem sol_eq (η : {η : Fin w → V μ // ∀ j, IsChar A' φ (η j)}) :
    sol A (Finset.univ.erase 0) select (h.families w η).1 = (Sieve.relations η.1).erase 0 := by
  ext y
  have mem (a : A) : select y (a : G) ∈ Subgroup.pi Set.univ fun _ => A := fun j _ => by
    by_cases e : y j = 1 <;> simp [select, e]
  have iff : TrivialOn (h.families w η).1 (A.map (select y)) ↔ TrivialOn (h.charEquiv ⟨_, isChar_sum η y⟩).1 A :=
    ⟨fun t a ha => (h.families_select η y a (mem a)).symm.trans (t _ ⟨a, ha, rfl⟩), fun t ⟨_, hv⟩ ⟨a, ha, e⟩ => by
      subst e
      exact (h.families_select η y ⟨a, ha⟩ hv).trans (t _ ha)⟩
  have zero (ξ : V μ) : IsChar A φ ξ ↔ ξ = 0 :=
    ⟨fun t => funext fun i => by simpa using t (Pi.single i 1) (h.mem _), fun e z _ => by simp [e]⟩
  simp [sol, iff, h.trivialOn_iff h.le, zero, Sieve.relations]

variable [Finite G] {Δ : ∀ j, Representation G (Y j)}

/-- Proof of 32.9: `P_η = ⨂ j, P_(η_j)`, so that `Φ_η = ⨂ j, P_(η_j) Φ_j`. -/
private theorem proj_families (η : {η : Fin w → V μ // ∀ j, IsChar A' φ (η j)}) :
    Stab.proj (Representation.pi Δ) (h.families w η).1 = piKron fun j => h.proj (Δ j) (η.1 j) := by
  rw [families_eq, proj_piChar]
  exact congrArg _ (funext fun j => by rw [proj, dite_eq_left (η.2 j)])

open Classical in
/-- Proof of 32.9, by (32.2) for all registers: phase estimation maps `|0⟩ ⊗ Ξ` to `∑ η, |η⟩ ⊗ P_η Ξ`. -/
private theorem phases_beside (u : V w → ℂ) {Ξ : (∀ j, Y j) → ℂ}
    (hΞ : (Representation.pi Δ).Fixes (.pi Set.univ fun _ => A') Ξ) :
    phases φ Δ *ᵥ tensorOfTwo u (beside 0 Ξ) =
      tensorOfTwo u (∑ η, beside η.1 (Stab.proj (Representation.pi Δ) (h.families w η).1 *ᵥ Ξ)) := by
  obtain ⟨Φ, hΦ, e⟩ := exists_products hΞ
  have one x : (piKron fun j => sampleOp (Δ j) φ) *ᵥ beside 0 (tensorOfFamily (Φ x)) =
      ∑ η, beside η.1 (Stab.proj (Representation.pi Δ) (h.families w η).1 *ᵥ tensorOfFamily (Φ x)) := by
    simp only [beside_tensorOfFamily, piKron_mulVec_tensorOfFamily, Pi.zero_apply, h.sampleOp_mulVec (hΦ x _),
      MultilinearMap.map_sum, h.proj_families]
    refine (Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun η hη => ?_) fun _ => rfl).symm
    obtain ⟨j, hj⟩ : ∃ j, ¬ IsChar A' φ (η j) := by simpa using hη
    exact funext fun _ => Finset.prod_eq_zero (Finset.mem_univ j) (by simp [proj, hj])
  rw [phases, kronecker_mulVec_tensorOfTwo, one_mulVec, e]
  simp only [beside_sum, beside_smul, mulVec_sum, mulVec_smul, one, Finset.smul_sum]
  rw [Finset.sum_comm]

open Classical in
/-- `Ξ_y = ∑ η with y ∈ ker η, n_η^(-1/2) Φ_η`. -/
private noncomputable def slice (Δ : ∀ j, Representation G (Y j)) (Φ : (∀ j, Y j) → ℂ) (y : V w) : (∀ j, Y j) → ℂ :=
  ∑ η : {η // ∀ j, IsChar A' φ (η j)} with y ∈ Sieve.relations η.1,
    ((√(Sieve.relations η.1).card : ℝ) : ℂ)⁻¹ • Stab.proj (Representation.pi Δ) (h.families w η).1 *ᵥ Φ

open Classical in
/-- Proof of 32.9 (b), the display: the state after the preparation of the superposition of the elements of `ker η`. -/
private theorem display (Φ : (∀ j, Y j) → ℂ) :
    ∑ η, tensorOfTwo (uniformOn (Sieve.relations η.1))
    (beside η.1 (Stab.proj (Representation.pi Δ) (h.families w η).1 *ᵥ Φ)) =
      ∑ y, tensorOfTwo (ket y)
      (∑ η, beside η.1 (Stab.proj (Representation.pi Δ) (h.families w η).1 *ᵥ h.slice Δ Φ y)) := by
  have e η y : Stab.proj (Representation.pi Δ) (h.families w η).1 *ᵥ h.slice Δ Φ y = if y ∈ Sieve.relations η.1 then
      ((√(Sieve.relations η.1).card : ℝ) : ℂ)⁻¹ • Stab.proj (Representation.pi Δ) (h.families w η).1 *ᵥ Φ else 0 := by
    simp only [slice, mulVec_sum, mulVec_smul, mulVec_mulVec, proj_mul_proj, Subtype.val_inj,
      EmbeddingLike.apply_eq_iff_eq]
    simp [apply_ite (· *ᵥ Φ)]
  simp only [e, map_sum (tensorOfTwo _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => funext fun x => ?_
  by_cases hx : x.1 ∈ Sieve.relations η.1 <;> simp [tensorOfTwo_apply, uniformOn, Pi.single_apply, hx, beside]

/-- Proof of 32.9 (b): the result is `Υ' = ∑ y, |y⟩ ⊗ Ξ_y`. -/
private theorem normalOp_mulVec {Φ : (∀ j, Y j) → ℂ} (hΦ : (Representation.pi Δ).Fixes (.pi Set.univ fun _ => A') Φ) :
    normalOp φ Δ *ᵥ tensorOfTwo (ket 0) (beside 0 Φ) = funMatrix (pad μ) *ᵥ ∑ y,
      tensorOfTwo (ket y) (h.slice Δ Φ y) := by
  have prepare (η : Fin w → V μ) (Ξ : (∀ j, Y j) → ℂ) :
      (ctl fun x : ∀ j, V μ × Y j => solOp (Matrix.of fun j => (x j).1)ᵀ 0).submatrix Prod.swap Prod.swap *ᵥ
        tensorOfTwo (ket 0) (beside η Ξ) = tensorOfTwo (uniformOn (Sieve.relations η)) (beside η Ξ) := by
    funext ⟨y, x⟩
    refine (congrFun (submatrix_mulVec_equiv _ _ _ (Equiv.prodComm _ _)) _).trans ?_
    simp only [Function.comp_def, ctl_mulVec, Prod.swap, Equiv.prodComm_symm, Equiv.prodComm_apply, tensorOfTwo_apply,
      mul_comm _ (beside η Ξ x)]
    refine (congrFun (mulVec_smul _ (beside η Ξ x) (ket 0)) y).trans ?_
    rw [solOp_mulVec ⟨0, mulVec_zero _⟩, ← relations_eq]
    by_cases e : (fun j => (x j).1) = η
    · rw [e]; rfl
    · simp [beside, tensorOfTwo_apply, e]
  have fixes y : (Representation.pi Δ).Fixes (.pi Set.univ fun _ => A') (h.slice Δ Φ y) := fun u hu => by
    simp only [slice, mulVec_sum, mulVec_smul]
    exact Finset.sum_congr rfl fun η _ => congrArg _
      (Stab.fixes_proj (h.families w η) (fun _ hg j hj => h.le (hg j hj)) u hu)
  have padded u (Ξ : (∀ j, Y j) → ℂ) : funMatrix (pad μ) *ᵥ tensorOfTwo u Ξ = tensorOfTwo u (beside 0 Ξ) := by
    ext x; simp [pad_mulVec, beside, tensorOfTwo_apply, mul_left_comm]
  rw [normalOp, ← mulVec_mulVec, ← mulVec_mulVec, h.phases_beside _ hΦ, map_sum (tensorOfTwo _), mulVec_sum]
  simp only [prepare]
  rw [h.display]
  simp only [← h.phases_beside _ (fixes _), mulVec_sum, mulVec_mulVec, isUnitary_phases φ Δ, one_mulVec, padded]

/-! ### Lemma 32.6 for `G₀ = G^w`, `K₀ = K^w`, `M = A^w`, `M' = A'^w`, `E = A`, `𝒪 = 𝔽₂^w ∖ 0` -/

/-- `n_η = |ker η|` -/
private def kerCard (η : Fin w → V μ) : ℝ := (Sieve.relations η).card

omit h [Finite G] in
private theorem zero_mem_relations (η : Fin w → V μ) : 0 ∈ Sieve.relations η := by simp [Sieve.relations]

omit h [Finite G] in
private theorem kerCard_pos (η : Fin w → V μ) : 0 < kerCard η :=
  Nat.cast_pos.2 (Finset.card_pos.2 ⟨0, zero_mem_relations η⟩)

/-- The numbers `a(y, η)`: `n_η^(-1/2)` on `Sol(η)`. -/
private noncomputable def amp (y : V w) (χ : Chars (.pi Set.univ fun _ : Fin w => A) (.pi Set.univ fun _ => A')) : ℝ :=
  if y ∈ sol A (Finset.univ.erase 0) select χ.1 then (√(kerCard ((h.families w).symm χ).1))⁻¹ else 0

omit [Finite G] in
private theorem amp_families (y : V w) (η) :
    h.amp y (h.families w η) = if y ∈ (Sieve.relations η.1).erase 0 then (√(kerCard η.1))⁻¹ else 0 := by
  simp only [amp, Equiv.symm_apply_apply, h.sol_eq]

/-- `Υ' = Φ_a + |0⟩ ⊗ Ξ_0` -/
private theorem sum_slice (Φ : (∀ j, Y j) → ℂ) :
    ∑ y, tensorOfTwo (ket y) (h.slice Δ Φ y) = weighted (Representation.pi Δ) Φ h.amp +
      tensorOfTwo (ket 0) (h.slice Δ Φ 0) := by
  classical
  ext ⟨y, x⟩
  simp only [weighted, ← (h.families w).sum_comp, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, tensorOfTwo_apply,
    Pi.single_apply, ite_mul, smul_ite, zero_mul, smul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, h.amp_families]
  obtain rfl | ne := eq_or_ne y 0
  · simp
  · simp [ne, slice, Finset.sum_filter, kerCard, apply_ite Complex.ofReal]

open Classical in
/-- `‖Φ_a‖² = ∑ η, (1 - 1 / n_η) ‖Φ_η‖²` -/
private theorem nsq_weighted_amp (Φ : (∀ j, Y j) → ℂ) : nsq (weighted (Representation.pi Δ) Φ h.amp) =
    ∑ η, (1 - 1 / kerCard η.1) * nsq (Stab.proj (Representation.pi Δ) (h.families w η).1 *ᵥ Φ) := by
  rw [nsq_weighted, ← (h.families w).sum_comp]
  refine Finset.sum_congr rfl fun η _ => congrArg (· * _) ?_
  simp only [h.amp_families, ite_pow, inv_pow, Real.sq_sqrt (kerCard_pos _).le, zero_pow two_ne_zero,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.card_erase_of_mem (zero_mem_relations _), Nat.cast_pred (Finset.card_pos.2 ⟨0, zero_mem_relations _⟩),
    sub_mul, ← kerCard, mul_inv_cancel₀ (kerCard_pos _).ne', one_mul, one_div]

variable (hK : A' ≤ K) {Φ : ∀ j, Y j → ℂ} (hΦ : ∀ j, Hides (Δ j) K (Φ j))
include hK hΦ

omit [Finite G] in
/-- The hypotheses of Lemma 32.6; `ι_y⁻¹(K^w) = K` for `y ≠ 0`. -/
private theorem selection (hw : 0 < w) : Selection (Representation.pi Δ) (.pi Set.univ fun _ => K) (tensorOfFamily Φ)
    (.pi Set.univ fun _ => A) (.pi Set.univ fun _ => A') A (Finset.univ.erase 0) select K where
  hides := Hides.pi hΦ
  abelian := ⟨fun _ hg j hj => h.le (hg j hj),
    fun v hv v' hv' j hj => h.covers.abelianOver.comm _ (hv j hj) _ (hv' j hj)⟩
  le _ hg j hj := hK (hg j hj)
  normal := h.normal
  nonempty := ⟨fun _ => 1, by simpa using Function.ne_iff.2 ⟨⟨0, hw⟩, one_ne_zero⟩⟩
  maps o _ u hu j _ := by by_cases e : o j = 1 <;> simp [select, e, hu, one_mem]
  comap o ho := Subgroup.ext fun g => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (Finset.ne_of_mem_erase ho)
    refine ⟨fun hg => ?_, fun hg j _ => by by_cases e : o j = 1 <;> simp [select, e, hg, one_mem]⟩
    simpa [select, (ZMod.two_cases _).resolve_left hj] using hg j trivial

/-- If `Φ_η ≠ 0`, the `η_j` lie in a subspace of dimension `μ' ≤ μ`, where `2^μ' = |A| / |K ∩ A|`. Hence
`n_η ≥ 2^(w - μ')`; and `𝖼 = 2^μ' / (2^w - 1)`. -/
private theorem exists_dim (hw : 0 < w) : ∃ μ' ≤ μ,
    cst K A (Finset.univ.erase (0 : V w)) = 2 ^ μ' / (2 ^ w - 1) ∧
    ∀ η, Stab.proj (Representation.pi Δ) (h.families w η).1 *ᵥ tensorOfFamily Φ ≠ 0 → 2 ^ (w - μ') ≤ kerCard η.1 := by
  have sel := h.selection hK hΦ hw
  obtain ⟨-, -, -, norm⟩ := components sel.hides sel.abelian sel.le
  obtain ⟨W, hW, count⟩ := h.exists_dual hK
  refine ⟨Module.finrank (ZMod 2) W, by simpa using W.finrank_le, ?_, fun η ne => ?_⟩
  · have ne : (Nat.card (K ⊓ A :) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    rw [cst, ← count, Finset.card_erase_of_mem (Finset.mem_univ _), Nat.cast_pred Finset.univ_nonempty.card_pos,
      Nat.cast_mul, mul_comm (Nat.card _ : ℝ), mul_div_mul_right _ _ ne]
    simp
  · have trivial := trivialOn_piChar.1 (by_contra fun t => ne ((norm (h.families w η)).2 t))
    have mem j : η.1 j ∈ W := (hW _).2 ((h.trivialOn_iff hK ⟨_, η.2 j⟩).1 (trivial j))
    rw [kerCard]
    exact_mod_cast le_card_relations mem

private theorem admissible (hw : μ < w) :
    Admissible (Representation.pi Δ) (tensorOfFamily Φ) A (Finset.univ.erase 0) select K h.amp := fun χ ne y => by
  obtain ⟨μ', dim, cst_eq, large⟩ := h.exists_dim hK hΦ (Nat.zero_lt_of_lt hw)
  refine ⟨by unfold amp; positivity, ?_, fun hy => ite_eq_right hy⟩
  obtain ⟨η, rfl⟩ := (h.families w).surjective χ
  rw [h.amp_families]
  split
  · have one : (1 : ℝ) < 2 ^ w := one_lt_pow₀ one_lt_two (by omega)
    have := mul_le_mul_of_nonneg_right (large η ne) (by positivity : (0 : ℝ) ≤ 2 ^ μ')
    rw [← pow_add, Nat.sub_add_cancel (by omega)] at this
    rw [← Real.sqrt_inv, cst_eq]
    exact Real.sqrt_le_sqrt (by rw [inv_eq_one_div, div_le_div_iff₀ (kerCard_pos _) (sub_pos.2 one)]; linarith)
  · positivity

/-- `‖Φ_a‖² ≥ 1 - 2^(-d)`, as `n_η ≥ 2^(w - μ') ≥ 2^d`. -/
private theorem le_nsq_weighted {d : ℕ} (hd : 1 ≤ d) (hw : w = μ + d) :
    1 - (2 ^ d : ℝ)⁻¹ ≤ nsq (weighted (Representation.pi Δ) (tensorOfFamily Φ) h.amp) := by
  classical
  have sel := h.selection hK hΦ (by omega)
  obtain ⟨μ', dim, -, large⟩ := h.exists_dim hK hΦ (by omega)
  have total := ((h.families w).sum_comp _).trans (Stab.sum_nsq_proj sel.hides sel.abelian sel.le)
  have larger : (2 : ℝ) ^ d ≤ 2 ^ (w - μ') := pow_le_pow_right₀ one_le_two (by omega)
  rw [h.nsq_weighted_amp]
  refine le_of_eq_of_le (by rw [← Finset.mul_sum, total, mul_one]) (Finset.sum_le_sum fun η _ => (?_ :
    (1 - (2 ^ d : ℝ)⁻¹) * nsq (Stab.proj (Representation.pi Δ) (h.families w η).1 *ᵥ tensorOfFamily Φ) ≤ _))
  by_cases ne : Stab.proj (Representation.pi Δ) (h.families w η).1 *ᵥ tensorOfFamily Φ = 0
  · simp [ne, nsq_zero]
  · have := larger.trans (large η ne)
    rw [one_div]
    gcongr
    exact nsq_nonneg _

omit hΦ in
/-- Proof of 32.9 (b), for the operators. The statement is `IsLayer.converts_normal`. -/
theorem within_normalOp {d : ℕ} (hd : 1 ≤ d) {Y : Fin (μ + d) → Type} [∀ j, Fintype (Y j)]
    [∀ j, DecidableEq (Y j)] {Δ : ∀ j, Representation G (Y j)} {Φ : ∀ j, Y j → ℂ} (hΦ : ∀ j, Hides (Δ j) K (Φ j)) :
    Within (nodeRep μ Δ) (K ⊔ A) (2 ^ ((1 - d : ℝ) / 2))
      (normalOp φ Δ *ᵥ funMatrix (freshAll μ) *ᵥ tensorOfFamily Φ) := by
  have sel := h.selection hK hΦ (by omega)
  let Ξ := h.slice Δ (tensorOfFamily Φ)
  let Υ := selected (Representation.pi Δ) (tensorOfFamily Φ) A (Finset.univ.erase 0) select K
  have state : normalOp φ Δ *ᵥ funMatrix (freshAll μ) *ᵥ tensorOfFamily Φ =
      funMatrix (pad μ) *ᵥ ∑ y, tensorOfTwo (ket y) (Ξ y) := by
    rw [← h.normalOp_mulVec (sel.hides.fixes sel.le), fresh_mulVec, beside_tensorOfFamily]
    rfl
  have unit : nsq (∑ y, tensorOfTwo (ket y) (Ξ y)) = 1 := by
    rw [← nsq_mulVec_of_isometry _ (funMatrix_isometry (pad_injective (μ := μ))), ← state]
    rw [nsq_mulVec_of_isometry _ (isUnitary_normalOp ..), nsq_mulVec_of_isometry _ (funMatrix_isometry fresh_injective),
      sel.hides.nsq_eq]
  have perp : braket Υ (tensorOfTwo (ket 0) (Ξ 0)) = 0 := by
    simp only [Υ]
    rw [selected_eq, braket_smul_left, braket_sum_left, Finset.sum_eq_zero fun y hy => ?_, mul_zero]
    rw [braket_tensorOfTwo, braket_ket, ite_eq_right (Finset.ne_of_mem_erase hy), zero_mul]
  have inner : 1 - (2 ^ d : ℝ)⁻¹ ≤ (braket Υ (∑ y, tensorOfTwo (ket y) (Ξ y))).re := by
    have nsq_le_inner := (Complex.le_def.1 (sel.nsq_le (h.admissible hK hΦ (by omega)))).1
    rw [h.sum_slice, braket, dotProduct_add, ← braket, ← braket, perp, add_zero]
    exact (h.le_nsq_weighted hK hΦ hd rfl).trans nsq_le_inner
  refine state ▸ within_pad
    ⟨unit, Υ, sel.hides_selected, (knorm_sub_le_sqrt unit sel.hides_selected.nsq_eq inner).trans_eq ?_⟩
  rw [div_eq_mul_one_div, Real.rpow_mul zero_le_two, Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_natCast,
    Real.sqrt_eq_rpow, div_eq_mul_inv 2]

end IsLayer

end

/-! ## The operators of the circuits -/

open Staged
open scoped Kronecker

namespace Action.Is

variable {w μ : ℕ} {G Γ Y : Type} [Group G] [Fintype Y] [DecidableEq Y] [Enc Γ] {e : G → Γ}
  {T : Fin w → Action Γ Y} {Δ : Fin w → Representation G Y} (h : ∀ j, (T j).Is e (Δ j))
include h

theorem byBits : (Action.byBits (e 1) T).Is e (Stab.byBits Δ) := fun g => by
  simp only [Action.byBits, mat_onSnd, mat_each, mat_given, ← apply_ite e, h _ _]
  rfl

omit h in
/-- PAPER. Definition 32.3: the circuit `Action.byBits` carries out `∑ y, |y⟩⟨y| ⊗ Δ_y`, where `Δ_y(g)` is the product
of the `Δ_j(g)` for `y_j = 1` and of the identity for the others. -/
theorem mat_byBits (h : ∀ j, (T j).Is e (Δ j)) (g : G) (x x' : V w × (Fin w → Y)) :
    (Action.byBits (e 1) T (e g)).mat x x' =
      if x.1 = x'.1 then ∏ j, (if x.1 j = 1 then (Δ j).act g else 1) (x.2 j) (x'.2 j) else 0 := by
  rw [byBits h g]
  simp [Stab.byBits, Representation.ctl, Ket.ctl, Representation.comp, Representation.pi, piKron, select,
    apply_ite (Representation.act _), Representation.act_one]

theorem onNode : (Action.onNode (e 1) μ T).Is e (nodeRep μ Δ) := fun g => by
  rw [Action.onNode, mat_seq, mat_seq, swept, mat_cleanBut, Matrix.mul_one, Matrix.one_mul]
  exact byBits (fun j => (h j).after) g

variable (φ : V μ → G)

theorem mat_estimates : (estimates (fun z => e (φ z)) T).mat = phases φ Δ := by
  ext
  simp [estimates, (h _).mat_estimate, phases, Ket.ctl, one_apply]

theorem mat_central : (central (fun z => e (φ z)) T).mat = centralOp leastRel φ Δ := by
  simp only [central, mat_seq, swept, mat_cleanBut, Matrix.mul_one, Matrix.one_mul, mat_writes, mat_estimates h,
    centralOp]

theorem mat_normal : (normal (fun z => e (φ z)) T).mat = normalOp φ Δ := by
  simp only [normal, mat_seq, swept, mat_cleanBut, Matrix.mul_one, mat_adj, mat_estimates h, mat_onFst, mat_solve,
    normalOp]

end Action.Is

/-! ## Registers of different kinds -/

section
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- What is proved of the operators on the given registers holds of those on the padded registers. -/
theorem nearlyHidesOn_of_embeds {pad : Y → X} (inj : pad.Injective) {U' U} (h : Embeds pad U' U) {G S : Type} [Group G]
    [Fintype S] {Δ' : Representation G X} {Δ : Representation G Y} {K δ} {start : S → Y} {Φ : S → ℂ}
    (acts : ∀ g, Embeds pad (Δ'.act g) (Δ.act g)) (near : NearlyHides Δ.act K δ (U *ᵥ funMatrix start *ᵥ Φ)) :
    NearlyHidesOn pad Δ'.act K δ (U' *ᵥ funMatrix (fun s => pad (start s)) *ᵥ Φ) := by
  rw [← funMatrix_mul start pad, ← mulVec_mulVec, h.mulVec]
  refine ⟨fun x hx => funMatrix_mulVec_of_ne (fun y e => hx ⟨y, e.symm⟩) _, ?_⟩
  convert near using 1
  · exact funext fun g => Matrix.ext ((acts g).entry inj)
  · exact funext (funMatrix_mulVec_apply inj _)

variable {G Γ : Type} [Group G]

theorem Action.IsOn.exists_embeds {T : Action Γ X} {e : G → Γ} {pad : Y ↪ X} {Δ : Representation G Y}
    (h : T.IsOn e pad Δ) : ∃ Δ' : Representation G X, T.Is e Δ' ∧ ∀ g, Embeds pad (Δ'.act g) (Δ.act g) :=
  h.imp fun Δ' h => ⟨h.1, fun g =>
    .of_isometry pad.injective pad.injective (Δ'.unitary g) (Δ.unitary g) (congrFun₂ (h.2 g))⟩

end

/-- PAPER. Convention A.9, on ancilla qubits. A register is padded: `R` consists of it and of idle qubits `Z`, which
hold `z`. -/
theorem padding :
    ∀ (G Γ R Y Z : Type) [Group G] [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y] [Fintype Z] (code : G → Γ)
      (T : Action Γ Y) (Δ : Representation G Y) (parts : R ≃ Y × Z) (z : Z), T.Is code Δ →
      Action.IsOn (fun g => through parts (T.beside Z g)) code ((Function.Embedding.sectL Y z).trans parts.symm) Δ := by
  intro G Γ R Y Z _ _ _ _ _ _ code T Δ parts z h
  classical
  refine ⟨⟨fun g => ((Δ.beside Z).act g).submatrix parts parts, by simp [Representation.act_one], fun g g' => ?_,
    fun g => ((Δ.beside Z).unitary g).submatrix parts⟩, fun g => ?_, fun g => ?_⟩
  · rw [Representation.act_mul, submatrix_mul_equiv]
  · rw [mat_through, h.beside g]
  · ext
    simp [Representation.beside]

/-! ## Proposition 32.9 -/

theorem Within.nearlyHides {G Y : Type} [Group G] [Fintype Y] [DecidableEq Y] {Δ : Representation G Y}
    {K : Subgroup G} {δ : ℝ} {ψ : Y → ℂ} (h : Within Δ K δ ψ) : NearlyHides Δ.act K δ ψ :=
  have ⟨Φ, hides, le⟩ := h.near
  ⟨Φ, ⟨Δ, rfl, hides⟩, le⟩

variable {G Γ R : Type} [Group G] [Enc Γ] [Fintype R] [DecidableEq R] {code : G → Γ} {μ w d : ℕ} {A A' K : Subgroup G}
  {φ : V μ → G}

section
variable {Y : Fin w → Type} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] {pad : ∀ j, Y j ↪ R}
  {Δ : ∀ j, Representation G (Y j)} {T : Fin w → Action Γ R} {Φ : ∀ j, Y j → ℂ}

/-- The representations `Δ'` on the padded registers; it is enough to consider the operators on the given registers. -/
private theorem exists_padded (acts : ∀ j, (T j).IsOn code (pad j) (Δ j)) :
    ∃ Δ' : Fin w → Representation G R, (∀ j, (T j).Is code (Δ' j)) ∧
      (∀ j g, Embeds (pad j) ((Δ' j).act g) ((Δ j).act g)) ∧ ∀ {C U δ}, Embeds (padNodes μ (pad ·)) C.mat U →
        Within (nodeRep μ Δ) K δ (U *ᵥ funMatrix (freshAll μ) *ᵥ tensorOfFamily Φ) → Converts code pad T Φ C K δ := by
  choose Δ' is acts using fun j => (acts j).exists_embeds
  have inj j := Function.injective_id (α := V μ).prodMap (pad j).injective
  refine ⟨Δ', is, acts, fun same near => ?_⟩
  simp only [Converts, funext (Action.Is.onNode is), mat_seq, mat_map, ← mulVec_mulVec]
  exact nearlyHidesOn_of_embeds (Function.injective_id.prodMap (.piMap inj)) same (start := freshAll μ)
    (embeds_nodeRep acts) near.nearlyHides

end

namespace IsLayer

variable [Finite G]

/-- PAPER. Proposition 32.9 (a), for every choice `y` of nonzero elements of the kernels, and for the circuit `central`,
which makes one such choice. -/
theorem converts_central (h : IsLayer A A' φ) (hK : A' ≤ K) (hc : Central A A') {Y : Fin (μ + 1) → Type}
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] {pad : ∀ j, Y j ↪ R} {Δ : ∀ j, Representation G (Y j)}
    {T : Fin (μ + 1) → Action Γ R} {Φ : ∀ j, Y j → ℂ} (acts : ∀ j, (T j).IsOn code (pad j) (Δ j))
    (hides : ∀ j, Hides (Δ j) K (Φ j)) :
    (∀ y : (Fin (μ + 1) → V μ) → V (μ + 1), (∀ η, IsRelation η (y η)) → Converts code pad T Φ
      (estimates (fun z => code (φ z)) T ⨾ writes (fun x => (x.1 + y fun j => (x.2 j).1, x.2)) (·.1)) (K ⊔ A) 0) ∧
    Converts code pad T Φ (central (fun z => code (φ z)) T) (K ⊔ A) 0 := by
  obtain ⟨Δ', is, padded, enough⟩ := exists_padded (μ := μ) (K := K ⊔ A) (Φ := Φ) acts
  have anyChoice (y) (hy : ∀ η, IsRelation η (y η)) {C} (e : C.mat = centralOp y φ Δ') :
      Converts code pad T Φ C (K ⊔ A) 0 :=
    enough (U := centralOp y φ Δ) (e ▸ embeds_centralOp padded y φ) (h.hides_centralOp hK hc hy hides).within
  refine ⟨fun y hy => anyChoice y hy ?_, anyChoice _ (isRelation_leastRel μ.lt_succ_self) (Action.Is.mat_central is φ)⟩
  rw [mat_seq, mat_writes, Action.Is.mat_estimates is, centralOp]

/-- PAPER. Proposition 32.9 (b), for the circuit `normal`. -/
theorem converts_normal (h : IsLayer A A' φ) (hK : A' ≤ K) (hd : 1 ≤ d) {Y : Fin (μ + d) → Type}
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] {pad : ∀ j, Y j ↪ R} {Δ : ∀ j, Representation G (Y j)}
    {T : Fin (μ + d) → Action Γ R} {Φ : ∀ j, Y j → ℂ} (acts : ∀ j, (T j).IsOn code (pad j) (Δ j))
    (hides : ∀ j, Hides (Δ j) K (Φ j)) :
    Converts code pad T Φ (Stab.normal (fun z => code (φ z)) T) (K ⊔ A) (2 ^ ((1 - d : ℝ) / 2)) := by
  obtain ⟨Δ', is, padded, enough⟩ := exists_padded (μ := μ) (K := K ⊔ A) (Φ := Φ) acts
  exact enough (Action.Is.mat_normal is φ ▸ embeds_normalOp padded φ) (h.within_normalOp hK hd hides)

/-! ### Registers with the same basis states -/

omit [Enc Γ] [Finite G] in
private theorem isOn_refl {T : Action Γ R} {Δ : Representation G R} (acts : T.Is code Δ) : T.IsOn code (.refl R) Δ :=
  ⟨Δ, acts, fun _ => rfl⟩

/-- PAPER. Proposition 32.9 (a), `converts_central`, if no register is padded. -/
theorem hidesUnder_central (h : IsLayer A A' φ) (hK : A' ≤ K) (hc : Central A A') {Δ : Fin (μ + 1) → Representation G R}
    {T : Fin (μ + 1) → Action Γ R} {Φ : Fin (μ + 1) → R → ℂ} (acts : ∀ j, (T j).Is code (Δ j))
    (hides : ∀ j, Hides (Δ j) K (Φ j)) :
    HidesUnder (fun g => (Action.onNode (code 1) μ T (code g)).mat) (K ⊔ A)
      ((map (fresh μ) ⨾ central (fun z => code (φ z)) T).mat *ᵥ fun x => ∏ j, Φ j (x j)) := by
  obtain ⟨-, Ψ, hidden, near⟩ := (h.converts_central hK hc (fun j => isOn_refl (acts j)) hides).2
  obtain rfl := sub_eq_zero.1
    (nsq_eq_zero_iff.1 ((Real.sqrt_eq_zero (nsq_nonneg _)).1 (near.antisymm (Real.sqrt_nonneg _))))
  exact hidden

/-- PAPER. Proposition 32.9 (b), `converts_normal`, if no register is padded. -/
theorem nearlyHides_normal (h : IsLayer A A' φ) (hK : A' ≤ K) (hd : 1 ≤ d) {Δ : Fin (μ + d) → Representation G R}
    {T : Fin (μ + d) → Action Γ R} {Φ : Fin (μ + d) → R → ℂ} (acts : ∀ j, (T j).Is code (Δ j))
    (hides : ∀ j, Hides (Δ j) K (Φ j)) :
    NearlyHides (fun g => (Action.onNode (code 1) μ T (code g)).mat) (K ⊔ A) (2 ^ ((1 - d : ℝ) / 2))
      ((map (fresh μ) ⨾ Stab.normal (fun z => code (φ z)) T).mat *ᵥ fun x => ∏ j, Φ j (x j)) :=
  (h.converts_normal hK hd (fun j => isOn_refl (acts j)) hides).2

end IsLayer

end QL.Stab
