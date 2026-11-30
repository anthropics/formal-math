/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Stab.Conversion.Rules
import QL.Comb.Average
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Isotypic components; a state that hides `K E` (Lemmas 32.5, 32.6) -/

public section

namespace QL.Stab

open Crypto.Quantum Matrix QL.Ket QL.Sieve F2
open scoped ComplexOrder

variable {G Y : Type} [Group G] [Fintype Y] [DecidableEq Y]

/-- PAPER. Lemma 32.5, the hypothesis on `M'` and `M` in the printed words. -/
theorem abelianOver_iff {M M' : Subgroup G} : AbelianOver M M' ↔
    M' ≤ M ∧ ∃ _ : (M'.subgroupOf M).Normal, IsMulCommutative (M ⧸ M'.subgroupOf M) := by
  refine ⟨fun h => ?_, fun ⟨le, _, h⟩ => ⟨le, fun v hv v' hv' => ?_⟩⟩
  · have : (M'.subgroupOf M).Normal :=
      ⟨fun u hu v => by simpa [Subgroup.mem_subgroupOf] using mul_mem (h.comm v v.2 u u.2) hu⟩
    refine ⟨h.le, this, ⟨⟨fun a b => ?_⟩⟩⟩
    induction a using QuotientGroup.induction_on with | H a => ?_
    induction b using QuotientGroup.induction_on with | H b => ?_
    exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf, mul_assoc] using h.comm _ b⁻¹.2 _ a⁻¹.2)
  · simpa [Subgroup.mem_subgroupOf, mul_assoc] using
      QuotientGroup.eq.1 (h.is_comm.comm ((⟨v', hv'⟩ : M)⁻¹ : M) ((⟨v, hv⟩ : M)⁻¹ : M))

variable {Δ : Representation G Y} {K M M' : Subgroup G} {Φ Ξ Ξ' : Y → ℂ}

section
variable [Finite G]

theorem star_char {H : Type} [Group H] [Finite H] (η : H →* ℂˣ) (v : H) : star (η v : ℂ) = η v⁻¹ := by
  have : ‖(η v : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (n := Nat.card H)
    (by rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]) Nat.card_pos.ne'
  simp [Complex.inv_def, Complex.normSq_eq_norm_sq, this]

open Classical in
theorem sum_char {H : Type} [Group H] [Fintype H] (η : H →* ℂˣ) :
    ∑ v, (η v : ℂ) = if η = 1 then (Nat.card H : ℂ) else 0 := by
  have e : (Units.coeHom ℂ).comp η = 1 ↔ η = 1 := by simp [MonoidHom.ext_iff]
  simpa [e] using sum_hom_units ((Units.coeHom ℂ).comp η)

theorem proj_eq [Fintype M] (η : M →* ℂˣ) :
    proj Δ η = (Nat.card M : ℂ)⁻¹ • ∑ v : M, (η v⁻¹ : ℂ) • Δ.act v := by
  simp only [proj, star_char]
  congr!

theorem proj_mulVec [Fintype M] (η : M →* ℂˣ) :
    proj Δ η *ᵥ Ξ = (Nat.card M : ℂ)⁻¹ • ∑ v : M, (η v⁻¹ : ℂ) • Δ.act v *ᵥ Ξ := by
  simp only [proj_eq, smul_mulVec, sum_mulVec]

theorem proj_conjTranspose (η : M →* ℂˣ) : (proj Δ η)ᴴ = proj Δ η := by
  have := Fintype.ofFinite M
  simp only [proj_eq, conjTranspose_smul, conjTranspose_sum, star_char, ← Δ.act_inv, star_inv₀, star_natCast]
  rw [← Equiv.sum_comp (Equiv.inv M)]
  simp

theorem act_mul_proj (η : M →* ℂˣ) (v : M) : Δ.act v * proj Δ η = (η v : ℂ) • proj Δ η := by
  have := Fintype.ofFinite M
  rw [proj_eq, Matrix.mul_smul, smul_comm (η v : ℂ), Matrix.mul_sum, Finset.smul_sum (r := (η v : ℂ))]
  refine congrArg _ (Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun u => ?_)
  simp [Δ.act_mul, smul_smul, mul_left_comm (η v : ℂ)]

private theorem act_proj (η : M →* ℂˣ) (v : M) : Δ.act v *ᵥ proj Δ η *ᵥ Ξ = (η v : ℂ) • proj Δ η *ᵥ Ξ := by
  rw [mulVec_mulVec, act_mul_proj, smul_mulVec]

open Classical in
theorem proj_mul_proj (η η' : M →* ℂˣ) : proj Δ η * proj Δ η' = if η = η' then proj Δ η else 0 := by
  have := Fintype.ofFinite M
  have e := sum_char (η' / η)
  have iff : η' / η = 1 ↔ η = η' := by simp [MonoidHom.ext_iff, div_eq_one, eq_comm (a := η _)]
  simp only [MonoidHom.div_apply, iff] at e
  conv_lhs => rw [proj_eq η]
  simp only [Matrix.smul_mul, Finset.sum_mul, act_mul_proj, smul_smul, ← Finset.sum_smul, map_inv, ← Units.val_mul,
    inv_mul_eq_div, e]
  split
  · subst η'; rw [div_self (NeZero.ne (Nat.card M : ℂ)), one_smul]
  · simp

/-- `P_η` fixes the vectors of the isotypic component. -/
theorem proj_mulVec_eq_iff (η : M →* ℂˣ) : proj Δ η *ᵥ Ξ = Ξ ↔ ∀ v : M, Δ.act v *ᵥ Ξ = (η v : ℂ) • Ξ := by
  have := Fintype.ofFinite M
  refine ⟨fun h v => by rw [← h, act_proj], fun h => ?_⟩
  simp [proj_mulVec, h, smul_smul, ← Nat.cast_smul_eq_nsmul ℂ]

/-- PAPER. After Lemma 32.5: `P_η` is the orthogonal projection (Hermitian, idempotent) onto the isotypic component for
`η`; this holds on the whole space, so on the vectors that `Δ(M')` fixes. -/
theorem proj_isProjection (Δ : Representation G Y) (η : M →* ℂˣ) :
    (proj Δ η)ᴴ = proj Δ η ∧ proj Δ η * proj Δ η = proj Δ η ∧
    ∀ Ξ, proj Δ η *ᵥ Ξ = Ξ ↔ ∀ v : M, Δ.act v *ᵥ Ξ = (η v : ℂ) • Ξ :=
  ⟨proj_conjTranspose η, (proj_mul_proj η η).trans (ite_eq_left rfl), fun _ => proj_mulVec_eq_iff η⟩

theorem braket_proj {η η' : M →* ℂˣ} (h : η ≠ η') : braket (proj Δ η *ᵥ Ξ) (proj Δ η' *ᵥ Ξ') = 0 := by
  rw [braket_mulVec, proj_conjTranspose, mulVec_mulVec, proj_mul_proj, ite_eq_right h.symm]
  simp [braket]

/-- The characters of `M` that are trivial on `M'` detect `M'`. -/
theorem AbelianOver.exists_char_ne (hM : AbelianOver M M') {v : M} (hv : ↑v ∉ M') : ∃ η : Chars M M', η.1 v ≠ 1 := by
  obtain ⟨-, _, _⟩ := abelianOver_iff.1 hM
  let : CommGroup (M ⧸ M'.subgroupOf M) := { mul_comm := mul_comm' }
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (M ⧸ M'.subgroupOf M) ℂ (a := v)
    (mt (QuotientGroup.eq_one_iff v).1 hv)
  exact ⟨⟨χ.comp (QuotientGroup.mk' _), fun u hu =>
    (congrArg χ ((QuotientGroup.eq_one_iff u).2 hu)).trans χ.map_one⟩, hχ⟩

/-- The characters that are trivial on `M'` form a group. -/
private def chars (M M' : Subgroup G) : Subgroup (M →* ℂˣ) where
  carrier := {η | TrivialOn η M'}
  one_mem' _ _ := rfl
  mul_mem' h h' v hv := by simp [h v hv, h' v hv]
  inv_mem' h v hv := by simp [h v hv]

open Classical in
private theorem sum_chars (hM : AbelianOver M M') (v : M) :
    ∑ η : Chars M M', (η.1 v : ℂ) = if ↑v ∈ M' then (Nat.card (Chars M M') : ℂ) else 0 := by
  refine (@sum_char (chars M M') _ (show Fintype (Chars M M') from inferInstance)
    ⟨⟨(·.1 v), rfl⟩, fun _ _ => rfl⟩).trans (if_congr ⟨fun h => by_contra fun hv => ?_,
    fun hv => MonoidHom.ext fun η => η.2 v hv⟩ rfl rfl)
  obtain ⟨η, hη⟩ := hM.exists_char_ne hv
  exact hη (DFunLike.congr_fun h η)

theorem sum_proj (hM : AbelianOver M M') (h : Δ.Fixes M' Ξ) : ∑ η : Chars M M', proj Δ η.1 *ᵥ Ξ = Ξ := by
  classical
  have := Fintype.ofFinite M
  have count : ∑ v : M, (if ↑v ∈ M' then (Nat.card (Chars M M') : ℂ) else 0) = Nat.card M := by
    simp only [← sum_chars hM]
    rw [Finset.sum_comm, Fintype.sum_eq_single ⟨1, fun _ _ => rfl⟩ fun η hη => ?_]
    · simp
    · rw [sum_char, ite_eq_right fun e => hη (Subtype.ext e)]
  have term (v : M) : (if ↑v ∈ M' then (Nat.card (Chars M M') : ℂ) else 0) • Δ.act v *ᵥ Ξ =
      (if ↑v ∈ M' then (Nat.card (Chars M M') : ℂ) else 0) • Ξ := by
    split
    exacts [by rw [h _ ‹_›], by simp]
  simp only [proj_mulVec, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_chars hM, Subgroup.coe_inv, inv_mem_iff, term, count]
  rw [smul_smul, inv_mul_cancel₀ (NeZero.ne (Nat.card M : ℂ)), one_smul]

theorem fixes_proj (η : Chars M M') (hM : M' ≤ M) : Δ.Fixes M' (proj Δ η.1 *ᵥ Ξ) := fun u hu => by
  simpa [η.2 ⟨u, hM hu⟩ hu] using act_proj (Δ := Δ) (Ξ := Ξ) η.1 ⟨u, hM hu⟩

omit [Finite G] in
/-- The group `G` acts on the space `ℋ'` of the vectors that `Δ(M')` fixes, … -/
private theorem fixes_act [hn : M'.Normal] (h : Δ.Fixes M' Ξ) (g : G) : Δ.Fixes M' (Δ.act g *ᵥ Ξ) := fun u hu => by
  conv_rhs => rw [← h _ (hn.conj_mem' u hu g)]
  simp [← Δ.act_mul, ← mul_assoc]

omit [Finite G] in
/-- … where `Δ(g) Δ(v) Δ(g)⁻¹ = Δ(v)`; … -/
private theorem act_conj [M'.Normal] (hc : Central M M') (h : Δ.Fixes M' Ξ) (g : G) (v : M) :
    Δ.act g *ᵥ Δ.act v *ᵥ Δ.act g⁻¹ *ᵥ Ξ = Δ.act v *ᵥ Ξ := by
  conv_rhs => rw [← fixes_act h v _ (hc g v v.2)]
  simp [← Δ.act_mul, mul_assoc]

/-- … so `P_η` commutes with `Δ(g)`. -/
private theorem act_proj_comm [M'.Normal] (hc : Central M M') (h : Δ.Fixes M' Ξ) (η : M →* ℂˣ) (g : G) :
    Δ.act g *ᵥ proj Δ η *ᵥ Ξ = proj Δ η *ᵥ Δ.act g *ᵥ Ξ := by
  have := Fintype.ofFinite M
  have e (v : M) : Δ.act g *ᵥ Δ.act v *ᵥ Ξ = Δ.act v *ᵥ Δ.act g *ᵥ Ξ := by
    rw [← act_conj hc (fixes_act h g) g v, mulVec_mulVec Ξ (Δ.act g⁻¹), ← Δ.act_mul, inv_mul_cancel, Δ.act_one,
      one_mulVec]
  simp only [proj_mulVec, mulVec_smul, mulVec_sum, e]

/-- The display, first equation: `⟨Φ_η, Δ(g) Φ_η⟩ = ⟨Φ, Δ(g) P_η Φ⟩`. -/
private theorem coeff_proj_left (η : M →* ℂˣ) {g : G} (comm : Δ.act g *ᵥ proj Δ η *ᵥ Φ = proj Δ η *ᵥ Δ.act g *ᵥ Φ) :
    Δ.coeff (proj Δ η *ᵥ Φ) g = braket Φ (Δ.act g *ᵥ proj Δ η *ᵥ Φ) := by
  have idem : proj Δ η * proj Δ η = proj Δ η := (proj_mul_proj η η).trans (ite_eq_left rfl)
  rw [Representation.coeff, comm]
  conv_rhs => rw [← idem, ← mulVec_mulVec, braket_mulVec, proj_conjTranspose]

/-- The second equation: `⟨Φ, Δ(g) P_η Φ⟩ = |M|⁻¹ ∑ v' ∈ M, conj(η(v')) c_Φ(g v')`. -/
private theorem braket_act_proj [Fintype M] (η : M →* ℂˣ) (g : G) : braket Φ (Δ.act g *ᵥ proj Δ η *ᵥ Φ) =
    (Nat.card M : ℂ)⁻¹ * ∑ v' : M, star (η v' : ℂ) * Δ.coeff Φ (g * v') := by
  simp only [proj_mulVec, mulVec_smul, mulVec_sum, braket_smul_right, braket_sum_right, star_char, Representation.coeff,
    Δ.act_mul, mulVec_mulVec]

omit [Finite G] in
/-- All terms vanish unless `g ∈ K M`. -/
private theorem coeff_eq_zero (h : Hides Δ K Φ) {g : G} (hg : g ∉ K ⊔ M) (v' : M) : Δ.coeff Φ (g * v') = 0 :=
  h.zero _ fun e => hg <| by
    simpa using mul_mem (Subgroup.mem_sup_left e) (Subgroup.mem_sup_right (inv_mem v'.2) : _ ∈ K ⊔ M)

section Coset

open scoped Pointwise

/-- For `g = k v ∈ K v` we have `g v' ∈ K` if and only if `v' ∈ v⁻¹ (K ∩ M)`; … -/
private theorem mul_mem_iff_coset {G : Type} [Group G] {K M : Subgroup G} {k : G} (hk : k ∈ K) (v v' : M) :
    k * v * v' ∈ K ↔ v' ∈ v⁻¹ • (K.subgroupOf M : Set M) := by
  simp [Set.mem_smul_set_iff_inv_smul_mem, Subgroup.mem_subgroupOf, mul_assoc, mul_mem_cancel_left hk]

open Classical in
/-- … and the sum of `conj η` over this set is `η(v) |K ∩ M|` if `η` is trivial on `K ∩ M`, and `0` otherwise. -/
private theorem sum_coset [Fintype M] (η : M →* ℂˣ) (v : M) :
    ∑ v' with v' ∈ v⁻¹ • (K.subgroupOf M : Set M), star (η v' : ℂ) =
      if TrivialOn η K then (η v : ℂ) * Nat.card (K ⊓ M :) else 0 := by
  have e := sum_char (η⁻¹.comp (K.subgroupOf M).subtype)
  have card : Nat.card (K.subgroupOf M) = Nat.card (K ⊓ M :) := by
    rw [← Subgroup.inf_subgroupOf_right, Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv]
  have triv : η⁻¹.comp (K.subgroupOf M).subtype = 1 ↔ TrivialOn η K := by
    simp [MonoidHom.ext_iff, TrivialOn, Subgroup.mem_subgroupOf]
  simp only [triv, card] at e
  rw [← mul_zero (η v : ℂ), ← mul_ite, ← e, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun u _ => v⁻¹ * u) (fun u _ => by simp [Set.mem_smul_set_iff_inv_smul_mem])
    (fun _ _ _ _ e => Subtype.ext (mul_left_cancel e)) (fun v' hv' => ?_) fun u _ => by simp [star_char, mul_comm]
  obtain ⟨u, hu, rfl⟩ := (Finset.mem_filter.1 hv').2
  exact ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩

open Classical in
/-- The display for `g = k v ∈ K v`. -/
private theorem coeff_proj (h : Hides Δ K Φ) (η : M →* ℂˣ) {k : G} (hk : k ∈ K) (v : M)
    (comm : Δ.act (k * v) *ᵥ proj Δ η *ᵥ Φ = proj Δ η *ᵥ Δ.act (k * v) *ᵥ Φ) : Δ.coeff (proj Δ η *ᵥ Φ) (k * v) =
      η v * ((if TrivialOn η K then Nat.card (K ⊓ M :) / Nat.card M else 0 : ℝ) : ℂ) := by
  have := Fintype.ofFinite M
  have term (v' : M) : Δ.coeff Φ (k * v * v') = if v' ∈ v⁻¹ • (K.subgroupOf M : Set M) then 1 else 0 := by
    rw [← mul_mem_iff_coset hk, Representation.coeff, (hides_iff.1 h).2]
  rw [coeff_proj_left η comm, braket_act_proj]
  simp only [term, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, sum_coset]
  split
  · push_cast; ring
  · simp

end Coset

open Classical in
theorem nsq_proj (h : Hides Δ K Φ) (η : M →* ℂˣ) :
    nsq (proj Δ η *ᵥ Φ) = if TrivialOn η K then (Nat.card (K ⊓ M :) / Nat.card M : ℝ) else 0 := by
  have := coeff_proj h η K.one_mem 1 (by simp [Δ.act_one])
  rwa [Representation.coeff, Subgroup.coe_one, mul_one, Δ.act_one, one_mulVec, braket_self, map_one, Units.val_one,
    one_mul, Complex.ofReal_inj] at this

/-- Proof of 32.4 (d): `Π` is `P_η` for the trivial character, so the orthogonal projection onto the vectors that `Δ(E)`
fixes; … -/
private theorem avg_eq (E : Subgroup G) : Δ.avg E = proj Δ (1 : E →* ℂˣ) := by simp [Representation.avg, proj]

/-- … it commutes with `Δ(G)`, as `E` is normal. -/
private theorem act_avg_comm (E : Subgroup G) [E.Normal] (g : G) :
    Δ.act g *ᵥ proj Δ (1 : E →* ℂˣ) *ᵥ Φ = proj Δ (1 : E →* ℂˣ) *ᵥ Δ.act g *ᵥ Φ := by
  have := Fintype.ofFinite E
  simp only [proj_mulVec, mulVec_smul, mulVec_sum]
  exact congrArg _ (Fintype.sum_equiv (MulAut.conjNormal g).toEquiv _ _ fun u => by simp [← Δ.act_mul])

section Projection

open scoped Pointwise

variable {E : Subgroup G}

/-- Proof of 32.4 (d): `⟨Φ, Δ(g) Π Φ⟩ = |E|⁻¹ |g E ∩ K|`. -/
private theorem braket_avg (h : Hides Δ K Φ) (g : G) :
    braket Φ (Δ.act g *ᵥ proj Δ (1 : E →* ℂˣ) *ᵥ Φ) = (Nat.card E : ℂ)⁻¹ * (g • (E : Set G) ∩ K).ncard := by
  classical
  have := Fintype.ofFinite E
  have term (u : E) : Δ.coeff Φ (g * u) = if g * u ∈ K then 1 else 0 := by rw [Representation.coeff, (hides_iff.1 h).2]
  have set : g • (E : Set G) ∩ K = (fun u : E => g * u) '' (Finset.univ.filter fun u : E => g * u ∈ K :) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_smul_set, smul_eq_mul, SetLike.mem_coe, Set.mem_image, Finset.coe_filter,
      Set.mem_ofPred_eq, Finset.mem_univ, true_and, Subtype.exists]
    grind
  rw [set, Set.ncard_image_of_injective _ fun u v e => Subtype.ext (mul_left_cancel e), Set.ncard_coe_finset,
    braket_act_proj]
  simp [term]

omit [Finite G] in
/-- `g E ∩ K` is empty if `g ∉ K E`, … -/
private theorem coset_inter_eq_empty {g : G} (hg : g ∉ K ⊔ E) : g • (E : Set G) ∩ K = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨⟨u, hu, e⟩, hK⟩ => hg <| by
    simpa [← e] using mul_mem (Subgroup.mem_sup_left hK) (Subgroup.mem_sup_right (inv_mem hu) : _ ∈ K ⊔ E)

/-- … and otherwise a coset of `K ∩ E`. -/
private theorem coset_inter_eq_coset {G : Type} [Group G] {K E : Subgroup G} [E.Normal] {g : G} (hg : g ∈ K ⊔ E) :
    ∃ k : G, g • (E : Set G) ∩ K = k • ((K ⊓ E :) : Set G) := by
  obtain ⟨k, hk, u, hu, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  refine ⟨k, Set.ext fun x => ?_⟩
  simp [Set.mem_smul_set_iff_inv_smul_mem, mul_assoc, mul_mem_cancel_left, hk, hu, and_comm]

open Classical in
/-- The steps together. -/
private theorem coeff_avg (h : Hides Δ K Φ) [E.Normal] (g : G) : Δ.coeff (proj Δ (1 : E →* ℂˣ) *ᵥ Φ) g =
    if g ∈ K ⊔ E then ((Nat.card (K ⊓ E :) / Nat.card E : ℝ) : ℂ) else 0 := by
  rw [coeff_proj_left _ (act_avg_comm E g), braket_avg h]
  split
  · next hg =>
    obtain ⟨k, e⟩ := coset_inter_eq_coset hg
    rw [e, Set.ncard_smul_set, ← Nat.card_coe_set_eq]
    push_cast
    exact (div_eq_inv_mul ..).symm
  · next hg => rw [coset_inter_eq_empty hg, Set.ncard_empty, Nat.cast_zero, mul_zero]

end Projection

/-- PAPER. Lemma 32.4 (d). -/
theorem _root_.QL.Sieve.Hides.projection (h : Hides Δ K Φ) (E : Subgroup G) [E.Normal] :
    ∑ y, ‖(Δ.avg E *ᵥ Φ) y‖ ^ 2 = Nat.card (K ⊓ E :) / Nat.card E ∧
      Hides Δ (K ⊔ E) (((√(∑ y, ‖(Δ.avg E *ᵥ Φ) y‖ ^ 2) : ℝ) : ℂ)⁻¹ • Δ.avg E *ᵥ Φ) := by
  change nsq _ = _ ∧ Hides _ _ (((knorm _ : ℝ) : ℂ)⁻¹ • _)
  have norm := coeff_avg (E := E) h 1
  rw [Representation.coeff, Δ.act_one, one_mulVec, braket_self, ite_eq_left (one_mem _), Complex.ofReal_inj] at norm
  have pos : 0 < nsq (proj Δ (1 : E →* ℂˣ) *ᵥ Φ) := by
    rw [norm]
    positivity
  rw [avg_eq]
  refine ⟨norm, fun g hg => ?_, fun g hg => ?_⟩ <;>
    rw [mulVec_smul, braket_smul_left, braket_smul_right, ← Representation.coeff, coeff_avg h]
  · rw [ite_eq_left hg, ← norm, knorm_eq_sqrt, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt pos.le, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 pos.ne')]
  · rw [ite_eq_right hg, mul_zero, mul_zero]

/-- PAPER. Lemma 32.5 (a). -/
theorem components (h : Hides Δ K Φ) (hM : AbelianOver M M') (hK : M' ≤ K) :
    (∀ η η' : Chars M M', η ≠ η' → braket (proj Δ η.1 *ᵥ Φ) (proj Δ η'.1 *ᵥ Φ) = 0) ∧
    ∑ η : Chars M M', proj Δ η.1 *ᵥ Φ = Φ ∧
    (∀ (η : Chars M M') (v : M), Δ.act v *ᵥ proj Δ η.1 *ᵥ Φ = (η.1 v : ℂ) • proj Δ η.1 *ᵥ Φ) ∧
    ∀ η : Chars M M', (TrivialOn η.1 K → ∑ y, ‖(proj Δ η.1 *ᵥ Φ) y‖ ^ 2 = Nat.card (K ⊓ M :) / Nat.card M) ∧
      (¬ TrivialOn η.1 K → proj Δ η.1 *ᵥ Φ = 0) :=
  ⟨fun _ _ e => braket_proj fun e' => e (Subtype.ext e'), sum_proj hM (h.fixes hK), fun η => act_proj η.1, fun _ =>
    ⟨fun e => (nsq_proj h _).trans (ite_eq_left e), fun e => nsq_eq_zero_iff.1 ((nsq_proj h _).trans (ite_eq_right e))⟩⟩

/-- By (a) the squared norms of the components add up to `1`. -/
theorem sum_nsq_proj (h : Hides Δ K Φ) (hM : AbelianOver M M') (hK : M' ≤ K) :
    ∑ η : Chars M M', nsq (proj Δ η.1 *ᵥ Φ) = 1 := by
  obtain ⟨orth, sum, -⟩ := components h hM hK
  rw [sum_nsq_of_orthogonal orth, sum, h.nsq_eq]

/-- PAPER. Lemma 32.5 (b). -/
theorem components_central (h : Hides Δ K Φ) (_hM : M' ≤ M) (hK : M' ≤ K) [M.Normal] [M'.Normal] (hc : Central M M')
    (η : Chars M M') : CentralCoeff Δ K Φ η.1 := by
  have := Fintype.ofFinite M
  have comm := act_proj_comm hc (h.fixes hK) η.1
  refine ⟨fun k hk v => by rw [coeff_proj h η.1 hk v (comm _), ← nsq_proj h]; rfl, fun g hg => ?_⟩
  simp only [coeff_proj_left η.1 (comm g), braket_act_proj, coeff_eq_zero h hg, mul_zero, Finset.sum_const_zero]

end

/-! ## Coordinates on an abelian subquotient -/

theorem char_eq (χ : Chars M M') {a b : M} (e : ((a : G) : G ⧸ M') = (b : G)) : χ.1 a = χ.1 b := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
  exact χ.2 _ (QuotientGroup.eq.1 e)

/-- The mean over a group of a function on a quotient. -/
private theorem mean_comp {H Q Y : Type} [Group H] [Fintype H] [Group Q] [Fintype Q] {π : H →* Q}
    (onto : Function.Surjective π) (F : Q → Y → ℂ) :
    (Nat.card H : ℂ)⁻¹ • ∑ x, F (π x) = (Nat.card Q : ℂ)⁻¹ • ∑ q, F q := by
  let : Fintype (Additive H) := ‹_›
  let : Fintype (Additive Q) := ‹_›
  simpa only [Finset.expect, ← NNRat.cast_smul_eq_nnqsmul ℂ, NNRat.cast_inv, NNRat.cast_natCast, Finset.card_univ,
    Nat.card_eq_fintype_card] using! Fintype.expect_comp_of_surjective π.toAdditive onto F

/-- `φ` induces a homomorphism of the abelian group `S` onto `M / M'`. -/
structure Covers {S : Type} [AddCommGroup S] (M M' : Subgroup G) (φ : S → G) : Prop where
  normal' : M'.Normal
  le : M' ≤ M
  mem : ∀ z, φ z ∈ M
  hom : ∀ z z', (φ (z + z'))⁻¹ * (φ z * φ z') ∈ M'
  onto : ∀ a ∈ M, ∃ z, (φ z)⁻¹ * a ∈ M'

namespace Covers

variable {S : Type} [AddCommGroup S] {φ : S → G} (h : Covers M M' φ)
include h

theorem mk_add (z z') : have := h.normal'; (φ (z + z') : G ⧸ M') = φ z * φ z' := QuotientGroup.eq.2 (h.hom z z')

theorem exists_mk {a : G} (ha : a ∈ M) : ∃ z, (φ z : G ⧸ M') = a := (h.onto a ha).imp fun _ => QuotientGroup.eq.2

theorem zero_mem : φ 0 ∈ M' := by simpa using h.hom 0 0

theorem abelianOver : AbelianOver M M' := ⟨h.le, fun v hv v' hv' => by
  have := h.normal'
  obtain ⟨z, e⟩ := h.exists_mk hv
  obtain ⟨z', e'⟩ := h.exists_mk hv'
  rw [← QuotientGroup.eq_one_iff]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← e, ← e']
  rw [← h.mk_add, add_comm, h.mk_add]
  group⟩

theorem normal_subgroupOf : (M'.subgroupOf M).Normal := have := h.normal'; inferInstance

/-- The homomorphism of `S` onto `M / M'` that `φ` induces. -/
@[expose] def induced : have := h.normal_subgroupOf; Multiplicative S →* M ⧸ M'.subgroupOf M :=
  have := h.normal_subgroupOf
  .mk' (fun z => (⟨φ z.toAdd, h.mem _⟩ : M)) fun z z' => QuotientGroup.eq.2 (h.hom z.toAdd z'.toAdd)

theorem induced_surjective : Function.Surjective h.induced := fun q => by
  induction q using QuotientGroup.induction_on with | H a => ?_
  obtain ⟨z, hz⟩ := h.onto a a.2
  exact ⟨.ofAdd z, QuotientGroup.eq.2 hz⟩

/-- Characters that agree on the `φ(z)` in `W` agree on `W`. -/
theorem char_ext {χ χ' : Chars M M'} {W : Subgroup G} (hW : M' ≤ W)
    (e : ∀ z, φ z ∈ W → χ.1 ⟨φ z, h.mem z⟩ = χ'.1 ⟨φ z, h.mem z⟩) (v : M) (hv : ↑v ∈ W) : χ.1 v = χ'.1 v := by
  obtain ⟨z, hz⟩ := h.onto v v.2
  have same (ξ : Chars M M') : ξ.1 v = ξ.1 ⟨φ z, h.mem z⟩ := (char_eq ξ (QuotientGroup.eq.2 hz)).symm
  rw [same, same, e z (by simpa using mul_mem hv (inv_mem (hW hz)))]

theorem trivialOn_iff {W : Subgroup G} (hW : M' ≤ W) (χ : Chars M M') :
    TrivialOn χ.1 W ↔ ∀ z, φ z ∈ W → χ.1 ⟨φ z, h.mem z⟩ = 1 :=
  ⟨fun t z => t ⟨φ z, h.mem z⟩, h.char_ext (χ' := ⟨1, fun _ _ => rfl⟩) hW⟩

/-- The characters of `M / M'` are the characters of `S` that are trivial where `φ` falls into `M'`; any list `ψ` of
these names them. -/
theorem exists_charEquiv {X : Type} {ψ : X → AddChar S ℂ} (inj : ψ.Injective)
    (range : ∀ c, c ∈ Set.range ψ ↔ ∀ z, φ z ∈ M' → c z = 1) :
    ∃ e : X ≃ Chars M M', ∀ x z, ((e x).1 ⟨φ z, h.mem z⟩ : ℂ) = ψ x z := by
  have := h.normal_subgroupOf
  have descends x : h.induced.ker ≤ (ψ x).toMonoidHom.toHomUnits.ker := fun z hz =>
    Units.ext ((range _).1 ⟨x, rfl⟩ _ ((QuotientGroup.eq_one_iff (⟨_, h.mem _⟩ : M)).1 hz))
  let f x : Chars M M' :=
    ⟨(h.induced.liftOfSurjective h.induced_surjective ⟨_, descends x⟩).comp (QuotientGroup.mk' _), fun v hv => by
      simp [(QuotientGroup.eq_one_iff v).2 (Subgroup.mem_subgroupOf.2 hv)]⟩
  have hf x z : ((f x).1 ⟨φ z, h.mem z⟩ : ℂ) = ψ x z :=
    congrArg Units.val (h.induced.liftOfRightInverse_comp_apply _
      (Function.rightInverse_surjInv h.induced_surjective) ⟨_, descends x⟩ (.ofAdd z))
  refine ⟨.ofBijective f ⟨fun x x' e => inj (AddChar.ext _ _ fun z => by rw [← hf, e, hf]), fun χ => ?_⟩, hf⟩
  let pullback : AddChar S ℂ :=
    { toFun z := χ.1 ⟨φ z, h.mem z⟩
      map_zero_eq_one' := congrArg Units.val (χ.2 _ h.zero_mem)
      map_add_eq_mul' z z' := by
        rw [← Units.val_mul, ← map_mul]
        exact congrArg Units.val (char_eq χ (a := ⟨_, h.mem _⟩) (h.mk_add z z')) }
  obtain ⟨x, hx⟩ := (range pullback).2 fun z hz => congrArg Units.val (χ.2 ⟨_, h.mem z⟩ hz)
  refine ⟨x, Subtype.ext (MonoidHom.ext fun v => h.char_ext h.le (fun z _ => Units.ext ?_) v v.2)⟩
  rw [hf, hx]
  rfl

/-- On a vector that `Δ(M')` fixes, `P_η` is the mean over `S`: both are the mean over `M / M'` of
`conj(η(v)) Δ(v) Ξ`. -/
theorem proj_mulVec [Finite G] [Fintype S] (hΞ : Δ.Fixes M' Ξ) (χ : Chars M M') : proj Δ χ.1 *ᵥ Ξ =
    (Fintype.card S : ℂ)⁻¹ • ∑ z, star (χ.1 ⟨φ z, h.mem z⟩ : ℂ) • Δ.act (φ z) *ᵥ Ξ := by
  have := h.normal_subgroupOf
  have := Fintype.ofFinite M
  have := Fintype.ofFinite (M ⧸ M'.subgroupOf M)
  let F : M ⧸ M'.subgroupOf M → Y → ℂ := Quotient.lift (fun v : M => (χ.1 v⁻¹ : ℂ) • Δ.act v *ᵥ Ξ) fun v v' e => by
    have e := QuotientGroup.leftRel_apply.1 e
    rw [hΞ.act_eq e, map_inv, map_inv, char_eq χ (QuotientGroup.eq.2 e)]
  have overM := mean_comp (QuotientGroup.mk'_surjective _) F
  have overS := mean_comp h.induced_surjective F
  refine (Stab.proj_mulVec _).trans (overM.trans (overS.symm.trans ?_))
  refine congrArg₂ _ (by simp) (Fintype.sum_equiv Multiplicative.toAdd _ _ fun z => congrArg (· • _) ?_)
  exact (star_char ..).symm

end Covers

/-! ## Lemma 32.6

The set `𝒪` consists of basis states of a register `Ω`, which may have further ones. -/

variable [Finite G] {G₀ Ω : Type} [Group G₀] [Finite G₀] [Fintype Ω] [DecidableEq Ω]

omit [Finite G₀] [Fintype Ω] in
theorem selected_eq (Δ : Representation G₀ Y) (Φ : Y → ℂ) (E : Subgroup G) (𝒪 : Finset Ω) (ι : Ω → G →* G₀)
    (K : Subgroup G) :
    selected Δ Φ E 𝒪 ι K = ((√(cst K E 𝒪) : ℝ) : ℂ) • ∑ o ∈ 𝒪, tensorOfTwo (ket o) ((Δ.comp (ι o)).avg E *ᵥ Φ) := by
  ext x
  simp [selected, tensorOfTwo_apply, Pi.single_apply]

open Classical in
private theorem avg_proj {Δ : Representation G₀ Y} {M : Subgroup G₀} {E : Subgroup G} {ι : G →* G₀}
    (h : ∀ u ∈ E, ι u ∈ M) (η : M →* ℂˣ) :
    (Δ.comp ι).avg E *ᵥ proj Δ η *ᵥ Φ = if TrivialOn η (E.map ι) then proj Δ η *ᵥ Φ else 0 := by
  have := Fintype.ofFinite E
  let χ := η.comp ((ι.comp E.subtype).codRestrict M fun u => h u u.2)
  have triv : χ = 1 ↔ TrivialOn η (E.map ι) :=
    ⟨fun e _ ⟨u, hu, e'⟩ => (congrArg η (Subtype.ext e')).symm.trans (DFunLike.congr_fun e ⟨u, hu⟩),
      fun e => MonoidHom.ext fun u => e _ ⟨u, u.2, rfl⟩⟩
  have act (u : E) : (Δ.comp ι).act u *ᵥ proj Δ η *ᵥ Φ = (χ u : ℂ) • proj Δ η *ᵥ Φ := act_proj η ⟨ι u, h u u.2⟩
  simp only [Representation.avg, smul_mulVec, sum_mulVec, act, ← Finset.sum_smul, sum_char, triv, smul_smul]
  split
  · rw [inv_mul_cancel₀ (NeZero.ne (Nat.card E : ℂ)), one_smul]
  · simp

open Classical in
private theorem braket_term {Δ : Representation G₀ Y} {M M' : Subgroup G₀} (o o' : Ω) (η η' : Chars M M') :
    braket (tensorOfTwo (ket o) (proj Δ η.1 *ᵥ Φ)) (tensorOfTwo (ket o') (proj Δ η'.1 *ᵥ Φ)) =
      if o' = o then if η' = η then (nsq (proj Δ η.1 *ᵥ Φ) : ℂ) else 0 else 0 := by
  rw [braket_tensorOfTwo, braket_ket]
  obtain rfl | e := eq_or_ne η' η
  · simp [braket_self, eq_comm]
  · simp [e, braket_proj fun e' => e (Subtype.ext e').symm]

theorem nsq_weighted {Δ : Representation G₀ Y} {M M' : Subgroup G₀} (a : Ω → Chars M M' → ℝ) :
    nsq (weighted Δ Φ a) = ∑ η, (∑ o, a o η ^ 2) * nsq (proj Δ η.1 *ᵥ Φ) := by
  classical
  rw [← Complex.ofReal_inj, ← braket_self]
  simp only [weighted, braket_smul_left, braket_sum_left, braket_sum_right, braket_smul_right, braket_term]
  simp only [mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const_zero]
  rw [Finset.sum_comm]
  simp [Finset.sum_mul, sq, mul_assoc]

namespace Selection

variable {Δ : Representation G₀ Y} {K₀ M M' : Subgroup G₀} {E K : Subgroup G} {𝒪 : Finset Ω} {ι : Ω → G →* G₀}
  (h : Selection Δ K₀ Φ M M' E 𝒪 ι K)
include h

omit [Fintype Ω] in
/-- The equation in Lemma 32.6 (a). -/
private theorem exchange : ∑ o ∈ 𝒪, tensorOfTwo (ket o) ((Δ.comp (ι o)).avg E *ᵥ Φ) =
    ∑ η : Chars M M', tensorOfTwo (∑ o ∈ sol E 𝒪 ι η.1, ket o) (proj Δ η.1 *ᵥ Φ) := by
  classical
  have e (o) (ho : o ∈ 𝒪) : (Δ.comp (ι o)).avg E *ᵥ Φ =
      ∑ η : Chars M M', if TrivialOn η.1 (E.map (ι o)) then proj Δ η.1 *ᵥ Φ else 0 := by
    conv_lhs => rw [← sum_proj h.abelian (h.hides.fixes h.le)]
    simp only [mulVec_sum, avg_proj (h.maps o ho)]
  rw [Finset.sum_congr rfl fun o ho => by rw [e o ho]]
  ext x
  simp only [Finset.sum_apply, tensorOfTwo_apply, sol, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr! 2
  split <;> simp

omit [Finite G₀] in
/-- The state in Lemma 32.6 (a). -/
theorem hides_selected : Hides (.ctl fun o => Δ.comp (ι o)) (K ⊔ E) (selected Δ Φ E 𝒪 ι K) := by
  have := h.normal
  have pos : (0 : ℝ) < 𝒪.card := by exact_mod_cast h.nonempty.card_pos
  have hides (o) (ho : o ∈ 𝒪) : Hides (Δ.comp (ι o)) K Φ := h.comap o ho ▸ h.hides.comp (ι o)
  convert Hides.ctl (α := fun o => if o ∈ 𝒪 then ((√𝒪.card : ℝ) : ℂ)⁻¹ else 0) ?_ fun o ho =>
    ((hides o (ite_ne_right_iff.1 ho).1).projection E).2 using 1
  · simp only [selected_eq, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, Finset.smul_sum]
    refine Finset.sum_congr rfl fun o ho => funext fun x => ?_
    rw [((hides o ho).projection E).1, cst, ← div_div, Real.sqrt_div' _ pos.le,
      ← inv_div (Nat.card (K ⊓ E :) : ℝ), Real.sqrt_inv]
    simp only [tensorOfTwo_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  · simp [apply_ite, Real.sq_sqrt pos.le, pos.ne']

omit h in
/-- PAPER. Lemma 32.6 (a), with (32.1). The set `𝒪` consists of basis states of a register `Ω`. -/
theorem ideal (h : Selection Δ K₀ Φ M M' E 𝒪 ι K) :
    let vector := ∑ o ∈ 𝒪, tensorOfTwo (ket o) ((Δ.comp (ι o)).avg E *ᵥ Φ)
    vector = ∑ η : Chars M M', tensorOfTwo (∑ o ∈ sol E 𝒪 ι η.1, ket o) (proj Δ η.1 *ᵥ Φ) ∧
      selected Δ Φ E 𝒪 ι K = (√(cst K E 𝒪) : ℂ) • vector ∧
      HidesUnder (fun g => of fun x y : Ω × Y => if x.1 = y.1 then Δ.act (ι x.1 g) x.2 y.2 else 0) (K ⊔ E)
        (selected Δ Φ E 𝒪 ι K) :=
  ⟨h.exchange, selected_eq .., _, rfl, h.hides_selected⟩

omit h in
/-- PAPER. Lemma 32.6 (b). -/
theorem nsq_le (h : Selection Δ K₀ Φ M M' E 𝒪 ι K) {a : Ω → Chars M M' → ℝ} (ha : Admissible Δ Φ E 𝒪 ι K a) :
    (∑ x, ‖weighted Δ Φ a x‖ ^ 2 : ℝ) ≤ braket (selected Δ Φ E 𝒪 ι K) (weighted Δ Φ a) := by
  change (nsq _ : ℂ) ≤ _
  have tm (s : Finset Ω) (ψ : Y → ℂ) : tensorOfTwo (∑ o ∈ s, ket o) ψ = ∑ o ∈ s, tensorOfTwo (ket o) ψ := by
    ext; simp only [tensorOfTwo_apply, Finset.sum_apply, Finset.sum_mul]
  have inner : braket (selected Δ Φ E 𝒪 ι K) (weighted Δ Φ a) =
      (∑ η, (∑ o, if o ∈ sol E 𝒪 ι η.1 then √(cst K E 𝒪) * a o η else 0) * nsq (proj Δ η.1 *ᵥ Φ) : ℝ) := by
    simp only [h.ideal.2.1, weighted, h.ideal.1, tm, braket_smul_left, braket_sum_left, braket_sum_right,
      braket_smul_right, braket_term]
    rw [Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun η _ => (Finset.sum_congr rfl fun o _ => ?_).trans (Finset.sum_mul ..).symm
    rw [Fintype.sum_eq_single η fun η' e => by simp [e.symm]]
    by_cases ho : o ∈ sol E 𝒪 ι η.1 <;> simp [ho, mul_left_comm, mul_assoc]
  rw [inner, nsq_weighted, Complex.real_le_real]
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases h₀ : proj Δ η.1 *ᵥ Φ = 0
  · simp [h₀, nsq_zero]
  refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun o _ => ?_) (nsq_nonneg _)
  obtain ⟨nonneg, le_sqrt, off⟩ := ha η h₀ o
  have sq_le : a o η ^ 2 ≤ √(cst K E 𝒪) * a o η := (sq _).trans_le (mul_le_mul_of_nonneg_right le_sqrt nonneg)
  split
  exacts [sq_le, by simp [off ‹_›]]

end Selection

end QL.Stab
