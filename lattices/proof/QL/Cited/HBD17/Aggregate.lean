/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.HBD17.Cert
public import QL.Cited.HBD17.Split.Main
import QL.Cited.HBD17.Shapes
import QL.Cited.HBD17.Groups

/-! # The aggregation of certificates (Section 6.2 of [HBD17]) -/

public noncomputable section

namespace QL.Bab16

open Finset Equiv PermGroup
open Lift (along along_mem along_injOn)
open scoped Pointwise Sets

/-! ## Lemmas on groups -/

section
variable {H U : Type} [Group H] [MulAction H U] [DecidableEq U] {K : Subgroup H} {s : Finset U}

/-- A giant on three points moves a point. -/
private theorem Giant.exists_ne (giant : Giant K s) (three : 3 ≤ #s) : ∃ g ∈ K, ∃ a ∈ s, g • a ≠ a := by
  obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := two_lt_card.1 three
  obtain ⟨g, hg, cycle⟩ := giant_iff.1 giant a ha b hb c hc ab ac
  refine ⟨g, hg, a, ha, ?_⟩
  rw [cycle a ha, swap_apply_left, swap_apply_of_ne_of_ne ac.symm bc.symm]
  exact ac.symm

/-- An injective map of `s` to itself is even after the identity or after a given transposition. -/
private theorem exists_even {τ : U → U} (maps : ∀ a ∈ s, τ a ∈ s) (inj : Set.InjOn τ s) {a b : U} (ha : a ∈ s)
    (hb : b ∈ s) (ne : a ≠ b) : ∃ b' ∈ [a, b], ∃ π ∈ alternatingGroup s, ∀ c : s, (π c).1 = τ (swap a b' c) := by
  let ρ : Perm s := .ofBijective (fun c => ⟨τ c, maps c c.2⟩)
    (Finite.injective_iff_bijective.1 fun c d e => Subtype.ext (inj c.2 d.2 (congrArg Subtype.val e)))
  obtain even | odd := Int.units_eq_one_or (Perm.sign ρ)
  · exact ⟨a, by simp, ρ, even, fun c => by simp [ρ]⟩
  · refine ⟨b, by simp, ρ * swap ⟨a, ha⟩ ⟨b, hb⟩, ?_, fun c => congrArg τ (Subtype.val_injective.map_swap ..)⟩
    simp [Perm.mem_alternatingGroup, odd, ne]

end

/-! ## Related tuples -/

section
variable {Ω : Type} [DecidableEq Ω] {k : ℕ}

/-- The test whether the coset `p` contains an element that sends `s` to `t`. -/
private theorem Coset.any_iff [Fintype Ω] [Enumeration Ω] {p : Coset Ω} {s t : Fin k → Finset Ω} :
    ((describe (MulAction.stabilizer _ s) p.gens).1.any fun σ => (p.rep * σ) • s = t) ↔
      ∃ g ∈ Res.set (some p), g • s = t := by
  simp only [List.any_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨σ, hσ, maps⟩ => ⟨_, by simpa using mem_of_mem_describe (acts_perm _) hσ, maps⟩, fun ⟨g, hg, maps⟩ => ?_⟩
  obtain ⟨σ, hσ, same⟩ := exists_smul_eq (y := s) hg
  exact ⟨σ, hσ, by rw [mul_smul, same, ← mul_smul, mul_inv_cancel_left, maps]⟩

variable {A : Type} [Fintype Ω] {G : Subgroup (Perm Ω)} {Δ : Finset Ω} {x y : Ω → A} {s t u : Fin k → Finset Ω}
  {g : Perm Ω}

/-- The set (12) is not empty. -/
@[expose] def Related (G : Subgroup (Perm Ω)) (Δ : Finset Ω) (x z : Ω → A) (s t : Fin k → Finset Ω) : Prop :=
  ∃ h ∈ certSet G Δ x z (univ.image s) (univ.image t) (Fintype.card Ω + 1), h • s = t

private theorem related_smul (keeps : Keeps G Δ) (hg : g ∈ iso G Δ x y) :
    Related G Δ x y s (g • t) ↔ Related G Δ x x s t := by
  have image : univ.image (g • t) = g • univ.image t := (image_image (f := t) (g := (g • ·))).symm
  rw [Related, image]
  constructor
  · rintro ⟨h, hh, maps⟩
    refine ⟨g⁻¹ * h, (mul_mem_certSet keeps hg).1 (by simpa using hh), ?_⟩
    rw [mul_smul, maps, inv_smul_smul]
  · rintro ⟨h, hh, rfl⟩
    exact ⟨g * h, (mul_mem_certSet keeps hg).2 hh, mul_smul ..⟩

/-- If `u` is related to all rearrangements of `s`, the set of its entries is full. -/
private theorem full_of_related (keeps : Keeps G Δ) (related : Related G Δ x x u s)
    (all : ∀ π : Perm (Finset Ω), (∀ a, π a ≠ a → a ∈ univ.image s) → Related G Δ x x u (π ∘ s)) :
    Full G Δ x (univ.image u) := by
  intro ρ _
  obtain ⟨h₁, hh₁, rfl⟩ := related
  have image : h₁ • univ.image u = univ.image (h₁ • u) := (of_mem_certSet hh₁).2
  let π : Perm (Finset Ω) := MulAction.toPerm h₁ * Perm.ofSubtype ρ * (MulAction.toPerm h₁)⁻¹
  have π_smul (a : Finset Ω) : π (h₁ • a) = h₁ • Perm.ofSubtype ρ a := by simp [π]
  have support (a : Finset Ω) (moved : π a ≠ a) : a ∈ univ.image (h₁ • u) := by
    obtain ⟨b, rfl⟩ := MulAction.surjective h₁ a
    by_contra outside
    rw [← image, smul_mem_smul_finset_iff] at outside
    exact moved (by rw [π_smul, Perm.ofSubtype_apply_of_not_mem ρ outside])
  obtain ⟨h₂, hh₂, maps⟩ := all π support
  have same : univ.image (π ∘ (h₁ • u)) = univ.image (h₁ • u) := by
    rw [← image_image]
    refine eq_of_subset_of_card_le (image_subset_iff.2 fun a ha => ?_) (card_image_of_injective _ π.injective).ge
    by_cases fixed : π a = a
    · rwa [fixed]
    · exact support _ (π.injective.ne fixed)
  refine ⟨h₁⁻¹ * h₂, (mem_certSet_iff keeps hh₁).1 (same ▸ hh₂), fun ⟨a, ha⟩ => ?_⟩
  obtain ⟨i, -, rfl⟩ := mem_image.1 ha
  have entry : h₂ • u i = π (h₁ • u i) := congrFun maps i
  rw [mul_smul, entry, π_smul, inv_smul_smul, Perm.ofSubtype_apply_of_mem ρ ha]

end

/-- The tuples with the color of `s` are related to one tuple. -/
private theorem exists_forall_indexColor_eq {U : Type} [DecidableEq U] [Enc U] {k : ℕ} {V : Finset U}
    {R : Finset ((Fin k → U) × (Fin k → U))} {s : Fin k → U} (hs : s ∈ tuples V k) (refl : (s, s) ∈ R) :
    ∃ u, ∀ t, indexColor V R t = indexColor V R s → (u, t) ∈ R := by
  have lt : indexColor V R s < (elems (tuples V k)).length :=
    List.findIdx_lt_length.2 ⟨s, mem_elems.2 hs, decide_eq_true refl⟩
  refine ⟨(elems (tuples V k))[indexColor V R s], fun t same => ?_⟩
  have first : ((elems (tuples V k))[indexColor V R t]'(same ▸ lt), t) ∈ R :=
    of_decide_eq_true (List.findIdx_getElem (p := fun s => (s, t) ∈ R))
  simpa only [same] using first

/-! ## The canonical objects -/

section
variable {Ω A : Type} [Fintype Ω] [DecidableEq Ω]

/-- The group `F` that the certificates of fullness generate. -/
@[expose] def allFull (G : Subgroup (Perm Ω)) (Δ : Finset Ω) (Γ : Finset (Finset Ω)) (x : Ω → A) : Subgroup (Perm Ω) :=
  ⨆ T ∈ Γ.powersetCard (testSize (Fintype.card Ω)), ⨆ _ : Full G Δ x T, fullGroup G Δ x T

open Classical in
/-- The pairs `(s, t)` of `k`-tuples, `s` of distinct points of `V` and `t` in `V'`, for which the set (12) is not
empty. -/
@[expose] def related (G : Subgroup (Perm Ω)) (Δ : Finset Ω) (x z : Ω → A) (k : ℕ) (V V' : Finset (Finset Ω)) :
    Finset ((Fin k → Finset Ω) × (Fin k → Finset Ω)) :=
  (((tuples V k).filter Function.Injective) ×ˢ tuples V' k).filter fun p => Related G Δ x z p.1 p.2

variable {G : Subgroup (Perm Ω)} {S F : List (Perm Ω)} {Δ : Finset Ω} {Γ V V' : Finset (Finset Ω)} {x y z : Ω → A}
  {ν k : ℕ} {g : Perm Ω}

private theorem mem_related {s t : Fin k → Finset Ω} :
    (s, t) ∈ related G Δ x z k V V' ↔ s ∈ tuples V k ∧ s.Injective ∧ t ∈ tuples V' k ∧ Related G Δ x z s t := by
  simp only [related, mem_filter, mem_product, and_assoc]

private theorem fullGroup_le {T} (hT : T ⊆ Γ) (card : #T = testSize (Fintype.card Ω)) (full : Full G Δ x T) :
    fullGroup G Δ x T ≤ allFull G Δ Γ x := le_iSup₂_of_le T (mem_powersetCard.2 ⟨hT, card⟩) (le_iSup_of_le full le_rfl)

section
variable (keeps : Keeps G Δ)
include keeps

private theorem allFull_le_aut : allFull G Δ Γ x ≤ aut G Δ x := iSup₂_le fun _ _ => iSup_le (fullGroup_le_aut keeps)

/-- Case 3: there is no large twin class, because no twin class has `k` members. -/
private theorem bigTwin_indexColor [Enc Ω] (large : 3 * k ≤ 2 * #V) (notFull : ∀ T ⊆ V, #T = k → ¬Full G Δ x T) :
    bigTwin V (indexColor V (related G Δ x x k V V)) = ∅ := by
  set c := indexColor V (related G Δ x x k V V)
  by_contra ne
  have many := card_bigTwin (nonempty_iff_ne_empty.2 ne)
  obtain ⟨T, twins, card⟩ := exists_subset_card_eq (s := bigTwin V c) (n := k) (by omega)
  obtain ⟨s, inj, rfl⟩ := exists_enum card
  have inside : univ.image s ⊆ V := twins.trans (filter_subset ..)
  have hs : s ∈ tuples V k := mem_tuples.2 fun i => inside (mem_image_of_mem s (mem_univ i))
  have refl : Related G Δ x x s s := ⟨1, by simp [certSet_self keeps], one_smul ..⟩
  obtain ⟨u, first⟩ := exists_forall_indexColor_eq hs (mem_related.2 ⟨hs, inj, hs, refl⟩)
  obtain ⟨hu, distinct, -, related⟩ := mem_related.1 (first s rfl)
  refine notFull (univ.image u) (image_subset_iff.2 fun i _ => mem_tuples.1 hu i)
    (by rw [card_image_of_injective _ distinct, card_fin]) (full_of_related keeps related fun π support => ?_)
  have same : c (π ∘ s) = c s :=
    eq_of_twins inside (fun _ ha _ hb => twin_of_mem_bigTwin (twins ha) (twins hb)) π support hs
  obtain ⟨-, -, -, moved⟩ := mem_related.1 (first _ same)
  exact moved

/-- The coloring of Case 3 is canonical. -/
private theorem indexColor_smul [Enc Ω] (hg : g ∈ iso G Δ x y) (t : Fin k → Finset Ω) :
    indexColor V (related G Δ x y k V (g • V)) (g • t) = indexColor V (related G Δ x x k V V) t := by
  refine congrArg (List.findIdx · _) (funext fun s => decide_eq_decide.2 ?_)
  rw [mem_related, mem_related, related_smul keeps hg, tuples_smul, smul_mem_smul_finset_iff]

variable (keepsΓ : Keeps G Γ)
include keepsΓ

private theorem keeps_allFull : Keeps (allFull G Δ Γ x) Γ := keepsΓ.mono ((allFull_le_aut keeps).trans aut_le)

/-- The group `F` is canonical. -/
private theorem allFull_eq_conj (hg : g ∈ iso G Δ x y) : allFull G Δ Γ y = MulAut.conj g • allFull G Δ Γ x := by
  have conj_mem {x y : Ω → A} {g : Perm Ω} (hg : g ∈ iso G Δ x y) :
      allFull G Δ Γ x ≤ (allFull G Δ Γ y).comap (MulAut.conj g).toMonoidHom := by
    refine iSup₂_le fun T hT => iSup_le fun full a ha => ?_
    obtain ⟨hT, card⟩ := mem_powersetCard.1 hT
    refine fullGroup_le (keepsΓ.smul_eq hg.1 ▸ smul_finset_subset_smul_finset hT) (by rwa [card_smul_finset])
      ((full_smul keeps hg).2 full) (fullGroup_smul keeps hg ▸ Subgroup.smul_mem_pointwise_smul _ _ _ ha)
  exact Subgroup.ext fun h => .trans ⟨fun hh => by simpa using conj_mem (inv_mem_iso keeps hg) hh,
    fun hh => by simpa [mul_assoc] using conj_mem hg hh⟩ mem_conj.symm

/-- No test set outside the support of `φ(F)` is full. -/
private theorem not_full {T : Finset (Finset Ω)} {K} (same : K = allFull G Δ Γ x)
    (hT : T ⊆ ofSize (orbits K Γ) (· = 1)) (card : #T = testSize (Fintype.card Ω)) : ¬Full G Δ x T := by
  subst same
  intro full
  have three : 3 ≤ #T := card ▸ le_trans (by omega) (le_testSize _)
  obtain ⟨g, hg, a, ha, moved⟩ := (giant_fullGroup card.ge full).exists_ne three
  replace hg := fullGroup_le (hT.trans ofSize_orbits_subset) card full hg
  obtain ⟨mem, single⟩ := mem_ofSize_orbits.1 (hT ha)
  exact moved (card_le_one.1 single.le _ (mem_orbitIn.2 ⟨keeps_allFull keeps keepsΓ g hg a mem, g, hg, rfl⟩) _
    (self_mem_orbitIn mem))

end

variable [Enumeration Ω] [Enc Ω] [Enc.Injective Ω]

omit [Fintype Ω] in
/-- Case 2a, the case of large symmetry: one alignment of `Φ` with `Φ'`, and the same after a transposition. -/
private theorem covers_pullback {Φ Φ' : Finset (Finset Ω)} (keeps : Keeps (gen S) Δ) (hF : gen F ≤ aut (gen S) Δ x)
    (two : 2 ≤ #Φ) (giant : Giant (gen F) Φ) (canon : ∀ g ∈ iso (gen S) Δ x y, Φ' = g • Φ) :
    Covers (gen S) Δ x y F (fixGens S Φ) (((elems Φ).take 1 ×ˢ (elems Φ).take 2).filterMap fun p =>
      compose (through Φ S) ((elems Φ).map fun a => (a, along (elems Φ) (elems Φ') (swap p.1 p.2 a)))) := by
  obtain ⟨a, b, rest, points⟩ : ∃ a b rest, elems Φ = a :: b :: rest := by
    rw [← length_elems] at two
    rcases e : elems Φ with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp_all
  have ne : a ≠ b := by grind [nodup_elems (s := Φ)]
  refine ⟨keeps, gen_fixGens.trans_le inf_le_left, hF,
    List.forall_mem_filterMap.2 fun _ _ _ found => (compose_spec.1 _ found).1, fun g hg => ?_⟩
  obtain rfl := canon g hg
  set σ := along (elems Φ) (elems (g • Φ))
  have length : (elems Φ).length = (elems (g • Φ)).length := by simp
  have maps (c : Finset Ω) (hc : c ∈ Φ) : g⁻¹ • σ c ∈ Φ :=
    inv_smul_mem_iff.2 (mem_elems.1 (along_mem length (mem_elems.2 hc)))
  obtain ⟨b', hb', π, even, hπ⟩ := exists_even maps ((MulAction.injective _).comp_injOn (along_injOn length))
    (mem_elems.1 (by simp [points])) (mem_elems.1 (by simp [points])) ne
  obtain ⟨f, hf, over⟩ := giant even
  have mem : g * f ∈ gen S := mul_mem hg.1 (aut_le (hF hf))
  have aligns (c : Finset Ω) (hc : c ∈ Φ) : (g * f) • c = σ (swap a b' c) := by
    rw [mul_smul, over ⟨c, hc⟩, hπ, smul_inv_smul]
  obtain ⟨τ, found⟩ := Option.isSome_iff_exists.1 (compose_spec.2 ⟨_, mem, aligns⟩)
  obtain ⟨τ_mem, τ_aligns⟩ := compose_spec.1 τ found
  refine ⟨τ, List.mem_filterMap.2 ⟨(a, b'), by simpa [points] using hb', found⟩, f⁻¹, inv_mem hf, ?_⟩
  rw [gen_fixGens, inv_inv, mul_assoc, mem_fixer]
  refine ⟨mul_mem (inv_mem τ_mem) mem, fun c hc => ?_⟩
  rw [mul_smul, aligns c hc, inv_smul_eq_iff, τ_aligns c hc]

omit [Fintype Ω] in
/-- One structure for `x` is aligned with all structures for `y` (Section 5.3). -/
private theorem covers_shapes [Methods] {X : Shape Ω} {𝒴 : Finset (Shape Ω)} (sc : Scene ν S Δ Γ) (good : X.Good Γ)
    (canon : ∀ g ∈ iso (gen S) Δ x y, g • X ∈ 𝒴) :
    Covers (gen S) Δ x y [] (shapeGroup S Γ X) ((elems 𝒴).filterMap (shapeCarry S Γ X)) := by
  have stabilizer := gen_shapeGroup sc.keepsΓ good
  refine .nil sc.keepsΔ (stabilizer.trans_le inf_le_left)
    (List.forall_mem_filterMap.2 fun _ _ _ found => (shapeCarry_spec found).1) fun g hg => ?_
  obtain ⟨σ, found⟩ := Option.isSome_iff_exists.1 (shapeCarry_isSome sc.keepsΓ good hg.1)
  obtain ⟨mem, aligns⟩ := shapeCarry_spec found
  refine ⟨σ, List.mem_filterMap.2 ⟨_, mem_elems.2 (canon g hg), found⟩, ?_⟩
  rw [stabilizer, Subgroup.mem_inf, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, aligns]
  exact ⟨mul_mem (inv_mem mem) hg.1, rfl⟩

end

/-! ## Time -/

attribute [local irreducible] testSize

section
variable {n M : ℕ}

theorem succ_le_big (n : ℕ) : n + 1 ≤ big n := Nat.le_self_pow (reach_pos n).ne' _

private theorem le_big : n ≤ big n := n.le_succ.trans (succ_le_big n)

private theorem big_pow_le {a b : ℕ} (le : a ≤ b) : big n ^ a ≤ big n ^ b :=
  Nat.pow_le_pow_right (n.succ_pos.trans_le (succ_le_big n)) le

variable (hM : M ≤ n) (large : 8 * testSize n < M)
include hM large

private theorem base_le {k : ℕ} (hk : k ≤ testSize n) : M + k + Crypto.bitLen n + 2 ≤ (n + 1) ^ 2 := by
  have ell_le : Crypto.bitLen n ≤ testSize n := by
    rw [testSize]
    exact (Nat.le_self_pow three_ne_zero _).trans (Nat.le_mul_of_pos_left _ (by decide))
  calc M + k + Crypto.bitLen n + 2 ≤ 2 * (n + 1) := by omega
    _ ≤ (n + 1) * (n + 1) := by gcongr; omega
    _ = (n + 1) ^ 2 := (sq _).symm

private theorem shapeBound_le {k : ℕ} (hk : k ≤ testSize n) : shapeBound M (Crypto.bitLen n) k ≤ big n ^ 6 := by
  have sq_le : Crypto.bitLen n ^ 2 ≤ Crypto.bitLen n ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have size : testSize n = 4096 * Crypto.bitLen n ^ 3 := by rw [testSize]
  calc shapeBound M (Crypto.bitLen n) k ≤ ((n + 1) ^ 2) ^ (2 * k + 100 * Crypto.bitLen n ^ 2) :=
        Nat.pow_le_pow_left (base_le hM large hk) _
    _ = (n + 1) ^ (2 * (2 * k + 100 * Crypto.bitLen n ^ 2)) := (pow_mul ..).symm
    _ ≤ (n + 1) ^ (testSize n * 6) := Nat.pow_le_pow_right n.succ_pos (by omega)
    _ = big n ^ 6 := by rw [big_eq (by omega), pow_mul]

theorem groupBound_le : groupBound M (Crypto.bitLen n) (testSize n) ≤ big n ^ 9 := by
  have two_le : 2 ≤ testSize n := le_trans (by decide) (le_testSize n)
  calc (M + 1) ^ testSize n * M ^ 2 * shapeBound M (Crypto.bitLen n) 2 ≤ big n * big n ^ 2 * big n ^ 6 := by
        grw [shapeBound_le hM large two_le, pow_le_big (Nat.succ_le_succ hM) le_rfl (by omega), hM.trans le_big]
    _ = big n ^ 9 := by ring

private theorem testSize_pow_lt : testSize n ^ testSize n < big n :=
  (Nat.pow_lt_pow_left (by omega) (Nat.ne_zero_of_lt (le_testSize n))).trans_eq (big_eq (by omega)).symm

private theorem certCalls_le : certCalls n (testSize n) ≤ big n ^ 2 := by
  rw [certCalls, sq]
  exact Nat.mul_le_mul (succ_le_big n) ((Nat.factorial_le_pow _).trans_lt (testSize_pow_lt hM large))

private theorem total_le : big n ^ 3 + (big n ^ 3 + 3 * big n ^ 9) ≤ big n ^ 10 := by
  have five_le : 5 ≤ big n := by
    have := le_testSize n
    grw [← succ_le_big]
    omega
  calc big n ^ 3 + (big n ^ 3 + 3 * big n ^ 9) ≤ big n ^ 9 + (big n ^ 9 + 3 * big n ^ 9) := by
        grw [big_pow_le (show 3 ≤ 9 by decide)]
    _ = 5 * big n ^ 9 := by ring
    _ ≤ big n * big n ^ 9 := by gcongr
    _ = big n ^ 10 := by ring

end

attribute [local irreducible] related ofSize

variable {Θ : Ctx} {Ω A : Θ.ι → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Enumeration (Ω i)] [∀ i, Enc (Ω i)]
  {S F F' : ∀ i, List (Perm (Ω i))} {Δ : ∀ i, Finset (Ω i)} {Γ V V' : ∀ i, Finset (Finset (Ω i))}

section
variable [∀ i, Fintype (Ω i)] {ν : Θ.ι → ℕ} (st : Stage Θ ν S Δ Γ)
include st

private theorem testSize_le (large : ∀ i, 8 * testSize (Fintype.card (Ω i)) < #(Γ i)) (i) :
    testSize (Fintype.card (Ω i)) ≤ Fintype.card (Ω i) := by
  have := large i
  have := (st.scene i).card_le
  omega

private theorem bd_subsets (large : ∀ i, 8 * testSize (Fintype.card (Ω i)) < #(Γ i)) :
    PBd Θ fun i => (#(Γ i) + 1) ^ testSize (Fintype.card (Ω i)) :=
  st.big.of_le fun i => pow_le_big (Nat.succ_le_succ (st.scene i).card_le) le_rfl (testSize_le st large i)

private theorem bd_rounds :
    PBd Θ fun i => (#(Γ i) + Crypto.bitLen (Fintype.card (Ω i)) + 2) ^ Crypto.bitLen (Fintype.card (Ω i)) ^ 2 :=
  st.low.of_le fun i => Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right (st.scene i).card_le _) _) _

theorem bd_groupBound (large : ∀ i, 8 * testSize (Fintype.card (Ω i)) < #(Γ i)) :
    PBd Θ fun i => groupBound #(Γ i) (Crypto.bitLen (Fintype.card (Ω i))) (testSize (Fintype.card (Ω i))) := by
  refine ((bd_subsets st large).mul ((PBd.card st.family).pow 2)).mul (((bd_rounds st).pow 208).of_le fun i => ?_)
  have pos : 1 ≤ Crypto.bitLen (Fintype.card (Ω i)) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
  generalize Crypto.bitLen (Fintype.card (Ω i)) = l, #(Γ i) = M at *
  calc shapeBound M l 2 ≤ ((M + l + 2) ^ 2) ^ (2 * 2 + 100 * l ^ 2) := Nat.pow_le_pow_left (by nlinarith) _
    _ = (M + l + 2) ^ (2 * (2 * 2 + 100 * l ^ 2)) := (pow_mul ..).symm
    _ ≤ (M + l + 2) ^ (l ^ 2 * 208) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = _ := pow_mul ..

end

variable [∀ i, Enc.Injective (Ω i)]

private theorem poly_smul_tuple {k : Θ.ι → ℕ} {g : ∀ i, Perm (Ω i)} {s : ∀ i, Fin (k i) → Finset (Ω i)} (hg : Poly Θ g)
    (hs : Poly Θ s) : Poly Θ fun i => g i • s i :=
  .lam (f := fun i j => g i • s i j) hs.enum_of_fun (hg.weaken.group_smul (hs.weaken.app .var))

variable [∀ i, Fintype (Ω i)] {ν : Θ.ι → ℕ} {x y : ∀ i, Ω i → A i}
  (st : Stage Θ ν S Δ Γ)
include st

theorem course_stageShapes {X : Θ.ι → Interface} [∀ i, InterfaceCode (X i)] {ans : ∀ i, AllowedAnswers (X i)} {ok w n}
    (large : ∀ i, 8 * testSize (Fintype.card (Ω i)) < #(Γ i)) (hF : Poly Θ F) (hV : Poly Θ V)
    (inside : ∀ i, V i ⊆ Γ i) (keeps : ∀ i, Keeps (gen (F i)) (V i)) : Course Θ ans ok w
      (fun i => Text.groupShapes (Crypto.bitLen (Fintype.card (Ω i))) (testSize (Fintype.card (Ω i))) (Γ i) (F i) (V i))
      (fun i => groupShapes (Crypto.bitLen (Fintype.card (Ω i))) (testSize (Fintype.card (Ω i))) (Γ i) (gen (F i)) (V
      i)) n :=
  course_groupShapes st.enum (by poly) (by poly) st.family hF hV (bd_subsets st large) (bd_rounds st)
    (fun i => (st.scene i).tiles) (fun i => (st.scene i).lt_two_pow) inside keeps

private theorem counts_pullback [∀ i, Enc (A i)] (hx : Poly Θ x) (hy : Poly Θ y) (hF : Poly Θ F) (hV : Poly Θ V)
    (hV' : Poly Θ V') (inside : ∀ i, V i ⊆ Γ i) (half : ∀ i, #(Γ i) < 2 * #(V i))
    (known : ∀ i, gen (F i) ≤ aut (gen (S i)) (Δ i) (x i)) (giant : ∀ i, Giant (gen (F i)) (V i))
    (canon : ∀ i, ∀ g ∈ iso (gen (S i)) (Δ i) (x i) (y i), V' i = g • V i) :
    Counts Θ ν Δ Γ (fun i => big (Fintype.card (Ω i)) ^ 2) (fun i r => r.Is (iso (gen (S i)) (Δ i) (x i) (y i)))
      fun i => Text.pullback (S i) (Δ i) (F i) (V i) (V' i) (x i) (y i) := by
  keep table ← course_through st.enum st.gens hV (fun i => (st.scene i).keepsΓ) inside fun i => (st.scene i).card_le
  keep kernel : Poly Θ fun i => fixGens (S i) (V i) := by poly [fixGens]
  keep alignments := by poly
  refine (counts_join st st.window hx hy hF kernel alignments (by poly)
    (fun i => (st.scene i).fits_fixer (inside i) (half i) gen_fixGens length_fixGens_le) fun i => covers_pullback
      (st.scene i).keepsΔ (known i) (by grind [(st.scene i).two_le]) (giant i) (canon i)).mono fun i => ?_
  grw [List.length_filterMap_le, List.length_product, List.length_take_le', List.length_take_le', length_elems,
    inside i, (st.scene i).card_le, sq, ← le_big]

private theorem counts_viaShapes [∀ i, Enc (A i)] (hx : Poly Θ x) (hy : Poly Θ y) (giant : ∀ i, Giant (gen (S i)) (Γ i))
    {𝒳 𝒴 : ∀ i, Finset (Shape (Ω i))} {n : Θ.ι → ℕ} (h𝒳 : Poly Θ 𝒳) (h𝒴 : Poly Θ 𝒴) (ne : ∀ i, (𝒳 i).Nonempty)
    (good : ∀ i, ∀ X ∈ 𝒳 i, X.Good (Γ i)) (good' : ∀ i, ∀ Y ∈ 𝒴 i, Y.Good (Γ i)) (card : ∀ i, #(𝒴 i) ≤ n i)
    (canon : ∀ i, ∀ g ∈ iso (gen (S i)) (Δ i) (x i) (y i), 𝒴 i = g • 𝒳 i) :
    Counts Θ ν Δ Γ n (fun i r => r.Is (iso (gen (S i)) (Δ i) (x i) (y i)))
      fun i => Text.viaShapes (S i) (Δ i) (Γ i) (𝒳 i) (𝒴 i) (x i) (y i) := by
  refine .first? h𝒳 ne ?_
  enter X hX mem
  have goodX (i) : (X i).Good (Γ i) := good i _ (mem i)
  have smallX := hX.resize_small (small_good st.family) goodX
  have members : PolyEnum Θ fun i => Γ i := .coe_finset st.family
  keep table ← course_through st.enum st.gens st.family (fun i => (st.scene i).keepsΓ) (fun _ => Subset.rfl)
    fun i => (st.scene i).card_le
  keep automorphisms := poly_shapeAuts st.family smallX
  have lifts : Poly (Θ.all fun i => Perm (Γ i)) fun p => (above (through (Γ p.1) (S p.1)) p.2.1).isSome = true := by
    poly
  keep described ← course_describe members automorphisms (lifts.congr fun _ => propext isSome_above)
    ((PBd.const 2).of_le fun i => (giant i).relIndex_le _)
  keep lifted := by poly
  keep group ← course_tidy st.enum lifted
  have other := (small_good st.family).var (P := fun i Y => Y ∈ elems (𝒴 i)) fun i Y h => good' i Y (mem_elems.1 h)
  keep alignments := h𝒴.finset_elems.list_map (other.mk (poly_shapeAlign st.family.weaken smallX.weaken other))
  keep carriers := by poly
  refine (counts_join st st.window hx hy .nil group carriers (Shape.poly_top smallX) (fun i => ?_) fun i => ?_).mono
    fun i => ?_
  · exact (st.scene i).fits (goodX i) length_tidy_le (gen_shapeGroup (st.scene i).keepsΓ (goodX i)).le
  · rw [List.filterMap_map]
    exact covers_shapes (st.scene i) (goodX i) fun g hg => canon i g hg ▸ smul_mem_smul_finset (mem i)
  · grw [List.length_filterMap_le, List.length_map, length_elems, card]

variable (large : ∀ i, 8 * testSize (Fintype.card (Ω i)) < #(Γ i))
include large

omit [∀ i, Enc.Injective (Ω i)] in
private theorem bd_testTuples (inside : ∀ i, V i ⊆ Γ i) :
    PBd Θ fun i => (#(V i) + testSize (Fintype.card (Ω i)) + 1) ^ testSize (Fintype.card (Ω i)) := by
  refine (st.big.pow 2).of_le fun i => ?_
  have base := base_le (st.scene i).card_le (large i) le_rfl
  have card := card_le_card (inside i)
  rw [big_eq (testSize_le st large i), ← pow_mul, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (by omega) _

private theorem poly_testTuples (hV : Poly Θ V) (inside : ∀ i, V i ⊆ Γ i) :
    Poly Θ fun i => tuples (V i) (testSize (Fintype.card (Ω i))) := by poly [bd_testTuples]

private theorem poly_colors (hV : Poly Θ V) (hV' : Poly Θ V') (inside : ∀ i, V i ⊆ Γ i)
    (inside' : ∀ i, V' i ⊆ Γ i) {R : ∀ i, Finset ((Fin (testSize (Fintype.card (Ω i))) → Finset (Ω i)) ×
      (Fin (testSize (Fintype.card (Ω i))) → Finset (Ω i)))} (hR : Poly Θ R) :
    Poly Θ fun i => Table.of (V' i) (indexColor (V i) (R i)) := by
  refine Poly.share (poly_testTuples st large hV inside).finset_elems ?_
  keep listed
  exact poly_table hV' (by poly) (bd_testTuples st large inside') (by poly [indexColor])

private theorem course_tableShapes {X : Θ.ι → Interface} [∀ i, InterfaceCode (X i)] {ans : ∀ i, AllowedAnswers (X i)}
    {ok w n} {c : ∀ i, (Fin (testSize (Fintype.card (Ω i))) → Finset (Ω i)) → ℕ} (hV : Poly Θ V)
    (inside : ∀ i, V i ⊆ Γ i) (colors : Poly Θ fun i => Table.of (V i) (c i)) :
    Course Θ ans ok w (fun i => Text.shapes (Crypto.bitLen (Fintype.card (Ω i))) (Γ i) (V i) (Table.of (V i) (c
    i)).color)
      (fun i => shapes (Crypto.bitLen (Fintype.card (Ω i))) (Γ i) (V i) (c i)) n :=
  (course_shapes (by poly) (by poly) st.family hV (by exact Table.color.poly colors.weaken .var)
    (bd_testTuples st large inside) (bd_rounds st) (fun i => (st.scene i).tiles) (fun i => (st.scene i).lt_two_pow)
    inside).congr fun _ => shapes_table

variable [∀ i, Enc (A i)] (hx : Poly Θ x)
include hx

private theorem counts_allFull : Counts Θ ν Δ Γ (fun i => big (Fintype.card (Ω i)) ^ 3)
    (fun i F => gen F = allFull (gen (S i)) (Δ i) (Γ i) (x i)) fun i => Text.allFull (S i) (Δ i) (Γ i) (x i) := by
  have few (i) : (#(Γ i) + 1) ^ testSize (Fintype.card (Ω i)) ≤ big (Fintype.card (Ω i)) :=
    pow_le_big (Nat.succ_le_succ (st.scene i).card_le) le_rfl (testSize_le st large i)
  have sets : Poly Θ fun i => (Γ i).powersetCard (testSize (Fintype.card (Ω i))) :=
    .finset_powersetCard (by poly) st.family (st.big.of_le fun i => (min_le_left ..).trans (few i))
  refine .last (.mono (.mapA (c := fun i => certCalls (Fintype.card (Ω i)) (testSize (Fintype.card (Ω i))))
    (P := fun i T L => gen L = ⨆ _ : Full (gen (S i)) (Δ i) (x i) T, fullGroup (gen (S i)) (Δ i) (x i) T)
    sets.finset_elems ?_) fun i => ?_) ?_
  · enter T hT mem
    have mem (i) := mem_powersetCard.1 (mem_elems.1 (mem i))
    exact counts_fullGens st hx (hT.resize_small (.subset st.family) fun i => (mem i).1) (fun i => (mem i).1)
      fun i => (mem i).2.le
  · grw [length_elems, card_powersetCard, Nat.choose_le_pow, certCalls_le (st.scene i).card_le (large i), pow_succ' _ 2,
      Nat.le_add_right #(Γ i) 1, few i]
  enter certificates hc each
  refine (course_tidy st.enum hc.list_flatten).briskCosts fun i =>
    (gen_strongGens (acts_perm _)).trans (le_antisymm (gen_le.2 ?_) ?_)
  · refine List.forall_mem_flatten.2 fun L hL => gen_le.1 ?_
    obtain ⟨T, hT, same⟩ := Crypto.forall₂_mem_right (each i) hL
    exact le_iSup₂_of_le T (mem_elems.1 hT) same.le
  · refine iSup₂_le fun T hT => ?_
    obtain ⟨L, hL, same⟩ := Crypto.forall₂_mem_left (each i) (mem_elems.2 hT)
    exact same.ge.trans (gen_mono (List.sublist_flatten_of_mem hL).subset)

variable (hy : Poly Θ y)
include hy

private theorem counts_compareCerts {s t : ∀ i, Fin (testSize (Fintype.card (Ω i))) → Finset (Ω i)} (hs : Poly Θ s)
    (ht : Poly Θ t) (mem : ∀ i j, s i j ∈ Γ i) :
    Counts Θ ν Δ Γ (fun i => certCalls (Fintype.card (Ω i)) (testSize (Fintype.card (Ω i))))
      (fun i b => b = true ↔ Related (gen (S i)) (Δ i) (x i) (y i) (s i) (t i))
      fun i => Text.compareCerts (S i) (Δ i) (x i) (y i) (s i) (t i) := by
  have inside (i) : univ.image (s i) ⊆ Γ i := image_subset_iff.2 fun j _ => mem i j
  refine (counts_cert (T' := fun i => univ.image (t i)) st hx (by poly) inside
    (fun _ => card_image_le.trans (card_fin _).le) hy (by poly)).last ?_
  enter last hl is
  refine .option_elim hl (.pure (.const _) fun q => by simp [Related, ← (q.2 ▸ is q.1).is.set]) ?_
  enter p hp found
  have index (i) : (MulAction.stabilizer _ (s i)).relIndex (gen (p i).1.gens) ≤ big (Fintype.card (Ω i)) + 1 := by
    have keeps : Keeps (gen (p i).1.gens) (univ.image (s i)) :=
      (is i).gen_eq (st.scene i).keepsΔ (found i) ▸ keeps_certGroup
    have tuples : Keeps (gen (p i).1.gens) (tuples (univ.image (s i)) (testSize (Fintype.card (Ω i)))) :=
      fun g hg _ ht => mem_tuples.2 fun j => keeps g hg _ (mem_tuples.1 ht j)
    refine relIndex_stabilizer_le (tuples.encard_orbit_le (mem_tuples.2 fun j => mem_image_of_mem _ (mem_univ j)) ?_)
    grw [card_tuples, card_image_le, card_fin, testSize_pow_lt (st.scene i).card_le (large i)]
  keep described ← course_describe st.enum (by poly) ((poly_smul_tuple .var hs.weaken).eq hs.weaken)
    ((st.big.add (.const 1)).of_le index)
  exact .step (described.fst.list_any ((poly_smul_tuple (by poly) hs.weaken).eq ht.weaken).decide)
    fun i => Coset.any_iff.trans (by rw [Related, ← (is i).is.set, found]; rfl)

private theorem counts_related (hV : Poly Θ V) (hV' : Poly Θ V') (inside : ∀ i, V i ⊆ Γ i) (inside' : ∀ i, V' i ⊆ Γ i) :
    Counts Θ ν Δ Γ (fun i => big (Fintype.card (Ω i)) ^ 4)
      (fun i R => R = related (gen (S i)) (Δ i) (x i) (y i) (testSize (Fintype.card (Ω i))) (V i) (V' i))
      fun i => Text.related (S i) (Δ i) (x i) (y i) (testSize (Fintype.card (Ω i))) (V i) (V' i) := by
  classical
  have card (i) {U : Finset (Finset (Ω i))} (hU : U ⊆ Γ i) :
      #(tuples U (testSize (Fintype.card (Ω i)))) ≤ big (Fintype.card (Ω i)) :=
    card_tuples.trans_le (pow_le_big ((card_le_card hU).trans ((st.scene i).card_le.trans (Nat.le_succ _))) le_rfl
      (testSize_le st large i))
  have hk : PolyU Θ fun i => testSize (Fintype.card (Ω i)) := by poly
  refine ((BriskCosts.biUnion (c := fun i => certCalls (Fintype.card (Ω i)) (testSize (Fintype.card (Ω i))))
    (v := fun i p => if Related (gen (S i)) (Δ i) (x i) (y i) p.1 p.2 then {p} else ∅) ?pairs ?compare).imp
      fun i R same => same.trans ?value).mono fun i => ?count
  case pairs => poly [poly_testTuples st large hV inside, poly_testTuples st large hV' inside']
  case compare =>
    enter p hp mem
    have mem (i) := (mem_product.1 (mem_elems.1 (mem i))).imp_left fun mem => (mem_filter.1 mem).1
    have pair := hp.resize_small ((small_tuples hV hk).prod (small_tuples hV' hk)) mem
    refine (counts_compareCerts st large hx hy pair.fst pair.snd fun i j => inside i (mem_tuples.1 (mem i).1 j)).last ?_
    enter found hf right
    refine .ite hf.eq_true (.pure (by poly) fun q => ?_) (.pure (by poly) fun q => ?_) <;> simp [← right, q.2]
  case value =>
    ext p
    simp only [related, mem_filter (s := _ ×ˢ _), mem_biUnion]
    grind
  case count =>
    grw [card_product, card_filter_le, card i (inside i), card i (inside' i),
      certCalls_le (st.scene i).card_le (large i)]
    exact le_of_eq (by ring)

variable (giant : ∀ i, Giant (gen (S i)) (Γ i))
include giant

/-- Case 3, for the complements `V`, `V'` of the supports. -/
private theorem counts_viaRelated (hV : Poly Θ V) (hV' : Poly Θ V') (inside : ∀ i, V i ⊆ Γ i)
    (inside' : ∀ i, V' i ⊆ Γ i) (half : ∀ i, #(Γ i) < 2 * #(V i))
    (notFull : ∀ i, ∀ T ⊆ V i, #T = testSize (Fintype.card (Ω i)) → ¬Full (gen (S i)) (Δ i) (x i) T)
    (canon : ∀ i, ∀ g ∈ iso (gen (S i)) (Δ i) (x i) (y i), V' i = g • V i) :
    Counts Θ ν Δ Γ (fun i => 3 * big (Fintype.card (Ω i)) ^ 9) (fun i r => r.Is (iso (gen (S i)) (Δ i) (x i) (y i)))
      fun i => Text.viaRelated (S i) (Δ i) (Γ i) (V i) (V' i) (x i) (y i) := by
  have total (i) : big (Fintype.card (Ω i)) ^ 4 + (big (Fintype.card (Ω i)) ^ 4 + big (Fintype.card (Ω i)) ^ 6) ≤
      3 * big (Fintype.card (Ω i)) ^ 9 := by
    grw [big_pow_le (show 4 ≤ 9 by decide), big_pow_le (show 6 ≤ 9 by decide)]
    omega
  refine .mono ((counts_related st large hx hx hV hV inside inside).bind_eq ?_) total
  keep hR
  refine (counts_related st large hx hy hV hV' inside inside').bind_eq ?_
  keep hR'
  keep colors := (poly_colors st large hV hV inside inside hR).mk (poly_colors st large hV hV' inside inside' hR')
  keep h𝒳 ← course_tableShapes st large hV inside colors.fst
  keep h𝒴 ← course_tableShapes st large hV' inside' colors.snd
  refine counts_viaShapes st hx hy giant h𝒳 h𝒴 (fun i => ?_)
    (fun i _ => good_shapes (st.scene i).tiles (st.scene i).lt_two_pow (inside i))
    (fun i _ => good_shapes (st.scene i).tiles (st.scene i).lt_two_pow (inside' i))
    (fun i => (card_shapes_le (st.scene i).tiles (st.scene i).lt_two_pow (inside' i)).trans
      (shapeBound_le (st.scene i).card_le (large i) le_rfl)) fun i g hg => ?_
  · have := le_testSize (Fintype.card (Ω i))
    have := large i
    have := half i
    exact shapes_nonempty (st.scene i).tiles (st.scene i).lt_two_pow (inside i) (by omega) (by omega) (by omega)
      (bigTwin_indexColor (st.scene i).keepsΔ (by omega) (notFull i))
  · rw [canon i g hg, ← shapes_smul g fun t _ => indexColor_smul (st.scene i).keepsΔ hg t,
      (st.scene i).keepsΓ.smul_eq hg.1]

/-- The cases of Section 6.2, for the groups `F`, `F'` of the certificates of fullness of `x`, `y`. -/
private theorem counts_aggregate (hF : Poly Θ F) (hF' : Poly Θ F')
    (full : ∀ i, gen (F i) = allFull (gen (S i)) (Δ i) (Γ i) (x i))
    (full' : ∀ i, gen (F' i) = allFull (gen (S i)) (Δ i) (Γ i) (y i)) :
    Counts Θ ν Δ Γ (fun i => 3 * big (Fintype.card (Ω i)) ^ 9) (fun i r => r.Is (iso (gen (S i)) (Δ i) (x i) (y i)))
      fun i => Text.aggregate (S i) (Δ i) (Γ i) (F i) (F' i) (x i) (y i) := by
  have le_three_mul (m : ℕ) : m ≤ 3 * m := by omega
  have sc := st.scene
  have keeps (i) : Keeps (gen (F i)) (Γ i) := full i ▸ keeps_allFull (sc i).keepsΔ (sc i).keepsΓ
  have keeps' (i) : Keeps (gen (F' i)) (Γ i) := full' i ▸ keeps_allFull (sc i).keepsΔ (sc i).keepsΓ
  have conj (i g) (hg : g ∈ iso (gen (S i)) (Δ i) (x i) (y i)) : gen (F' i) = MulAut.conj g • gen (F i) :=
    full i ▸ full' i ▸ allFull_eq_conj (sc i).keepsΔ (sc i).keepsΓ hg
  have fixes (i g) (hg : g ∈ iso (gen (S i)) (Δ i) (x i) (y i)) : g • Γ i = Γ i := (sc i).keepsΓ.smul_eq hg.1
  keep hP ← course_orbits hF st.family keeps
  keep hP' ← course_orbits hF' st.family keeps'
  keep fixed := by poly [ofSize]
  refine .ite (st.family.finset_card_nat.nat_lt ((Poly.const 2).nat_mul fixed.fst.finset_card_nat)) ?_ ?_
  · enter smallSupport
    exact counts_viaRelated st large hx hy giant fixed.fst fixed.snd (fun _ => ofSize_orbits_subset)
      (fun _ => ofSize_orbits_subset) smallSupport (fun i _ => not_full (sc i).keepsΔ (sc i).keepsΓ (full i))
      fun i g hg => conj i g hg ▸ ofSize_conj (fixes i g hg)
  enter largeSupport
  keep long := by poly [ofSize]
  refine .ite (long.fst.eq .finset_empty) ?_ ?_
  · enter noLong
    keep colored := by poly
    simp only [lengthShapes_orbits] at colored ⊢
    refine counts_viaShapes st hx hy giant colored.fst colored.snd (fun i => ?_)
      (fun i _ => good_orbitShapes (sc i).tiles) (fun i _ => good_orbitShapes (sc i).tiles) (fun i => ?_)
      fun i g hg => by rw [← orbitShapes_smul, ← conj i g hg, fixes i g hg]
    · exact orbitShapes_nonempty (not_lt.1 (largeSupport i)) fun a ha => not_lt.1 fun long =>
        notMem_empty a (noLong i ▸ mem_ofSize_orbits.2 ⟨ha, long⟩)
    · grw [card_orbitShapes_le, (sc i).card_le, succ_le_big, ← le_three_mul, ← Nat.le_self_pow (by decide)]
  enter someLong
  have orbit (i a) (ha : a ∈ ofSize (orbits (gen (F i)) (Γ i)) (#(Γ i) < 2 * ·)) := ofSize_orbits_eq (fun _ => id) ha
  have half (i) : #(Γ i) < 2 * #(ofSize (orbits (gen (F i)) (Γ i)) (#(Γ i) < 2 * ·)) :=
    have ⟨a, ha⟩ := nonempty_of_ne_empty (someLong i); orbit i a ha ▸ (mem_ofSize_orbits.1 ha).2
  refine briskCosts_ifGiant st.enum hF long.fst (fun i => (keeps i).ofSize)
    (fun i => (card_le_card ofSize_orbits_subset).trans (sc i).card_le) ?_ ?_
  · enter symmetric
    exact (counts_pullback st hx hy hF long.fst long.snd (fun _ => ofSize_orbits_subset) half
      (fun i => (full i).trans_le (allFull_le_aut (sc i).keepsΔ)) symmetric
      fun i g hg => conj i g hg ▸ ofSize_conj (fixes i g hg)).mono
      fun _ => (big_pow_le (by decide)).trans (le_three_mul _)
  enter notSymmetric
  keep h𝒳 ← course_stageShapes st large hF long.fst (fun _ => ofSize_orbits_subset) fun i => (keeps i).ofSize
  keep h𝒴 ← course_stageShapes st large hF' long.snd (fun _ => ofSize_orbits_subset) fun i => (keeps' i).ofSize
  refine counts_viaShapes st hx hy giant h𝒳 h𝒴 (fun i => ?_)
    (fun i _ => good_groupShapes (sc i).tiles (sc i).lt_two_pow ofSize_orbits_subset)
    (fun i _ => good_groupShapes (sc i).tiles (sc i).lt_two_pow ofSize_orbits_subset) (fun i => ?_) fun i g hg => ?_
  · exact groupShapes_nonempty (sc i).tiles ofSize_orbits_subset (half i) (large i) (keeps i).ofSize
      (fun a ha => by rw [orbit i a ha, orbitIn_orbitIn (self_mem_orbitIn (ofSize_orbits_subset ha))]) (notSymmetric i)
  · grw [card_groupShapes_le (sc i).tiles (sc i).lt_two_pow ofSize_orbits_subset,
      groupBound_le (sc i).card_le (large i), ← le_three_mul]
  · rw [← groupShapes_smul, fixes i g hg, conj i g hg, ofSize_conj (fixes i g hg)]

/-- The case that `G` acts on `Γ` as a giant (Section 6). -/
theorem counts_giantCase : Counts Θ ν Δ Γ (fun i => big (Fintype.card (Ω i)) ^ 10)
    (fun i r => r.Is (iso (gen (S i)) (Δ i) (x i) (y i))) fun i => Text.giantCase (S i) (Δ i) (Γ i) (x i) (y i) := by
  refine .mono ((counts_allFull st large hx).bind ((counts_allFull st.weaken (large ·.1) hy.weaken).bind ?_))
    fun i => total_le (st.scene i).card_le (large i)
  enter F hF full, F' hF' full'
  exact counts_aggregate st large hx hy giant hF hF' full full'

end QL.Bab16
