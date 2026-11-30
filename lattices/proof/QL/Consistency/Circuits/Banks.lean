/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Player.Branches.Comps
public import QLStatement.Base.Tie.Circuit.Socket
import QL.Quantum.Built.Applied
public import QL.Quantum.Player.Branches.Channel

/-! # The definition of a run of a staged circuit is sound

The branches with the output `y` of a run of `R` weigh at most what Born's rule gives to `y`; so exactly that if all
branches halt (for programs: `Consistency/Circuits/BankRuns`). -/

public section

namespace QL.Consistency

open Crypto Matrix QAct Staged Banks
open scoped ComplexOrder MatrixOrder

variable {n : ℕ} {J α β γ : Type}

/-- `|a⟩⟨a'|` on the qubits, the discarded part being traced out. -/
private noncomputable def cell (lay : α → Option (BitVec n × J)) (a a' : α) : QState n :=
  ∑ᶠ (s ∈ lay a) (s' ∈ lay a') (_ : s.2 = s'.2), single s.1 s'.1 1

/-- The state of the qubits for the amplitudes `ψ`. -/
private noncomputable def state (lay : α → Option (BitVec n × J)) (ψ : α →₀ ℂ) : QState n :=
  ψ.sum fun a c => ψ.sum fun a' c' => (c * star c') • cell lay a a'

open Classical in
private theorem cell_some {lay : α → Option (BitVec n × J)} {a a' s s'} (h : lay a = some s) (h' : lay a' = some s') :
    cell lay a a' = if s.2 = s'.2 then single s.1 s'.1 1 else 0 := by
  simp only [cell, h, h', Option.mem_def, Option.some.injEq, finsum_cond_eq_right]
  exact finsum_eq_if

private theorem state_eq (lay : α → Option (BitVec n × J)) {ψ : α →₀ ℂ} {G : Finset α} (h : ψ.support ⊆ G) :
    state lay ψ = ∑ a ∈ G, ∑ a' ∈ G, (ψ a * star (ψ a')) • cell lay a a' := by
  rw [state, Finsupp.sum_of_support_subset _ h _ (by simp)]
  exact Finset.sum_congr rfl fun a _ => Finsupp.sum_of_support_subset _ h _ (by simp)

/-- `Φ` acts on the states that occur as the operator `M`. -/
private structure Sound (Φ : QState n →ₗ[ℂ] QState n) (M : Matrix β α ℂ) (lay : α → Option (BitVec n × J))
    (lay' : β → Option (BitVec n × J)) : Prop where
  finite : ∀ a, (lay a).isSome → {b | M b a ≠ 0}.Finite
  occurs : ∀ a b, (lay a).isSome → M b a ≠ 0 → (lay' b).isSome
  acts : ∀ (ψ : α →₀ ℂ) (φ : β →₀ ℂ), (∀ a ∈ ψ.support, (lay a).isSome) → (∀ b, φ b = ψ.sum fun a c => M b a * c) →
    Φ (state lay ψ) = state lay' φ

namespace Sound

variable {Φ Φ' : QState n →ₗ[ℂ] QState n} {M : Matrix β α ℂ} {lay : α → Option (BitVec n × J)}
  {lay' : β → Option (BitVec n × J)} {lay'' : γ → Option (BitVec n × J)}

private theorem exists_finset (h : Sound Φ M lay lay') {ψ : α →₀ ℂ} (hψ : ∀ a ∈ ψ.support, (lay a).isSome) :
    ∃ G : Finset β, (∀ a ∈ ψ.support, ∀ b, M b a ≠ 0 → b ∈ G) ∧ ∀ b ∈ G, (lay' b).isSome := by
  have finite : (⋃ a ∈ ψ.support, {b | M b a ≠ 0}).Finite :=
    ψ.support.finite_toSet.biUnion fun a ha => h.finite a (hψ a ha)
  refine ⟨finite.toFinset, fun a ha b hb => finite.mem_toFinset.2 (Set.mem_biUnion ha hb), fun b hb => ?_⟩
  obtain ⟨a, ha, hb⟩ := Set.mem_iUnion₂.1 (finite.mem_toFinset.1 hb)
  exact h.occurs a b (hψ a ha) hb

private theorem image (h : Sound Φ M lay lay') {ψ : α →₀ ℂ} (hψ : ∀ a ∈ ψ.support, (lay a).isSome) :
    ∃ φ : β →₀ ℂ, (∀ b ∈ φ.support, (lay' b).isSome) ∧ ∀ b, φ b = ψ.sum fun a c => M b a * c := by
  obtain ⟨G, mem, occurs⟩ := h.exists_finset hψ
  refine ⟨.onFinset G (fun b => ψ.sum fun a c => M b a * c) fun b hb => ?_,
    fun b hb => occurs b (Finsupp.support_onFinset_subset hb), fun _ => rfl⟩
  obtain ⟨a, ha, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  exact mem a ha b (left_ne_zero_of_mul hb)

private theorem comp {M' : Matrix γ β ℂ} {N : Matrix γ α ℂ} (h : Sound Φ M lay lay') (h' : Sound Φ' M' lay' lay'')
    (hN : ∀ c a, (lay a).isSome → N c a = ∑ᶠ b, M' c b * M b a) : Sound (Φ' ∘ₗ Φ) N lay lay'' := by
  have via {a c} (ha : (lay a).isSome) (hc : N c a ≠ 0) : ∃ b, M b a ≠ 0 ∧ M' c b ≠ 0 := by
    by_contra! never
    refine hc ((hN c a ha).trans (finsum_eq_zero_of_forall_eq_zero fun b => ?_))
    by_cases e : M b a = 0 <;> simp [e, never b]
  refine ⟨fun a ha => ((h.finite a ha).biUnion fun b hb => h'.finite b (h.occurs a b ha hb)).subset fun c hc => ?_,
    fun a c ha hc => ?_, fun ψ χ hψ hχ => ?_⟩
  · obtain ⟨b, hb, hc⟩ := via ha hc
    exact Set.mem_biUnion hb hc
  · obtain ⟨b, hb, hc⟩ := via ha hc
    exact h'.occurs b c (h.occurs a b ha hb) hc
  obtain ⟨φ, occurs, hφ⟩ := h.image hψ
  obtain ⟨G, mem, -⟩ := h.exists_finset hψ
  suffices hχ : ∀ c, χ c = φ.sum fun b x => M' c b * x by
    rw [LinearMap.comp_apply, h.acts ψ φ hψ hφ, h'.acts φ χ occurs hχ]
  intro c
  have inside : φ.support ⊆ G := fun b hb => by
    obtain ⟨a, ha, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hφ b ▸ Finsupp.mem_support_iff.1 hb)
    exact mem a ha b (left_ne_zero_of_mul hb)
  rw [hχ, Finsupp.sum_of_support_subset _ inside _ (by simp)]
  simp only [hφ, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [hN c a (hψ a ha), finsum_eq_sum_of_support_subset (s := G) _ fun b hb => mem a ha b (right_ne_zero_of_mul hb)]
  simp [Finset.sum_mul, mul_assoc]

/-- The same under other names, among basis states that do not occur. -/
private theorem push {α' β' : Type} {f : α → α'} {g : β → β'} (hf : f.Injective) (hg : g.Injective) {N : Matrix β' α' ℂ}
    {lay : α' → Option (BitVec n × J)} {lay' : β' → Option (BitVec n × J)} (h : Sound Φ M (lay ∘ f) (lay' ∘ g))
    (src : ∀ a, (lay a).isSome → a ∈ Set.range f) (same : ∀ b a, N (g b) (f a) = M b a)
    (off : ∀ b a, N b (f a) ≠ 0 → b ∈ Set.range g) : Sound Φ N lay lay' := by
  have state_map {α α' : Type} {f : α → α'} (hf : f.Injective) (lay : α' → Option (BitVec n × J)) (ψ : α →₀ ℂ) :
      state lay (ψ.mapDomain f) = state (lay ∘ f) ψ := by
    simp only [state, Finsupp.sum_mapDomain_index_inj hf]
    rfl
  refine ⟨fun a ha => ?_, fun a b ha hb => ?_, fun ψ φ hψ hφ => ?_⟩
  · obtain ⟨a, rfl⟩ := src a ha
    exact ((h.finite a ha).image g).subset fun b hb => by
      obtain ⟨b, rfl⟩ := off b a hb
      exact ⟨b, fun e => hb ((same b a).trans e), rfl⟩
  · obtain ⟨a, rfl⟩ := src a ha
    obtain ⟨b, rfl⟩ := off b a hb
    exact h.occurs a b ha (same b a ▸ hb)
  obtain ⟨ψ, rfl⟩ : ∃ ψ₀, Finsupp.mapDomain f ψ₀ = ψ :=
    ⟨_, Finsupp.mapDomain_comapDomain f hf ψ fun a ha => src a (hψ a ha)⟩
  simp only [Finsupp.sum_mapDomain_index_inj hf] at hφ
  obtain ⟨φ, rfl⟩ : ∃ φ₀, Finsupp.mapDomain g φ₀ = φ := ⟨_, Finsupp.mapDomain_comapDomain g hg φ fun b hb => by
    obtain ⟨a, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hφ b ▸ Finsupp.mem_support_iff.1 hb)
    exact off b a (left_ne_zero_of_mul hb)⟩
  rw [state_map hf, state_map hg]
  refine h.acts ψ φ (fun a ha => hψ _ ?_) fun b => by
    simpa [Finsupp.mapDomain_apply_of_injective hg, same] using hφ (g b)
  simpa [Finsupp.mapDomain_apply_of_injective hf] using ha

/-- Fewer basis states. -/
private theorem part (h : Sound Φ M lay lay') {part part'} (src : ∀ a, part a = lay a ∨ part a = none)
    (tgt : ∀ b, part' b = lay' b ∨ part' b = none) (occurs : ∀ a b, M b a ≠ 0 → (part a).isSome → (part' b).isSome) :
    Sound Φ M part part' := by
  have less {α : Type} {lay part : α → Option (BitVec n × J)} (e : ∀ a, part a = lay a ∨ part a = none) {a}
      (ha : (part a).isSome) : part a = lay a := (e a).resolve_right fun none => by simp [none] at ha
  have same {α : Type} {lay part : α → Option (BitVec n × J)} (e : ∀ a, part a = lay a ∨ part a = none) {ψ : α →₀ ℂ}
      (hψ : ∀ a ∈ ψ.support, (part a).isSome) : state part ψ = state lay ψ :=
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a' ha' => by
      simp only [cell, less e (hψ a ha), less e (hψ a' ha')]
  refine ⟨fun a ha => h.finite a (less src ha ▸ ha), fun a b ha hb => occurs a b hb ha, fun ψ φ hψ hφ => ?_⟩
  have image (b) (hb : b ∈ φ.support) : (part' b).isSome := by
    obtain ⟨a, ha, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hφ b ▸ Finsupp.mem_support_iff.1 hb)
    exact occurs a b (left_ne_zero_of_mul hb) (hψ a ha)
  rw [same src hψ, same tgt image, h.acts ψ φ (fun a ha => less src (hψ a ha) ▸ hψ a ha) hφ]

end Sound

variable {X : Type} {A B : X → Type}

private theorem finsum_fiber {g : (Σ x, B x) → QState n} {G : Finset (Σ x, B x)} (x : X)
    (h : ∀ b, g b ≠ 0 → b ∈ G ∧ b.1 = x) : ∑ᶠ b, g ⟨x, b⟩ = ∑ b ∈ G, g b := by
  rw [← finsum_eq_sum_of_support_subset g fun b hb => (h b hb).1, ← finsum_mem_range sigma_mk_injective]
  refine finsum_congr fun b => ?_
  by_cases zero : g b = 0
  · simp [zero]
  · obtain ⟨_, b⟩ := b
    obtain rfl := (h _ zero).2
    simp

section
open Classical
variable {Φ : QState n →ₗ[ℂ] QState n} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay : Layout (BitVec n × J) A}
  {lay' : Layout (BitVec n × J) B}

private theorem block {b : Σ x, B x} {x a} (hb : blockDiagonal' U b ⟨x, a⟩ ≠ 0) : ∃ b', b = ⟨x, b'⟩ ∧ U x b' a ≠ 0 := by
  obtain ⟨x', b⟩ := b
  obtain rfl : x' = x := by_contra fun ne => hb (blockDiagonal'_apply_ne _ _ _ ne)
  exact ⟨b, rfl, by simpa using hb⟩

private theorem occurs (h : Realizes Φ U lay lay') {a b} (ha : (lay a).isSome) (hb : blockDiagonal' U b a ≠ 0) :
    (lay' b).isSome := have ⟨b', e, hb⟩ := block hb; e ▸ (h.2.1 a.1 a.2 ha).2 b' hb

private theorem map_cell (h : Realizes Φ U lay lay') {a a'} (ha : (lay a).isSome) (ha' : (lay a').isSome)
    {G : Finset (Σ x, B x)} (mem : ∀ b, blockDiagonal' U b a ≠ 0 → b ∈ G)
    (mem' : ∀ b, blockDiagonal' U b a' ≠ 0 → b ∈ G) : Φ (cell lay a a') =
      ∑ b ∈ G, ∑ b' ∈ G, (blockDiagonal' U b a * star (blockDiagonal' U b' a')) • cell lay' b b' := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 ha
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 ha'
  have entry := h.2.2 a.1 a.2 s a'.1 a'.2 s' hs hs'
  rw [cell_some hs hs']
  dsimp only at entry
  split_ifs at entry ⊢
  · rw [entry, ← finsum_fiber a.1 fun b hb => ?_]
    · refine finsum_congr fun b => ?_
      rw [← finsum_fiber a'.1 fun b' hb' => ?_]
      · simp only [cell, smul_finsum, smul_single, smul_eq_mul, mul_one]
        congr! <;> exact (blockDiagonal'_apply_eq ..).symm
      · have ne : blockDiagonal' U b' a' ≠ 0 := fun e => hb' (by simp [e])
        exact ⟨mem' _ ne, (block ne).elim fun _ e => e.1 ▸ rfl⟩
    · have ne : blockDiagonal' U b a ≠ 0 := fun e => hb (by simp [e])
      exact ⟨mem _ ne, (block ne).elim fun _ e => e.1 ▸ rfl⟩
  · refine (map_zero _).trans (Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun b' _ => ?_).symm
    by_contra ne
    have ⟨hb, hb'⟩ := mul_ne_zero_iff.1 (left_ne_zero_of_smul ne)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (occurs h ha hb)
    obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 (occurs h ha' (star_ne_zero.1 hb'))
    obtain ⟨b, rfl, entry₁⟩ := block hb
    obtain ⟨b', rfl, entry₂⟩ := block (star_ne_zero.1 hb')
    exact ne (by rw [cell_some hr hr', ite_eq_right (entry b b' r hr r' hr' entry₁ entry₂), smul_zero])

private theorem Sound.step (h : Realizes Φ U lay lay') : Sound Φ (blockDiagonal' U) lay lay' := by
  have finite (a) (ha : (lay a).isSome) : {b | blockDiagonal' U b a ≠ 0}.Finite :=
    ((h.2.1 a.1 a.2 ha).1.image (Sigma.mk a.1)).subset fun b hb => have ⟨b', e, hb⟩ := block hb; ⟨b', hb, e.symm⟩
  refine ⟨finite, fun _ _ => Consistency.occurs h, fun ψ φ hψ hφ => ?_⟩
  let G := (ψ.support.finite_toSet.biUnion fun a ha => finite a (hψ a ha)).toFinset
  have mem {a b} (ha : a ∈ ψ.support) (hb : blockDiagonal' U b a ≠ 0) : b ∈ G :=
    (Set.Finite.mem_toFinset _).2 (Set.mem_biUnion ha hb)
  have pair (a) (ha : a ∈ ψ.support) (a') (ha' : a' ∈ ψ.support) :=
    map_cell h (hψ a ha) (hψ a' ha') (fun _ => mem ha) fun _ => mem ha'
  rw [state_eq lay' (G := G) fun b hb => ?_, state_eq lay subset_rfl]
  · simp only [map_sum, map_smul, hφ, Finsupp.sum, star_sum, Finset.sum_mul_sum, Finset.sum_smul]
    rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a' ha' => by rw [pair a ha a' ha']]
    simp only [Finset.smul_sum, smul_smul]
    rw [← Finset.sum_product', Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_product]
    congr! 3
    rw [star_mul']
    ring
  · obtain ⟨a, ha, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hφ b ▸ Finsupp.mem_support_iff.1 hb)
    exact mem ha (left_ne_zero_of_mul hb)

end

/-- `Φ` is positive and at least the channel of the finitely many branches `p`. -/
private structure Bounds (Φ : QState n →ₗ[ℂ] QState n) (p : Branches) : Prop where
  on : p.On n
  pos : ∀ σ, 0 ≤ σ → 0 ≤ Φ σ
  le : ∀ σ, 0 ≤ σ → p.channel σ ≤ Φ σ

private theorem channel_eq {p : Branches} (h : p.Finite) (σ : QState n) :
    p.channel σ = ∑ l ∈ h.toFinset, stateAt n (after ⟨n, σ⟩ l) := finsum_mem_eq_finite_toFinset_sum _ h

private theorem exists_bounds {p : Branches} (h : p.On n) : ∃ Φ, Bounds (n := n) Φ p ∧ ∀ σ, p.channel σ = Φ σ := by
  choose f hf using fun l => exists_lin n l n
  have e (σ) : p.channel σ = (∑ l ∈ h.1.toFinset, f l) σ := by simp [channel_eq h.1, hf]
  refine ⟨_, ⟨h, fun σ hσ => ?_, fun σ _ => (e σ).le⟩, e⟩
  rw [← e, channel_eq h.1]
  exact Finset.sum_nonneg fun l _ => (posSemidef_after (K := ⟨n, σ⟩) hσ.posSemidef l).nonneg

private theorem Bounds.append {Φ Φ' p q} (h : Bounds (n := n) Φ p) (h' : Bounds Φ' q) :
    Bounds (Φ' ∘ₗ Φ) (Set.image2 (· ++ ·) p q) := by
  classical
  have cut {l} (hl : l ∈ p) (l' σ) : after ⟨n, σ⟩ (l ++ l') = after ⟨n, stateAt n (after ⟨n, σ⟩ l)⟩ l' := by
    have width := h.on.2 l hl σ
    rw [after, List.foldl_append, after]
    unfold after
    generalize List.foldl apply ⟨n, σ⟩ l = K at width ⊢
    obtain ⟨W, τ⟩ := K
    obtain rfl : W = n := width
    rw [stateAt, traceTo_self]
  have on : Branches.On (Set.image2 (· ++ ·) p q) n := ⟨h.on.1.image2 _ h'.on.1, by
    rintro _ ⟨l, hl, l', hl', rfl⟩ σ
    exact (congrArg QBank.W (cut hl l' σ)).trans (h'.on.2 l' hl' _)⟩
  refine ⟨on, fun σ hσ => h'.pos _ (h.pos σ hσ), fun σ hσ => ?_⟩
  obtain ⟨Ψ, bound, eq⟩ := exists_bounds h'.on
  have pos (l) : 0 ≤ stateAt n (after ⟨n, σ⟩ l) := (posSemidef_after (K := ⟨n, σ⟩) hσ.posSemidef l).nonneg
  calc _ = ∑ l ∈ (h.on.1.toFinset ×ˢ h'.on.1.toFinset).image fun x => x.1 ++ x.2, stateAt n (after ⟨n, σ⟩ l) := by
        rw [channel_eq on.1]
        congr 1
        ext
        simp [and_assoc]
    _ ≤ ∑ x ∈ h.on.1.toFinset ×ˢ h'.on.1.toFinset, stateAt n (after ⟨n, σ⟩ (x.1 ++ x.2)) :=
        Finset.sum_image_le_of_nonneg fun l _ => pos l
    _ = Ψ (p.channel σ) := by
        rw [Finset.sum_product, channel_eq h.on.1, map_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        simp only [← eq, channel_eq h'.on.1, cut (h.on.1.mem_toFinset.1 hl)]
    _ ≤ Ψ (Φ σ) := sub_nonneg.1 (map_sub Ψ .. ▸ bound.pos _ (sub_nonneg.2 (h.le σ hσ)))
    _ ≤ _ := eq _ ▸ h'.le _ (h.pos σ hσ)

open Classical in
private theorem product {C : X → Type} (U : ∀ x, Matrix (B x) (A x) ℂ) (V : ∀ x, Matrix (C x) (B x) ℂ) (c a) :
    blockDiagonal' (fun x => .of fun c a => ∑ᶠ b, V x c b * U x b a) c a =
      ∑ᶠ b, blockDiagonal' V c b * blockDiagonal' U b a := by
  obtain ⟨x, a⟩ := a
  rw [← finsum_mem_univ, ← finsum_mem_inter_support_eq _ (Set.range (Sigma.mk x)) _ ?_,
    finsum_mem_range sigma_mk_injective]
  · obtain ⟨x', c⟩ := c
    obtain rfl | ne := eq_or_ne x' x <;> simp [blockDiagonal'_apply_ne, *]
  · ext ⟨x', b⟩
    obtain rfl | ne := eq_or_ne x' x <;> simp [blockDiagonal'_apply_ne, *]

open Classical in
private theorem sound {p : Branches} {C : ∀ x, Staged (A x) (B x)} {lay lay'} (h : Compiles (banks n J) p C lay lay') :
    ∃ Φ, Bounds Φ p ∧ Sound Φ (blockDiagonal' fun x => (C x).mat) lay lay' := by
  have applies {p X} {A B : X → Type} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay lay'}
      (h : (banks n J).applies p U lay lay') : ∃ Φ, Bounds Φ p ∧ Sound Φ (blockDiagonal' U) lay lay' :=
    have ⟨Φ, bound, eq⟩ := exists_bounds h.1
    ⟨Φ, bound, .step ((funext eq : p.channel = Φ) ▸ h.2.2 :)⟩
  have one {X : Type} {A : X → Type} (b a) :
      blockDiagonal' (fun x => (1 : Matrix (A x) (A x) ℂ)) b a = if b = a then 1 else 0 :=
    (congrFun₂ blockDiagonal'_one b a).trans (by convert Matrix.one_apply)
  induction h with
  | step h | measured h => exact applies h
  | @holds _ _ _ _ lay h | @only _ _ _ _ _ lay h =>
    obtain ⟨rfl, -⟩ := h
    refine ⟨.id, ⟨⟨Set.finite_singleton _, by rintro _ rfl _; rfl⟩, fun _ => id, fun σ _ => ?_⟩, ?_⟩
    · simp [Branches.channel, traceTo_self]
    · simp only [mat]
      exact ⟨fun a _ => (Set.finite_singleton a).subset fun _ h => by simpa [one] using h,
        fun a b ha h => (by simpa [one] using h : b = a) ▸ ha,
        fun ψ φ _ hφ => (Finsupp.ext fun b => by simp [hφ, one] : ψ = φ) ▸ rfl⟩
  | seq _ _ ih ih' =>
    obtain ⟨_, bound, sound⟩ := ih
    obtain ⟨_, bound', sound'⟩ := ih'
    exact ⟨_, bound.append bound', sound.comp sound' fun _ _ _ => product ..⟩
  | ctl _ ih =>
    refine ih.imp fun _ h => ⟨h.1, h.2.push (Equiv.sigmaAssoc _).injective (Equiv.sigmaAssoc _).injective
      (fun a _ => (Equiv.sigmaAssoc _).surjective a) ?_ fun b _ _ => (Equiv.sigmaAssoc _).surjective b⟩
    rintro ⟨⟨x, k⟩, b⟩ ⟨⟨x', k'⟩, a⟩
    obtain rfl | ne := eq_or_ne x x'
    · obtain rfl | ne := eq_or_ne k k' <;> simp [mat, Equiv.sigmaAssoc, blockDiagonal'_apply_ne, *]
    · simp [mat, Equiv.sigmaAssoc, blockDiagonal'_apply_ne, ne]
  | named _ ih | guarded _ _ _ ih => exact ih
  | settled _ _ src tgt occurs ih =>
    refine ih.imp fun _ h => ⟨h.1, h.2.part src tgt fun ⟨x, a⟩ ⟨x', b⟩ hb => ?_⟩
    obtain rfl : x' = x := by_contra fun ne => hb (blockDiagonal'_apply_ne _ _ _ ne)
    exact occurs _ a b (by simpa using hb)
  | before h _ ih =>
    obtain ⟨_, bound, sound⟩ := applies h
    obtain ⟨_, bound', sound'⟩ := ih
    exact ⟨_, bound.append bound', sound.comp sound' fun _ a _ =>
      ((finsum_eq_single _ a fun _ ne => by simp [one, ne]).trans (by rw [one]; simp)).symm⟩
  | after _ h ih =>
    obtain ⟨_, bound, sound⟩ := ih
    obtain ⟨_, bound', sound'⟩ := applies h
    exact ⟨_, bound.append bound', sound.comp sound' fun b _ _ =>
      ((finsum_eq_single _ b fun _ ne => by simp [one, ne.symm]).trans (by rw [one]; simp)).symm⟩
  | occurring φ inj _ src tgt ih =>
    have along {A : _ → Type} : Function.Injective fun a : Σ x, A (φ x) => (⟨φ a.1, a.2⟩ : Σ x, A x) :=
      Function.Injective.sigma_map (f₁ := φ) (f₂ := fun _ => id) inj fun _ => Function.injective_id
    refine ih.imp fun _ h => ⟨h.1, h.2.push along along (fun ⟨x, a⟩ ha => ?_) (fun ⟨x, b⟩ ⟨x', a⟩ => ?_)
      fun ⟨x, b⟩ ⟨x', a⟩ hb => ?_⟩
    · obtain ⟨u, rfl⟩ : x ∈ Set.range φ := by_contra fun no => by simp [src ⟨x, a⟩ no] at ha
      exact ⟨⟨u, a⟩, rfl⟩
    · obtain rfl | ne := eq_or_ne x x' <;> simp [blockDiagonal'_apply_ne, inj.ne_iff, *]
    · obtain rfl : x = φ x' := by_contra fun ne => hb (blockDiagonal'_apply_ne _ _ _ ne)
      exact ⟨⟨x', b⟩, rfl⟩

/-- What carries out a family of circuits carries out each part of it. -/
private theorem pull {p : Branches} {C : ∀ x, Staged (A x) (B x)} {lay lay'} (h : Compiles (banks n J) p C lay lay')
    {X' : Type} {φ : X' → X} (inj : φ.Injective) :
    Compiles (banks n J) p (fun x => C (φ x)) (fun a => lay ⟨φ a.1, a.2⟩) fun b => lay' ⟨φ b.1, b.2⟩ :=
  h.part (H := banks n J)
    (fun inj ⟨on, ⟨trace, separate⟩, apart, onward, acts⟩ => ⟨on, ⟨trace, fun l hl _ => separate l hl _⟩,
      fun _ _ s e e' =>
      inj.sigma_map (fun _ => Function.injective_id) (apart _ _ s e e'), fun _ => onward _, fun _ _ _ _ =>
        acts _ _ _ _⟩)
    (fun _ ⟨empty, a, d, len, path, pos, row, bits⟩ => ⟨empty, a, d, len, path, pos, row, fun _ => bits _⟩)
    (fun _ le h => ⟨h.1, (h.2.sole.comp le).only⟩) inj

open Classical in
/-- The writing of the input and the circuit, together, carry out the circuit for this input from `|0⟩`. -/
private theorem exists_body {Y : Type} {F : InputTrial Y} {p : Y → Branches} (h : F.RunBy p) :
    let R := F.R F.input
    ∃ (n : ℕ) (J : Type) (j : J) (body : Branches) (lay : Layout (BitVec n × J) fun _ : Unit => R.T)
      (last : Y → Branches), Compiles (banks n J) body (fun _ => R.circuit) (fun _ => some (0, j)) lay ∧
      (∀ y, (last y).On n ∧ ∀ t t', ∀ s ∈ lay ⟨(), t⟩, ∀ s' ∈ lay ⟨(), t'⟩,
        ((last y).channel (single s.1 s'.1 1)).trace = if s.1 = s'.1 ∧ R.out t = y then 1 else 0) ∧
      ∀ y, ∀ l ∈ p y, ∃ l₁ ∈ body, ∃ l₂ ∈ last y, l = .fresh 0 n :: l₁ ++ l₂ ++ [.free n] :=
  have ⟨n, J, j, _, _, _, _, _, _, last, _, written, all, _, _, reads, paths⟩ := h
  ⟨n, J, j, _, _, last, .before (by convert written) (pull all (φ := fun _ => F.input) fun _ _ _ => rfl),
    fun y => (reads y).imp_left (·.1),
    fun y l hl => have ⟨l₀, h₀, l₁, h₁, l₂, h₂, e⟩ := paths y l hl; ⟨_, ⟨l₀, h₀, l₁, h₁, rfl⟩, l₂, h₂, by simp [e]⟩⟩

private theorem separates_banks : Separates (banks n J) := fun _ _ _ _ _ _ _ h =>
  ⟨h.2.2.1, fun x a ha => (h.2.2.2.1 x a ha).2⟩

/-- New qubits at the start are blank, and giving them back keeps the weight. -/
private theorem trace_framed {l : List QAct} (width : (after ⟨n, single 0 0 1⟩ l).W = n) :
    (after ⟨0, 1⟩ (fresh 0 n :: l ++ [QAct.free n])).qs.trace = (stateAt n (after ⟨n, single 0 0 1⟩ l)).trace := by
  have fresh : apply ⟨0, 1⟩ (fresh 0 n) = ⟨n, single 0 0 1⟩ := QBank.mk_eq_of_cast (Nat.zero_add n) _ _ fun u v => by
    have low (w : BitVec (0 + n)) : w.extractLsb' 0 n = w.cast (Nat.zero_add n) :=
      BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi, -BitVec.getLsbD_eq_getElem]
    have one (a b : BitVec 0) : (1 : QState 0) a b = 1 := Subsingleton.elim a b ▸ one_apply_eq a
    simp [QState.extend, single_apply, eq_comm, low, one]
  rw [after, List.cons_append, List.foldl_cons, fresh, List.foldl_append, trace_traceTo width.ge]
  exact trace_traceTo (Nat.sub_le ..) _

open Classical in
/-- If `Ψ` keeps the weight of the basis states in `S` only, it leaves of a superposition of basis states at distinct
places the squares of the amplitudes in `S`. -/
private theorem trace_state {lay : α → Option (BitVec n × J)} {φ : α →₀ ℂ} {Ψ : QState n →ₗ[ℂ] QState n} {S : α → Prop}
    (occurs : ∀ t ∈ φ.support, (lay t).isSome) (apart : Set.InjOn lay φ.support)
    (reads : ∀ t t', ∀ s ∈ lay t, ∀ s' ∈ lay t', (Ψ (single s.1 s'.1 1)).trace = if s.1 = s'.1 ∧ S t then 1 else 0) :
    (Ψ (state lay φ)).trace = ∑ t ∈ φ.support with S t, (‖φ t‖ ^ 2 : ℝ) := by
  have pair t (ht : t ∈ φ.support) t' (ht' : t' ∈ φ.support) :
      (Ψ (cell lay t t')).trace = if t = t' ∧ S t then 1 else 0 := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (occurs t ht)
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 (occurs t' ht')
    have same : t = t' ↔ s = s' :=
      ⟨fun e => Option.some.inj (hs.symm.trans (e ▸ hs')), fun e => apart ht ht' (hs.trans (e ▸ hs'.symm))⟩
    rw [cell_some hs hs', apply_ite Ψ, apply_ite trace, reads _ _ s hs s' hs']
    by_cases e : t = t'
    · simp [e, ← same.1 e]
    · have other (h : s.2 = s'.2) : s.1 ≠ s'.1 := fun h' => e (same.2 (Prod.ext h' h))
      simp +contextual [e, other]
  simp only [state_eq lay (subset_refl φ.support), map_sum, map_smul, trace_sum, trace_smul, smul_eq_mul]
  rw [Finset.sum_filter, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_congr rfl fun t' ht' => by rw [pair t ht t' ht']]
  by_cases kept : S t <;> simp [kept, ht, Complex.mul_conj, Complex.normSq_eq_norm_sq]

open Classical in
/-- The weight of the branches with the output `y` is at most Born's, for the circuit on the input at hand. Finitely
many basis states have an amplitude, also if the registers are typed by infinite sets. -/
theorem weight_le_born {Y : Type} {F : InputTrial Y} {R : Trial Y} (hR : R = F.R F.input) {p : Y → Branches}
    (h : F.RunBy p) (y : Y) {T : Finset (List QAct)} (hT : ↑T ⊆ p y) :
    ∃ G : Finset R.T, (∀ t, t ∈ G ↔ R.amp t ≠ 0) ∧
      ∑ l ∈ T, (after ⟨0, 1⟩ l).qs.trace ≤ ∑ t ∈ G with R.out t = y, (‖R.amp t‖ ^ 2 : ℝ) := by
  obtain ⟨n, J, j, body, lay, last, compiles, reads, paths⟩ := hR ▸ exists_body h
  obtain ⟨Φ, bound, acts⟩ := sound compiles
  obtain ⟨Ψ, bound', eq⟩ := exists_bounds (reads y).1
  have both := bound.append bound'
  let start : (Σ _ : Unit, Unit) →₀ ℂ := .single ⟨(), ()⟩ 1
  obtain ⟨φ, occurs, hφ⟩ := acts.image (ψ := start) fun _ _ => rfl
  have amp : ∀ t : Σ _ : Unit, R.T, φ t = R.amp t.2 := fun ⟨_, _⟩ => by simp [hφ, start, Trial.amp]
  let second : (Σ _ : Unit, R.T) ↪ R.T := (Equiv.uniqueSigma fun _ => R.T).toEmbedding
  refine ⟨φ.support.map second, fun t => by simp [second, amp, Equiv.uniqueSigma], ?_⟩
  have apart : Set.InjOn lay φ.support := fun t ht t' ht' same => congrArg (Sigma.mk ())
    (injOn_of_compiles separates_banks compiles (x := ()) (a := ()) rfl (idles := ⟨id⟩)
      (amp t ▸ Finsupp.mem_support_iff.1 ht :) (amp t' ▸ Finsupp.mem_support_iff.1 ht' :) same)
  have first : Φ (single 0 0 1) = state lay φ := by
    rw [← acts.acts start φ (fun _ _ => rfl) hφ]
    simp [state, start, cell_some (s := (0, j)) (s' := (0, j))]
  have weight : (Ψ (state lay φ)).trace = ∑ t ∈ φ.support.map second with R.out t = y, (‖R.amp t‖ ^ 2 : ℝ) := by
    rw [trace_state (S := fun t => R.out t.2 = y) occurs apart fun t t' s hs s' hs' =>
      eq _ ▸ (reads y).2 _ _ s hs s' hs', Finset.filter_map, Finset.sum_map]
    simp only [amp]
    rfl
  have split (l) (hl : l ∈ T) : ∃ l' ∈ Set.image2 (· ++ ·) body (last y), l = fresh 0 n :: l' ++ [QAct.free n] :=
    have ⟨l₁, h₁, l₂, h₂, e⟩ := paths y l (hT hl); ⟨_, ⟨l₁, h₁, l₂, h₂, rfl⟩, by simp [e]⟩
  choose! middle inside e using split
  have pos : (0 : QState n) ≤ single 0 0 1 := ((PosSemidef.one (n := Unit)).mul_mul_conjTranspose_same
    (single 0 () 1)).nonneg.trans_eq (by simp [single_mul_single_same])
  have mono {σ τ : QState n} (h : σ ≤ τ) : σ.trace ≤ τ.trace :=
    sub_nonneg.1 ((PosSemidef.trace_nonneg h).trans_eq (trace_sub τ σ))
  have inj : Set.InjOn middle T := fun l hl l' hl' same => by rw [e l hl, e l' hl', same]
  rw [← weight, ← first, Finset.sum_congr rfl fun l hl => (congrArg (after _ · |>.qs.trace) (e l hl)).trans
    (trace_framed (both.on.2 _ (inside l hl) _)),
      ← Finset.sum_image (f := fun l => (stateAt n (after ⟨n, single 0 0 1⟩ l)).trace) inj,
    ← trace_sum]
  refine mono (le_trans ?_ (both.le _ pos))
  rw [channel_eq both.on.1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 fun l hl => by simpa using inside l hl)
    fun l _ _ => (posSemidef_after (K := ⟨n, _⟩) pos.posSemidef l).nonneg

/-- The same for the law of the output. -/
theorem weight_le_law {Y : Type} {F : InputTrial Y} {μ : PMF Y} (law : (F.R F.input).HasLaw μ) {p : Y → Branches}
    (h : F.RunBy p) (y : Y) {T : Finset (List QAct)} (hT : ↑T ⊆ p y) :
    ∑ l ∈ T, (after ⟨0, 1⟩ l).qs.trace ≤ (μ y).toReal := by
  classical
  obtain ⟨G, support, le⟩ := weight_le_born rfl h y hT
  refine le.trans_eq (congrArg _ ?_)
  rw [law y, tsum_eq_sum (s := G) fun t ht => by simp [not_not.1 (mt (support t).2 ht)],
    ENNReal.toReal_sum fun _ _ => by split <;> simp, Finset.sum_filter]
  exact Finset.sum_congr rfl fun t _ => by simp [apply_ite ENNReal.toReal, eq_comm]

/-- A branch that occurs has an output of nonzero amplitude: a wrong circuit is refused. -/
theorem exists_amplitude {Y : Type} {F : InputTrial Y} {R : Trial Y} (hR : R = F.R F.input) {p : Y → Branches}
    (h : F.RunBy p) {y l} (hl : l ∈ p y) (occurs : (after ⟨0, 1⟩ l).qs.trace ≠ 0) :
    ∃ t, R.out t = y ∧ R.circuit.mat t () ≠ 0 := by
  classical
  by_contra! never
  obtain ⟨G, -, le⟩ := weight_le_born hR h y (T := {l}) (by simpa using hl)
  rw [Finset.sum_singleton,
    Finset.sum_eq_zero fun t ht => by simp [Trial.amp, never t (Finset.mem_filter.1 ht).2]] at le
  have pos := (posSemidef_after (n := (after ⟨0, 1⟩ l).W) (K := ⟨0, 1⟩) PosSemidef.one l).trace_nonneg
  rw [stateAt, traceTo_self] at pos
  exact occurs (le_antisymm (by simpa using le) pos)

/-- A circuit that writes «true» is not run by a branch with the output «false». -/
example {p : Bool → Branches} (h : [fresh 0 1, free 1] ∈ p false) {kept} :
    ¬(Trial.closed ⟨Bool, map fun _ => true, id, kept⟩).RunBy p := by
  intro run
  obtain ⟨t, rfl, amplitude⟩ := exists_amplitude (R := ⟨Bool, map fun _ => true, id, kept⟩) rfl run h (by
    refine (trace_traceTo (Nat.sub_le ..) _).trans_ne ?_
    change ((1 : QState 0).extend 1).trace ≠ 0
    rw [extend_eq_kron, trace_kron]
    simp [QState.basis, trace])
  simp [Staged.map] at amplitude

theorem on_nil : Branches.On {[]} n := ⟨Set.finite_singleton _, by rintro _ rfl _; rfl⟩

theorem channel_nil (σ : QState n) : Branches.channel {[]} σ = σ := by simp [Branches.channel, traceTo_self]

open Quantum in
theorem after_read (σ : QState 1) (b : Bool) :
    QAct.apply ⟨1, σ⟩ (.read 0 b) = ⟨1, single (.ofBool b) (.ofBool b) (σ (.ofBool b) (.ofBool b))⟩ := by
  rw [apply_eq]
  change (⟨1, sandwich (measP 0 b) σ⟩ : QBank) = _
  congr 1
  ext u v
  have two : ∀ u : BitVec 1, u = 0#1 ∨ u = 1#1 := by decide
  rcases two u with rfl | rfl <;> rcases two v with rfl | rfl <;> cases b <;> simp [measP]

/-- The circuit that returns its input bit is run on «false» by taking a qubit, measuring it and giving it back. -/
example : InputTrial.RunBy ⟨Bool, fun x => [x], Trial.pure, false, True⟩
    fun y => {[fresh 0 1, .read 0 y, free 1]} := by
  have on : Branches.On {[]} 1 := on_nil
  have idle (σ : QState 1) : Branches.channel {[]} σ = σ := channel_nil σ
  have stays (s : BitVec 1) {c : BitVec 1 → ℂ} (column : c = Pi.single s 1) :
      Branches.channel {[]} (single s s 1) = vecMulVec c (star c) := by
    ext y y'
    simp [idle, column, vecMulVec_apply, single_apply, Pi.single_apply, ite_and, eq_comm (a := s)]
    split_ifs <;> rfl
  refine ⟨1, Unit, (), 0, 1, .ofBool, {[]}, {[]}, fun t => some (.ofBool t.1, ()), fun y => {[.read 0 y]},
    -- the qubit holds the input
    fun x => ⟨one_pos, fun i => by cases x <;> cases i <;> simp⟩,
    -- no act writes «false»
    ⟨on, ⟨by simp [idle], ?_⟩, fun ⟨_, _⟩ ⟨_, _⟩ _ _ _ => rfl, fun _ _ _ => ⟨Set.toFinite _, fun _ _ => rfl⟩, ?_⟩,
    -- no act carries out the one stage
    .step ⟨on, ⟨by simp [idle], ?_⟩, ?_, fun _ _ _ => ⟨Set.toFinite (α := Unit) _, fun _ _ => rfl⟩, ?_⟩,
    -- the plan is empty; nothing is erased; the input stays, is measured, and the acts are put together
    ⟨[], trivial, subset_rfl⟩, ⟨⟨Unit, ⟨fun _ _ => false, fun _ _ _ => rfl⟩, fun _ => (),
      ⟨fun _ i => .inl ⟨([false], i), ?_⟩, fun _ => .inr fun _ _ _ _ _ _ _ => rfl⟩, ?_⟩, ?_⟩, ?_, ?_⟩
  · rintro _ rfl _ _ _ ⟨⟩ _ -
    exact ⟨(), stays _ (funext fun y => by
      simp [Layout.part, finsum_unique, finsum_eq_if, Pi.single_apply, eq_comm (a := y)])⟩
  · rintro _ _ _ _ _ _ ⟨⟩ ⟨⟩
    simp [idle, finsum_unique]
  · rintro _ rfl _ _ _ ⟨⟩ _ -
    exact ⟨(), stays _ (funext fun y => by
      simp [Layout.part, Trial.pure, Staged.map, finsum_unique, finsum_eq_if, Pi.single_apply, eq_comm (a := y)])⟩
  · rintro ⟨_ | _, _⟩ ⟨_ | _, _⟩ _ ⟨⟩ e <;> first | rfl | cases e
  · rintro _ _ _ _ _ _ ⟨⟩ ⟨⟩
    simp [idle, Trial.pure, finsum_unique]
  · rintro ⟨_ | _, _⟩ _ ⟨⟩ <;> cases i <;> simp [Trial.both]
  · intro Leaves
    suffices leaves : Leaves [] 1 by rintro _ rfl _ rfl; exact ⟨1, 1, .nil, leaves, leaves⟩
    refine fun x _ => ⟨(), funext fun y => ?_, fun _ => rfl⟩
    by_cases BitVec.ofBool x = y <;>
      simp [Layout.part, Trial.pure, Staged.map, finsum_unique, finsum_eq_if, one_apply, eq_comm (a := y), *]
  · rintro ⟨_ | _, _⟩ _ ⟨⟩ (_ | _) <;> simp
  · refine fun y => ⟨⟨⟨Set.finite_singleton _, ?_⟩, ?_⟩, ?_⟩
    · rintro _ rfl σ
      rw [List.foldl_cons, List.foldl_nil, after_read]
    · rintro _ rfl
      exact ⟨⟨[([(0, y)], false)], rfl⟩, fun q hq => ⟨y, by simp [Nat.lt_one_iff.1 hq]⟩⟩
    · rintro _ _ _ ⟨⟩ _ ⟨⟩
      rw [Branches.channel, finsum_mem_singleton, List.foldl_cons, List.foldl_nil, after_read, traceTo_self]
      cases y <;> simp [Trial.pure]
  · rintro _ _ rfl
    exact ⟨[], rfl, [], rfl, _, rfl, rfl⟩

/-- CONSISTENCY of `RunBy`: a run measures each of its qubits, so the output is not written without a measurement. -/
theorem exists_read {Y : Type} {F : InputTrial Y} {p a d acts} (h : F.RunBy p {(n, a, d, acts)}) {y l} (hl : l ∈ p y)
    {q} (hq : q < n) : ∃ b, .read q b ∈ l := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, ⟨_, ⟨⟩, -⟩, -, reads, parts⟩ := h
  obtain ⟨_, -, _, -, l₂, mem, rfl⟩ := parts y l hl
  exact (((reads y).1.2 l₂ mem).2 q hq).imp fun _ inside => by simp [inside]

/-! ## What is erased has not been measured -/

/-- The superposition of two basis states, not normalized. -/
@[expose] noncomputable def superposed (u u' : BitVec n) : QState n :=
  single u u 1 + single u u' 1 + (single u' u 1 + single u' u' 1)

open Classical in
private theorem state_pair {lay : α → Option (BitVec n × J)} {a a' s s'} (ne : a ≠ a') (h : lay a = some s)
    (h' : lay a' = some s') (same : s.2 = s'.2) : state lay (.single a 1 + .single a' 1) = superposed s.1 s'.1 := by
  rw [state_eq lay (G := {a, a'}) (Finsupp.support_add.trans (by simp))]
  simp [Finset.sum_pair ne, ne, ne.symm, cell_some h h, cell_some h h', cell_some h' h, cell_some h' h', same,
    superposed]

open Classical in
/-- CONSISTENCY of `InputTrial.ErasedBy`. Let two inputs lead with certainty to outcomes with the same kept bits. On
their superposition every branch ends below a superposition of two basis states: no branch tells the inputs apart, as
the reset of a qubit that holds different values would. -/
theorem below_superposed {Y : Type} {F : InputTrial Y} {body : Branches} {start : F.X → BitVec n} {j : J} {lay}
    (compiles : Compiles (banks n J) body (fun x => (F.R x).circuit) (fun s => some (start s.1, j)) lay)
    (erased : F.ErasedBy body start lay) {t t' : Σ x, (F.R x).T}
    (ne : start t.1 ≠ start t'.1) (sure : ∀ u, (F.R t.1).amp u = if u = t.2 then 1 else 0)
    (sure' : ∀ u, (F.R t'.1).amp u = if u = t'.2 then 1 else 0) (kept : (F.R t.1).kept t.2 = (F.R t'.1).kept t'.2) :
    ∃ s s', s ≠ s' ∧ ∀ l ∈ body,
      (superposed s s' - stateAt n (after ⟨n, superposed (start t.1) (start t'.1)⟩ l)).PosSemidef := by
  obtain ⟨Φ, bound, acts⟩ := sound compiles
  have other : t.1 ≠ t'.1 := fun e => ne (congrArg start e)
  have column {t : Σ x, (F.R x).T} (sure : ∀ u, (F.R t.1).amp u = if u = t.2 then 1 else 0) (b) :
      blockDiagonal' (fun x => (F.R x).circuit.mat) b ⟨t.1, ()⟩ = if t = b then 1 else 0 := by
    obtain ⟨x, u⟩ := b
    obtain rfl | off := eq_or_ne x t.1
    · simpa [Trial.amp, Sigma.ext_iff, eq_comm] using sure u
    · simp [blockDiagonal'_apply_ne _ _ _ off, Sigma.ext_iff, off.symm]
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (acts.occurs ⟨t.1, ()⟩ t rfl (by simp [column sure]))
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 (acts.occurs ⟨t'.1, ()⟩ t' rfl (by simp [column sure']))
  have same : s.2 = s'.2 := by
    obtain ⟨_, gone, -, only, -⟩ := erased
    refine gone.injective (funext fun k => (only.2 k).elim (fun ⟨p, held⟩ => ?_) (· t t' trivial s hs s' hs'))
    exact (held t s hs).trans ((congrFun kept p).trans (held t' s' hs').symm)
  have final : Φ (superposed (start t.1) (start t'.1)) = superposed s.1 s'.1 := by
    rw [← state_pair (fun e => other (congrArg Sigma.fst e)) hs hs' same,
      ← acts.acts (.single ⟨t.1, ()⟩ 1 + .single ⟨t'.1, ()⟩ 1) _ (fun _ _ => rfl) fun b => ?_,
      state_pair (s := (start t.1, j)) (s' := (start t'.1, j)) (fun e => other (Sigma.mk.inj e).1) rfl rfl rfl]
    rw [Finsupp.sum_add_index' (by simp) (by simp [mul_add])]
    simp [column sure, column sure', Finsupp.single_apply]
  have pos : 0 ≤ superposed (start t.1) (start t'.1) := ((PosSemidef.one (n := Unit)).mul_mul_conjTranspose_same
    (single (start t.1) () 1 + single (start t'.1) () 1)).nonneg.trans_eq
      (by simp [superposed, Matrix.add_mul, Matrix.mul_add, single_mul_single_same, add_add_add_comm])
  refine ⟨s.1, s'.1, fun e => other ?_, fun l hl => le_trans (α := Matrix _ _ ℂ) ?_ (final ▸ bound.le _ pos)⟩
  · exact eq_of_compiles separates_banks compiles
      (a := ⟨t.1, ()⟩) (a' := ⟨t'.1, ()⟩) rfl rfl (fun e => ne (congrArg Prod.fst e))
      ((sure t.2).trans_ne (by simp)) ((sure' t'.2).trans_ne (by simp)) (hs.trans (Prod.ext e same ▸ hs'.symm))
  · rw [channel_eq bound.on.1]
    exact Finset.single_le_sum (fun l _ => (posSemidef_after (K := ⟨n, _⟩) pos.posSemidef l).nonneg)
      (bound.on.1.mem_toFinset.2 hl)

/-- The branch has a weight other than zero on the basis state `u`. -/
@[expose] def MayFollow (l : List QAct) (u : BitVec n) : Prop := ∃ y, Branches.channel {l} (single u u 1) y y ≠ 0

/-- A sum other than zero has a term other than zero. -/
private theorem exists_term {T : Type} {P : T → Prop} {c : T → ℂ} (ne : ∑ᶠ (t) (_ : P t), c t ≠ 0) :
    ∃ t, P t ∧ c t ≠ 0 := by
  by_contra! never
  exact ne (finsum_mem_of_eqOn_zero (s := {t | P t}) never)

private theorem apply_append {g l} {U K : QState n} (h : Apply n g U) (h' : Apply n l K) :
    Apply n (g ++ l) (K * U) := fun σ => by
  rw [List.foldl_append, h, h']
  simp only [QState.conj, conjTranspose_mul, Matrix.mul_assoc]

/-- CONSISTENCY of `QAct.Twins`. Each of the two branches applies its operator. -/
theorem apply_of_twins {l l'} {K K' : QState n} (h : Twins n l K l' K') : Apply n l K ∧ Apply n l' K' := by
  induction h with
  | nil => exact ⟨fun _ => by simp [QState.conj], fun _ => by simp [QState.conj]⟩
  | common _ applies _ ih => exact ⟨apply_append applies ih.1, apply_append applies ih.2⟩
  | apart clear clear' _ ih => exact ⟨apply_append clear.1 ih.1, apply_append clear'.1 ih.2⟩

/-- The product of the operators of the gates and measurements. -/
@[expose] noncomputable def gateProduct (n : ℕ) : List QAct → QState n
  | .gate g qs :: l => gateProduct n l * Quantum.onWires g.mat qs n
  | .read q b :: l => gateProduct n l * if q < n then Quantum.measP q b else 1
  | _ => 1

/-- No qubit is taken or given back. -/
abbrev InPlace (l : List QAct) : Prop := ∀ a ∈ l, (∃ g qs, a = gate g qs) ∨ ∃ q b, a = read q b

private theorem InPlace.product_append {g} (h : InPlace g) (l) :
    gateProduct n (g ++ l) = gateProduct n l * gateProduct n g := by
  induction g with
  | nil => simp [gateProduct]
  | cons a g ih =>
    obtain ⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, rest⟩ := List.forall_mem_cons.1 h <;>
      simp [gateProduct, ih rest, Matrix.mul_assoc]

private theorem InPlace.apply {l} (h : InPlace l) : Apply n l (gateProduct n l) := by
  induction l with
  | nil => exact fun _ => by simp [QState.conj, gateProduct]
  | cons a l ih =>
    obtain ⟨⟨g, qs, rfl⟩ | ⟨q, b, rfl⟩, rest⟩ := List.forall_mem_cons.1 h
    · exact apply_append (g := [_]) (fun σ => apply_eq n σ (gate g qs)) (ih rest)
    · refine apply_append (g := [_]) (fun σ => (apply_eq n σ (.read q b)).trans ?_) (ih rest)
      by_cases q < n <;> simp [lin, width, QState.conj, *]

private theorem conj_eq {l} {U V : QState n} (h : Apply n l U) (h' : Apply n l V) (σ : QState n) :
    U * σ * Uᴴ = V * σ * Vᴴ := by
  simpa only [stateAt, traceTo_self, QState.conj] using congrArg (stateAt n) ((h σ).symm.trans (h' σ))

/-- Measurements and resets have one operator of zeros and ones. -/
private theorem eq_product {l} {U : QState n} (h : Clear n l U) (inPlace : InPlace l) : U = gateProduct n l := by
  have nonneg (u v) : 0 ≤ gateProduct n l u v := by
    have plain : ∀ a ∈ l, ∃ q, (∃ b, a = .read q b) ∨ a = gate .x fun _ => q := by
      obtain ⟨groups, rfl⟩ := h.2.1
      simp only [group, List.mem_flatMap, List.mem_append, List.mem_map]
      rintro _ ⟨_, -, ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩⟩
      exacts [⟨_, .inl ⟨_, rfl⟩⟩, ⟨_, .inr rfl⟩]
    clear inPlace h
    induction l generalizing u v with
    | nil => simp only [gateProduct, one_apply]; split_ifs <;> simp
    | cons a l ih =>
      obtain ⟨⟨q, ⟨b, rfl⟩ | rfl⟩, rest⟩ := List.forall_mem_cons.1 plain
      all_goals
        refine Finset.sum_nonneg fun _ _ => mul_nonneg (ih _ _ rest) ?_
        simp only [Quantum.measP, Quantum.onWires, onQubits, Gate.mat, classicalU]
        split <;> simp only [diagonal_apply, one_apply, of_apply] <;> split_ifs <;> simp
  ext u v
  have square : U u v * star (U u v) = gateProduct n l u v * star (gateProduct n l u v) := by
    simpa [mul_apply, single_apply, ite_and] using congrFun₂ (conj_eq h.1 inPlace.apply (single v v 1)) u u
  have nonneg' : 0 ≤ U u v := by obtain e | e := h.2.2 u v <;> simp [e]
  rw [(IsSelfAdjoint.of_nonneg nonneg').star_eq, (IsSelfAdjoint.of_nonneg (nonneg u v)).star_eq] at square
  obtain same | opposite := mul_self_eq_mul_self_iff.1 square
  · exact same
  · exact (nonneg'.antisymm (opposite ▸ neg_nonpos.2 (nonneg u v))).symm.trans
      ((nonneg u v).antisymm (neg_nonneg.1 (opposite ▸ nonneg')))

/-- CONSISTENCY of `QAct.Twins`. The relative phase of two branches is that of their gates. -/
theorem cross_of_twins {l l'} {K K' : QState n} (h : Twins n l K l' K') (inPlace : InPlace l) (inPlace' : InPlace l')
    (σ : QState n) : K * σ * K'ᴴ = gateProduct n l * σ * (gateProduct n l')ᴴ := by
  induction h generalizing σ with
  | nil => rfl
  | common _ applies _ ih =>
    obtain ⟨front, back⟩ := List.forall_mem_append.1 inPlace
    have step := ih back (List.forall_mem_append.1 inPlace').2
    simp only [InPlace.product_append front, conjTranspose_mul, Matrix.mul_assoc] at step ⊢
    simp only [← Matrix.mul_assoc _ σ, ← Matrix.mul_assoc (_ * σ), conj_eq applies (InPlace.apply front), step]
  | apart clear clear' _ ih =>
    obtain ⟨front, back⟩ := List.forall_mem_append.1 inPlace
    obtain ⟨front', back'⟩ := List.forall_mem_append.1 inPlace'
    have step := ih back back'
    simp only [InPlace.product_append front, InPlace.product_append front', eq_product clear front,
      eq_product clear' front', conjTranspose_mul, Matrix.mul_assoc] at step ⊢
    simp only [← Matrix.mul_assoc _ σ, ← Matrix.mul_assoc (_ * σ), step]

/-- CONSISTENCY of `InputTrial.ErasedBy`. A branch that occurs leaves the part of the final state for its outcomes. -/
private theorem exists_part {Y : Type} {F : InputTrial Y} {body : Branches} {start : F.X → BitVec n}
    {lay : Layout (BitVec n × J) _} (erased : F.ErasedBy body start lay) :
    ∃ (κ : Type) (gone : J ↪ (κ → Bool)) (place : ℕ → κ), F.Erased (·.1.getLsbD) (gone ·.2) lay ∧ ∀ l ∈ body, ∀ x,
      let left := Branches.channel {l} (single (start x) (start x) 1)
      let part := lay.part x ((F.R x).circuit.mat · ())
      left ≠ 0 → ∃ j, left = vecMulVec (part j) (star (part j)) ∧
        ∀ k, gone j (place k) = (l.filterMap outcome).getD k false := by
  obtain ⟨_, gone, place, only, branches⟩ := erased
  refine ⟨_, gone, place, only, fun l hl x => ?_⟩
  intro left part occurs
  obtain ⟨K, _, twins, leaves, -⟩ := branches l hl l hl
  have column : left = vecMulVec (K · (start x)) (star (K · (start x))) := by
    simp only [left, Branches.channel, finsum_mem_singleton]
    rw [(apply_of_twins twins).1, traceTo_self]
    ext
    simp [QState.conj, mul_apply, single_apply, ite_and, vecMulVec_apply]
  obtain ⟨j, same, told⟩ := leaves x fun zero => occurs (by rw [column, zero, zero_vecMulVec])
  exact ⟨j, column.trans (congrArg (fun v => vecMulVec v (star v)) same), told⟩

/-- CONSISTENCY of `InputTrial.ErasedBy`. The weight of a branch on a basis state is the Born weight of a state of the
circuit: a reset of a value that is known does not stand for a coin or for a last rotation. -/
theorem weight_eq_born {Y : Type} {F : InputTrial Y} {body : Branches} {start : F.X → BitVec n}
    {lay : Layout (BitVec n × J) _} (erased : F.ErasedBy body start lay)
    (apart : ∀ t t' s, lay t = some s → lay t' = some s → t = t')
    {l} (hl : l ∈ body) {x y} (occurs : Branches.channel {l} (single (start x) (start x) 1) y y ≠ 0) :
    ∃ t, Branches.channel {l} (single (start x) (start x) 1) y y = (F.R x).amp t * star ((F.R x).amp t) := by
  obtain ⟨_, _, _, -, branches⟩ := exists_part erased
  obtain ⟨j, part, -⟩ := branches l hl x fun zero => occurs (congrFun₂ zero y y)
  obtain ⟨t, lies, -⟩ := exists_term (left_ne_zero_of_mul ((congrFun₂ part y y).symm.trans_ne occurs))
  have only : ∑ᶠ (u) (_ : lay ⟨x, u⟩ = some (y, j)), (F.R x).circuit.mat u () = (F.R x).amp t := by
    classical
    rw [finsum_eq_single _ t fun u ne => ?_, finsum_eq_if, ite_eq_left lies, Trial.amp]
    rw [finsum_eq_if, ite_eq_right fun also => ne (eq_of_heq (Sigma.mk.inj (apart _ _ _ also lies)).2)]
  exact ⟨t, (congrFun₂ part y y).trans (congrArg (fun c => c * star c) only)⟩

/-- CONSISTENCY of `InputTrial.ErasedBy`. A measurement, also one in a reset, finds a kept bit, the same one for all
inputs and branches, or a constant. -/
theorem outcome_kept {Y : Type} {F : InputTrial Y} {body : Branches} {start : F.X → BitVec n}
    {lay : Layout (BitVec n × J) _} (erased : F.ErasedBy body start lay) (k : ℕ) :
    let found (l : List QAct) := (l.filterMap outcome).getD k false
    (∃ p, ∀ x, ∀ l ∈ body, MayFollow l (start x) → ∃ t, (F.R x).amp t ≠ 0 ∧ found l = (F.R x).kept t p) ∨
      ∀ x x', ∀ l ∈ body, ∀ l' ∈ body, MayFollow l (start x) → MayFollow l' (start x') → found l = found l' := by
  obtain ⟨_, gone, place, only, branches⟩ := exists_part erased
  have fits {l} (hl : l ∈ body) {x} : MayFollow l (start x) → ∃ t, (F.R x).amp t ≠ 0 ∧ ∃ s, lay ⟨x, t⟩ = some s ∧
      gone s.2 (place k) = (l.filterMap outcome).getD k false := fun ⟨y, occurs⟩ => by
    obtain ⟨j, part, told⟩ := branches l hl x fun zero => occurs (congrFun₂ zero y y)
    obtain ⟨t, lies, amplitude⟩ := exists_term (left_ne_zero_of_mul ((congrFun₂ part y y).symm.trans_ne occurs))
    exact ⟨t, amplitude, _, lies, told k⟩
  refine (only.2 (place k)).imp (.imp fun p held x l hl occurs => ?_)
    fun const x x' l hl l' hl' occurs occurs' => ?_
  all_goals obtain ⟨t, amplitude, s, lies, told⟩ := fits hl occurs
  · exact ⟨t, amplitude, told.symm.trans (held _ _ lies)⟩
  · obtain ⟨t', -, s', lies', told'⟩ := fits hl' occurs'
    exact told.symm.trans ((const _ _ trivial _ lies _ lies').trans told')

/-- The circuit keeps two bits of its input; their sum modulo two is not erased by a reset. -/
example {body : Branches} {start : Bool × Bool → BitVec n} {lay : Layout (BitVec n × J) fun _ => Unit} {bits x₀}
    (reset : ∀ x, ∃ l ∈ body, MayFollow l (start x) ∧ (l.filterMap outcome).getD 0 false = (x.1 ^^ x.2)) :
    ¬InputTrial.ErasedBy ⟨_, bits, fun x => ⟨_, map id, id, fun _ p => bif p.1.isEmpty then x.1 else x.2⟩, x₀, True⟩
      body start lay := fun erased => by
  obtain ⟨p, held⟩ | same := outcome_kept erased 0
  · obtain ⟨l, mem, occurs, found⟩ := reset (true, true)
    obtain ⟨_, -, kept⟩ := held _ l mem occurs
    exact Bool.noConfusion (found.symm.trans (kept.trans (Bool.cond_self ..)))
  · obtain ⟨l, mem, occurs, found⟩ := reset (false, false)
    obtain ⟨l', mem', occurs', found'⟩ := reset (false, true)
    exact Bool.noConfusion (found.symm.trans ((same _ _ l mem l' mem' occurs occurs').trans found'))

/-- A circuit without input that keeps nothing: no measurement has two outcomes, so a reset stands neither for an
erasure nor for a last step on a register. -/
example {Y T : Type} {C : Staged Unit T} {out : T → Y} {body : Branches} {start : Unit → BitVec n}
    {lay : Layout (BitVec n × J) fun _ => T} (erased : (Trial.born C out).closed.ErasedBy body start lay) {k l l'}
    (hl : l ∈ body) (hl' : l' ∈ body) (occurs : MayFollow l (start ())) (occurs' : MayFollow l' (start ())) :
    (l.filterMap outcome).getD k false = (l'.filterMap outcome).getD k false := by
  obtain ⟨_, held⟩ | same := outcome_kept erased k
  · obtain ⟨_, -, zero⟩ := held () l hl occurs
    obtain ⟨_, -, zero'⟩ := held () l' hl' occurs'
    exact zero.trans zero'.symm
  · exact same () () l hl l' hl' occurs occurs'

open Quantum in
/-- A qubit is copied to a new one, which is given back: the copy is lost, and no operator `U` is applied. -/
example {U} : ¬Apply 1 [fresh 1 1, gate .cnot Fin.val, free 1] U := fun applies => by
  let copy (u : BitVec 1) : BitVec 2 := if u = 0 then 0 else 3
  have conj {m k} (K : Matrix (BitVec m) (BitVec k) ℂ) (u u' v v') :
      (K * single u u' (1 : ℂ) * Kᴴ :) v v' = K v u * star (K v' u') := by simp [mul_apply, single_apply, ite_and]
  have copied (u u' : BitVec 1) : after ⟨1, single u u' 1⟩ [fresh 1 1, gate .cnot Fin.val, free 1] =
      ⟨1, QState.traceTo 1 (single (copy u) (copy u') 1)⟩ := by
    have moved : Gate.cnot.mat * extendK 1 1 = funMatrix copy := by
      rw [extendK]
      exact (funMatrix_mul ..).trans (congrArg funMatrix (by decide))
    have image : funMatrix copy * single u u' (1 : ℂ) * (funMatrix copy)ᴴ = single (copy u) (copy u') 1 := by
      ext v v'
      by_cases v = copy u <;> by_cases v' = copy u' <;> simp [funMatrix_apply, eq_comm, *]
    simp only [after, List.foldl_cons, apply_eq _ _ (fresh ..), apply_eq _ _ (gate ..), ← image, ← moved, lin, width,
      onWires_val, sandwich_apply, conjTranspose_mul, Matrix.mul_assoc]
    rfl
  have traced (u u' : BitVec 1) : QState.traceTo 1 (single (copy u) (copy u') 1) u u' = if u = u' then 1 else 0 := by
    simp only [QState.traceTo, single_apply, Nat.reduceLeDiff, dite_true, of_apply, Finset.sum_boole]
    norm_cast
    revert u u'
    decide
  have entry (u u' : BitVec 1) : U u u * star (U u' u') = if u = u' then 1 else 0 := by
    simpa only [stateAt, traceTo_self, QState.conj, conj, traced] using
      congrArg (stateAt 1 · u u') ((applies _).symm.trans (copied u u'))
  obtain zero | one := mul_eq_zero.1 ((entry 0 1).trans (ite_eq_right (by decide)))
  · exact zero_ne_one ((zero_mul _).symm.trans (zero ▸ entry 0 0))
  · exact zero_ne_one ((mul_zero _).symm.trans (one ▸ entry 1 1))

/-! ## A plan leaves no choice -/

/-- The act up to its outcome; flips are left out. -/
@[expose] def withoutOutcome : QAct → Option QAct
  | .read q _ => some (.read q false)
  | .gate .x _ => none
  | a => some a

open Classical in
/-- Branches of one plan differ in the outcomes only, and a qubit is flipped once more for each further reading of a one
on this qubit. -/
theorem rigid_of_planned {plan l l'} (h : l ∈ Branches.planned plan) (h' : l' ∈ Branches.planned plan) :
    l.filterMap withoutOutcome = l'.filterMap withoutOutcome ∧ ∀ q,
      l.count (gate .x fun _ => q) + l'.count (read q true) =
        l'.count (gate .x fun _ => q) + l.count (read q true) := by
  have reset {qs l} (h : l ∈ Branches.reset qs) : l.filterMap withoutOutcome = qs.map (read · false) ∧
      ∀ q, l.count (gate .x fun _ => q) = l.count (read q true) := by
    obtain ⟨found, rfl, rfl⟩ := h
    refine ⟨by simp [List.filterMap_map, Function.comp_def, withoutOutcome], fun q => ?_⟩
    induction found with
    | nil => rfl
    | cons x found ih =>
      obtain ⟨p, _ | _⟩ := x <;> simp [List.count_cons, funext_iff] at ih ⊢ <;> omega
  induction plan generalizing l l' with
  | nil => exact h ▸ h' ▸ ⟨rfl, fun _ => rfl⟩
  | cons step plan ih =>
    obtain ⟨s, hs, r, hr, rfl⟩ := h
    obtain ⟨s', hs', r', hr', rfl⟩ := h'
    obtain ⟨shapes, flips⟩ := ih hr hr'
    have first : s.filterMap withoutOutcome = s'.filterMap withoutOutcome ∧ ∀ q,
        s.count (gate .x fun _ => q) + s'.count (read q true) =
          s'.count (gate .x fun _ => q) + s.count (read q true) := by
      cases step with
      | inl => exact hs ▸ hs' ▸ ⟨rfl, fun _ => rfl⟩
      | inr => exact ⟨(reset hs).1.trans (reset hs').1.symm, fun q => by rw [(reset hs).2, (reset hs').2, add_comm]⟩
    refine ⟨by rw [List.filterMap_append, List.filterMap_append, first.1, shapes], fun q => ?_⟩
    have here := first.2 q
    have later := flips q
    simp only [List.count_append]
    omega

/-- CONSISTENCY of `RunBy` with one plan. Branches of two runs, on whatever inputs, carry out their circuits by the same
acts, up to outcomes and flips. -/
theorem same_acts_of_plan {Y Y' : Type} {F : InputTrial Y} {F' : InputTrial Y'} {p p' plan y y' l l'}
    (h : F.RunBy p {plan}) (h' : F'.RunBy p' {plan}) (hl : l ∈ p y) (hl' : l' ∈ p' y') :
    ∃ body ∈ Branches.planned plan.2.2.2, ∃ body' ∈ Branches.planned plan.2.2.2, body <:+: l ∧ body' <:+: l' ∧
      body.filterMap withoutOutcome = body'.filterMap withoutOutcome := by
  have middle {Y} {F : InputTrial Y} {p y l} (h : F.RunBy p {plan}) (hl : l ∈ p y) :
      ∃ body ∈ Branches.planned plan.2.2.2, body <:+: l := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, ⟨_, rfl, planned⟩, -, -, parts⟩ := h
    obtain ⟨_, -, body, mem, _, -, rfl⟩ := parts y l hl
    exact ⟨body, planned mem, _, _, (List.append_assoc ..).symm⟩
  obtain ⟨body, planned, inside⟩ := middle h hl
  obtain ⟨body', planned', inside'⟩ := middle h' hl'
  exact ⟨body, planned, body', planned', inside, inside', (rigid_of_planned planned planned').1⟩

/-- CONSISTENCY of `Book`. Two runs of circuits of one kind with the same contents of the input register follow one
plan. -/
theorem exists_plan_of_book {Y Y' : Type} {F : InputTrial Y} {F' : InputTrial Y'} {p p'} {book : Book} {kind}
    (input : Set.range F.bits ≠ {[]}) (same : Set.range F.bits = Set.range F'.bits)
    (h : F.RunBy p (F.lookUp (book.1 kind))) (h' : F'.RunBy p' (F'.lookUp (book.1 kind))) :
    ∃ plan, F.RunBy p {plan} ∧ F'.RunBy p' {plan} := by
  have one {Y} {F : InputTrial Y} {p plans} (h : F.RunBy p plans) : ∃ plan ∈ plans, F.RunBy p {plan} :=
    have ⟨n, J, j, a, d, start, write, body, lay, last, placed, written, compiles, ⟨acts, mem, planned⟩, rest⟩ := h
    ⟨_, mem, n, J, j, a, d, start, write, body, lay, last, placed, written, compiles, ⟨acts, rfl, planned⟩, rest⟩
  obtain ⟨plan, listed, run⟩ := one h
  obtain ⟨plan', listed', run'⟩ := one h'
  obtain rfl := book.2 kind _ (listed.resolve_left input) (same ▸ listed'.resolve_left (same ▸ input))
  exact ⟨plan, run, run'⟩

/-- CONSISTENCY of `RunBy` with one plan. The number of qubits and the place of the input are not chosen in the run:
whatever is written leads to the state in which the qubits that the plan names hold the input. -/
theorem written_of_plan {Y : Type} {F : InputTrial Y} {p a d acts} (h : F.RunBy p {(n, a, d, acts)}) :
    ∃ (J : Type) (j : J) (s : BitVec n) (write : Branches), HoldsOnly a d (F.bits F.input) s ∧
      (banks n J).applies write (fun _ : Unit => (1 : Matrix Unit Unit ℂ)) (fun _ => some (0, j))
        (fun _ => some (s, j)) ∧ ∀ y, ∀ l ∈ p y, ∃ l₀ ∈ write, .fresh 0 n :: l₀ <+: l := by
  obtain ⟨_, J, j, _, _, _, write, _, _, _, holds, written, -, ⟨_, ⟨⟩, -⟩, -, -, parts⟩ := h
  refine ⟨J, j, _, write, holds _, written, fun y l hl => ?_⟩
  obtain ⟨l₀, mem, _, -, _, -, rfl⟩ := parts y l hl
  exact ⟨l₀, mem, by simp⟩

/-- No flag stands beside the input: its place and its bits determine the state at the start. -/
theorem eq_of_holdsOnly {a d l} {s s' : BitVec n} (h : HoldsOnly a d l s) (h' : HoldsOnly a d l s') : s = s' :=
  BitVec.eq_of_getLsbD_eq fun i _ => Bool.eq_iff_iff.2 ((h.2 i).trans (h'.2 i).symm)

/-- To read the input and to flip another qubit or not, as the outcome says, is no plan. -/
example (plan) : ¬{[read 0 false], [read 0 true, gate .x fun _ => 1]} ⊆ Branches.planned plan := fun h => by
  simpa using (rigid_of_planned (h (.inl rfl)) (h (.inr rfl))).2 1

/-- To load a bit of the input on a spare qubit and to unload it, on one input and not on another, is not one plan. -/
example (plan) (other : {[]} ⊆ Branches.planned plan) :
    ¬{[gate .x fun _ => 1, gate .x fun _ => 1]} ⊆ Branches.planned plan := fun h => by
  simpa using (rigid_of_planned (h rfl) (other rfl)).2 1

/-- A circuit with an input has no free plan: its register is never empty. -/
example {P X Y : Type} [Enc P] [Enc X] (p : P) (R : X → Trial Y) (x : X) (book) :
    (InputTrial.of p R x).lookUp book = book (.range (InputTrial.of p R x).bits) :=
  Set.ext fun _ => or_iff_right fun empty => List.cons_ne_nil _ _ (empty.subset ⟨x, rfl⟩)

end QL.Consistency
