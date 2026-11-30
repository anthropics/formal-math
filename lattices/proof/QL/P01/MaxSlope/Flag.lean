/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Flags
public import QL.Tactic.Small

/-! # Weighted flags and their scalar product (Definition 25.7)

The space `U_ℂ` is `ℂ^δ`. A basis is given by the invertible matrix whose columns are its vectors. -/

public section

namespace QL

open Matrix Module Finset Submodule

variable {δ : ℕ}

/-! ## Bases as invertible matrices -/

section Basis

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {B : GL ι F} {s : Set ι} {u : ι → F}

theorem linearIndependent_basisVec (B : GL ι F) : LinearIndependent F (basisVec B) :=
  linearIndependent_cols_iff_isUnit.2 B.isUnit

theorem inv_mulVec_basisVec (B : GL ι F) (a : ι) : (B⁻¹).1 *ᵥ basisVec B a = Pi.single a 1 := by
  rw [basisVec, ← mulVec_single_one, mulVec_mulVec, B.inv_mul, one_mulVec]

/-- The numbers `(B⁻¹ u)_a` are the coordinates of `u` in the basis `B`. -/
theorem sum_smul_basisVec (B : GL ι F) (u : ι → F) : ∑ a, ((B⁻¹).1 *ᵥ u) a • basisVec B a = u := by
  conv_rhs => rw [← one_mulVec u, ← B.mul_inv, ← mulVec_mulVec, mulVec_eq_sum]
  simp only [op_smul_eq_smul]
  rfl

theorem mem_of_basisVec_mem {N : Submodule F (ι → F)} (h : ∀ a, ((B⁻¹).1 *ᵥ u) a ≠ 0 → basisVec B a ∈ N) : u ∈ N := by
  rw [← sum_smul_basisVec B u]
  refine sum_mem fun a _ => ?_
  by_cases ha : ((B⁻¹).1 *ᵥ u) a = 0
  · rw [ha, zero_smul]
    exact zero_mem _
  · exact smul_mem _ _ (h a ha)

theorem mem_span_basisVec_iff : u ∈ span F (basisVec B '' s) ↔ ∀ a ∉ s, ((B⁻¹).1 *ᵥ u) a = 0 := by
  constructor
  · intro hu a ha
    refine (span_le (p := LinearMap.ker (.proj a ∘ₗ (B⁻¹).1.mulVecLin))).2 ?_ hu
    rintro _ ⟨b, hb, rfl⟩
    exact (congrFun (inv_mulVec_basisVec B b) a).trans (Pi.single_eq_of_ne (ne_of_mem_of_not_mem hb ha).symm _)
  · exact fun h => mem_of_basisVec_mem fun a ha => subset_span ⟨a, by_contra fun hs => ha (h a hs), rfl⟩

theorem basisVec_mem_span_iff {a : ι} : basisVec B a ∈ span F (basisVec B '' s) ↔ a ∈ s := by
  rw [mem_span_basisVec_iff, inv_mulVec_basisVec]
  simp [Pi.single_apply, not_imp_not]

theorem span_basisVec_univ (B : GL ι F) : span F (basisVec B '' .univ) = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_span_basisVec_iff.2 (by simp)

theorem span_basisVec_inf (B : GL ι F) (s t : Set ι) :
    span F (basisVec B '' s) ⊓ span F (basisVec B '' t) = span F (basisVec B '' (s ∩ t)) := by
  ext v
  simp only [Submodule.mem_inf, mem_span_basisVec_iff, Set.mem_inter_iff, not_and_or, or_imp, forall_and]

theorem finrank_span_basisVec (B : GL ι F) (p : ι → Prop) [DecidablePred p] :
    finrank F (span F (basisVec B '' {a | p a})) = #{a | p a} := by
  rw [Set.image_eq_range, ← Fintype.card_subtype]
  exact finrank_span_eq_card ((linearIndependent_basisVec B).comp _ Subtype.val_injective)

theorem finrank_span_basisVec_lt (B : GL (Fin δ) F) {g : ℕ} (hg : g ≤ δ) :
    finrank F (span F (basisVec B '' {a | a.1 < g})) = g := by
  rw [finrank_span_basisVec, Fin.card_filter_val_lt, min_eq_right hg]

/-- A linearly independent spanning set is the set of vectors of a basis. -/
theorem exists_range_basisVec {s : Set (ι → F)} (indep : LinearIndepOn F id s) (spans : ⊤ ≤ span F s) :
    ∃ B : GL ι F, Set.range (basisVec B) = s := by
  let b := Basis.mk indep (by simpa using spans)
  let c := b.reindex (b.indexEquiv (Pi.basisFun F ι))
  obtain ⟨B, hB⟩ := (linearIndependent_cols_iff_isUnit (A := (of c)ᵀ)).1 c.linearIndependent
  have e : basisVec B = c := congrArg Matrix.col hB
  exact ⟨B, by simp [e, c, b]⟩

/-- The basis `B` with its vectors in another order: `e'_a = e_(σ a)`. -/
@[expose] def permBasis (B : GL ι F) (σ : Equiv.Perm ι) : GL ι F :=
  ⟨B.1.submatrix id σ, (B⁻¹).1.submatrix σ id,
    by rw [← submatrix_mul _ _ _ _ _ σ.bijective, Units.mul_inv, submatrix_id_id],
    by rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, Units.inv_mul, submatrix_one_equiv]⟩

end Basis

/-! ## Weighted flags -/

namespace WFlag

variable (ξ ρ : WFlag δ)

/-- The basis `B` is compatible with `ξ` and ordered so that `x_B(ξ) = ξ⁺`: its first `g_k` vectors span `X_k`. -/
@[expose] def Sorted (B : GL (Fin δ) ℂ) : Prop := ∀ k, ξ.X k = span ℂ (basisVec B '' {a | a.1 < ξ.dim k})

theorem monotone_X : Monotone ξ.X := monotone_nat_of_le_succ fun k => by
  by_cases h : k < ξ.len
  · exact (ξ.X_lt k h).le
  · rw [ξ.X_top (k + 1) (by omega)]
    exact le_top

theorem X_min_len (k : ℕ) : ξ.X (min k ξ.len) = ξ.X k := by
  rcases le_total k ξ.len with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, ξ.X_top _ h, ξ.X_top _ le_rfl]

theorem x_anti : StrictAntiOn ξ.x (Set.Icc 1 ξ.len) := by
  intro j hj k hk h
  induction k, h using Nat.le_induction with
  | base => exact ξ.x_lt j hj.1 hk.2
  | succ k h ih => exact (ξ.x_lt k (by grind) hk.2).trans (ih (by grind))

theorem monotone_dim : Monotone ξ.dim := fun _ _ h => finrank_mono (ξ.monotone_X h)

@[simp] theorem dim_zero : ξ.dim 0 = 0 := by simp [dim, ξ.X_zero]

@[simp] theorem dim_len : ξ.dim ξ.len = δ := by rw [dim, ξ.X_top _ le_rfl, finrank_top, finrank_fin_fun]

theorem dim_le (k : ℕ) : ξ.dim k ≤ δ := (finrank_le _).trans_eq (finrank_fin_fun ℂ)

variable {ξ ρ} {B : GL (Fin δ) ℂ} {j k g : ℕ} {a : Fin δ}

theorem x_le_iff (hj : j ∈ Icc 1 ξ.len) (hk : k ∈ Icc 1 ξ.len) : ξ.x j ≤ ξ.x k ↔ k ≤ j :=
  ξ.x_anti.le_iff_ge (by simpa using hj) (by simpa using hk)

theorem dim_lt_succ (h : k < ξ.len) : ξ.dim k < ξ.dim (k + 1) := finrank_lt_finrank_of_lt (ξ.X_lt k h)

theorem dim_pred_lt (h : k ∈ Icc 1 ξ.len) : ξ.dim (k - 1) < ξ.dim k := by
  simpa [Nat.sub_add_cancel (mem_Icc.1 h).1] using dim_lt_succ (ξ := ξ) (k := k - 1) (by grind)

/-- The first index at which a monotone property holds. -/
private theorem sInf_le_iff {p : ℕ → Prop} (hp : Monotone p) {n : ℕ} (hn : p n) : sInf {k | p k} ≤ k ↔ p k :=
  ⟨fun h => hp h (Nat.sInf_mem (s := {k | p k}) ⟨n, hn⟩), fun h => Nat.sInf_le h⟩

theorem block_le_iff (hg : g < δ) : ξ.block g ≤ k ↔ g < ξ.dim k :=
  sInf_le_iff (fun _ _ h hg => hg.trans_le (ξ.monotone_dim h)) (hg.trans_eq ξ.dim_len.symm)

theorem block_mem (hg : g < δ) : ξ.block g ∈ Icc 1 ξ.len := by
  have pos : ¬ξ.block g ≤ 0 := by simp [block_le_iff hg]
  exact mem_Icc.2 ⟨by omega, by simp [block_le_iff hg, hg]⟩

theorem lt_dim_block (hg : g < δ) : g < ξ.dim (ξ.block g) := (block_le_iff hg).1 le_rfl

theorem dim_pred_block_le (hg : g < δ) : ξ.dim (ξ.block g - 1) ≤ g := by
  have := mem_Icc.1 (ξ.block_mem hg)
  rw [← not_lt, ← block_le_iff hg]
  omega

theorem block_eq (h : ξ.dim (k - 1) ≤ g) (h' : g < ξ.dim k) : ξ.block g = k := by
  have hg := h'.trans_le (ξ.dim_le k)
  rw [← not_lt, ← block_le_iff hg] at h
  rw [← block_le_iff hg] at h'
  omega

/-- PAPER. Definition 25.7, first item: `ξ⁺` has the coordinate `x_k` at the `g_k - g_(k-1)` indices from `g_(k-1)` to
`g_k - 1`. -/
theorem plus_eq (h : ξ.dim (k - 1) ≤ a) (h' : a < ξ.dim k) : ξ.plus a = ξ.x k := congrArg _ (block_eq h h')

theorem lt_dim_iff (hk : k ∈ Icc 1 ξ.len) : a.1 < ξ.dim k ↔ ξ.x k ≤ ξ.plus a :=
  (block_le_iff a.2).symm.trans (x_le_iff hk (block_mem a.2)).symm

/-- PAPER. Definition 25.7, first item: `ξ⁺` is nonincreasing. -/
theorem antitone_plus (ξ : WFlag δ) : Antitone ξ.plus := fun _ b h =>
  (lt_dim_iff (block_mem b.2)).1 (lt_of_le_of_lt h (lt_dim_block b.2))

variable (ξ) in
/-- The index `j < ℓ` with `g_j ≤ a < g_(j+1)`. -/
@[expose] noncomputable def level (a : Fin δ) : Fin ξ.len := ⟨ξ.block a - 1, by grind [block_mem (ξ := ξ) a.2]⟩

theorem level_succ (a : Fin δ) : ξ.level a + 1 = ξ.block a := Nat.sub_add_cancel (mem_Icc.1 (block_mem a.2)).1

theorem level_lt_iff : ξ.level a < k ↔ a.1 < ξ.dim k := by
  rw [← block_le_iff a.2, ← level_succ, Nat.succ_le_iff]

theorem level_eq_iff {j : Fin ξ.len} : ξ.level a = j ↔ ξ.dim j ≤ a ∧ a < ξ.dim (j + 1) := by
  rw [← not_lt, ← level_lt_iff, ← level_lt_iff, Fin.ext_iff]
  omega

theorem plus_eq_level (a : Fin δ) : ξ.plus a = ξ.x (ξ.level a + 1) := congrArg _ (level_succ a).symm

theorem strictAnti_x_succ (ξ : WFlag δ) : StrictAnti fun j : Fin ξ.len => ξ.x (j + 1) :=
  fun i j h => ξ.x_anti ⟨by omega, i.2⟩ ⟨by omega, j.2⟩ (Nat.succ_lt_succ h)

theorem index_le_iff : ξ.index B a ≤ k ↔ basisVec B a ∈ ξ.X k :=
  sInf_le_iff (p := fun k => basisVec B a ∈ ξ.X k) (fun _ _ h hv => ξ.monotone_X h hv) (n := ξ.len)
    (by simp [ξ.X_top])

/-- PAPER. Definition 25.7, second item: `x_B(ξ)` has the coordinate `x_k` at the indices `a` with
`e_a ∈ X_k ∖ X_(k-1)`. -/
theorem coord_eq_x (h : basisVec B a ∉ ξ.X (k - 1)) (h' : basisVec B a ∈ ξ.X k) : ξ.coord B a = ξ.x k := by
  rw [← index_le_iff] at h h'
  exact congrArg ξ.x (by omega)

theorem index_mem (ξ : WFlag δ) (B : GL (Fin δ) ℂ) (a : Fin δ) : ξ.index B a ∈ Icc 1 ξ.len := by
  have pos : ¬ξ.index B a ≤ 0 := by
    rw [index_le_iff, ξ.X_zero]
    exact (linearIndependent_basisVec B).ne_zero a
  exact mem_Icc.2 ⟨by omega, by simp [index_le_iff, ξ.X_top]⟩

theorem Compatible.X_eq_index (h : ξ.Compatible B) (k : ℕ) :
    ξ.X k = span ℂ (basisVec B '' {a | ξ.index B a ≤ k}) := by
  obtain ⟨s, hs⟩ := h k
  simp [index_le_iff, hs, basisVec_mem_span_iff]

/-- In a compatible basis `X_k` is spanned by the `e_a` whose coordinates are at least `x_k`. -/
theorem Compatible.X_eq (h : ξ.Compatible B) (hk : k ∈ Icc 1 ξ.len) :
    ξ.X k = span ℂ (basisVec B '' {a | ξ.x k ≤ ξ.coord B a}) := by
  simp only [h.X_eq_index, coord, x_le_iff hk (ξ.index_mem B _)]

private theorem Compatible.exists_index (h : ξ.Compatible B) (hk : k ∈ Icc 1 ξ.len) : ∃ a, ξ.index B a = k := by
  by_contra! hn
  refine (dim_pred_lt hk).ne (congrArg (fun X : Submodule ℂ _ => finrank ℂ X) ?_)
  rw [h.X_eq_index, h.X_eq_index]
  congr 2
  ext a
  have := hn a
  grind

private theorem Compatible.image_coord (h : ξ.Compatible B) :
    univ.image (ξ.coord B) = (Icc 1 ξ.len).image ξ.x := by
  ext t
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, ξ.index_mem B a, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨a, rfl⟩ := h.exists_index hk
    exact ⟨a, rfl⟩

private theorem injOn_x (ξ : WFlag δ) : Set.InjOn ξ.x (Icc 1 ξ.len : Finset ℕ) := by simpa using ξ.x_anti.injOn

/-- The index of `e_a` is the number of values of `x_B(ξ)` that are at least its coordinate at `a`. -/
private theorem Compatible.card_filter_coord (h : ξ.Compatible B) (a : Fin δ) :
    #{t ∈ univ.image (ξ.coord B) | ξ.coord B a ≤ t} = ξ.index B a := by
  have ha := ξ.index_mem B a
  have : {k ∈ Icc 1 ξ.len | k ≤ ξ.index B a} = Icc 1 (ξ.index B a) := by grind
  rw [h.image_coord, filter_image, card_image_of_injOn (ξ.injOn_x.mono (coe_subset.2 (filter_subset _ _))),
    filter_congr fun k hk => by rw [coord, x_le_iff ha hk], this, Nat.card_Icc, Nat.add_sub_cancel]

/-- A weighted flag is determined by a compatible basis `B` and the vector `x_B(ξ)`. -/
theorem Compatible.eq_of_coord_eq (h : ξ.Compatible B) (h' : ρ.Compatible B) (e : ξ.coord B = ρ.coord B) : ξ = ρ := by
  have index_eq (a) : ξ.index B a = ρ.index B a := by rw [← h.card_filter_coord, ← h'.card_filter_coord, e]
  have len_eq : ξ.len = ρ.len := by
    simpa [h.image_coord, h'.image_coord, card_image_of_injOn (injOn_x _)] using congrArg (fun x => #(univ.image x)) e
  refine WFlag.ext len_eq (funext fun k => by simp only [h.X_eq_index, h'.X_eq_index, index_eq]) (funext fun k => ?_)
  by_cases hk : k ∈ Icc 1 ξ.len
  · obtain ⟨a, rfl⟩ := h.exists_index hk
    exact (congrFun e a).trans (congrArg _ (index_eq a).symm)
  · rw [ξ.x_out k (by grind), ρ.x_out k (by grind)]

private theorem exists_of_basis (B : GL (Fin δ) ℂ) (x : Fin δ → ℝ) : ∃ ξ : WFlag δ, ξ.Compatible B ∧ ξ.coord B = x := by
  set T := univ.image x
  let value := T.orderEmbOfFin rfl
  have range_value (t : ℝ) : t ∈ Set.range value ↔ t ∈ Set.range x := by simp [value, T]
  choose rank value_rank using fun a => (range_value _).2 ⟨a, rfl⟩
  choose pick x_pick using fun n => (range_value _).1 ⟨n, rfl⟩
  have rank_pick (n) : rank (pick n) = n := value.injective (by rw [value_rank, x_pick])
  let ξ : WFlag δ :=
    { len := #T
      X k := span ℂ (basisVec B '' {a | #T ≤ rank a + k})
      x k := if h : 1 ≤ k ∧ k ≤ #T then value ⟨#T - k, by omega⟩ else 0
      X_zero := by simp [fun a => (rank a).2.not_ge]
      X_top k hk := by simp [fun a => hk.trans (Nat.le_add_left k (rank a)), span_basisVec_univ, -Set.image_univ]
      X_lt k hk := by
        refine lt_of_le_of_ne (by gcongr with a; omega) fun h => ?_
        have := congrArg (basisVec B (pick ⟨#T - (k + 1), by omega⟩) ∈ ·) h
        simp only [basisVec_mem_span_iff, Set.mem_ofPred_eq, rank_pick, eq_iff_iff] at this
        omega
      x_lt k h1 hk := by
        rw [dite_eq_left (by omega), dite_eq_left (by omega), value.lt_iff_lt, Fin.mk_lt_mk]
        omega
      x_out k hk := dite_eq_right (by omega) }
  refine ⟨ξ, fun k => ⟨_, rfl⟩, funext fun a => ?_⟩
  have ha := (rank a).2
  have index_eq : ξ.index B a = #T - rank a := eq_of_forall_ge_iff fun k => by
    simp only [index_le_iff, ξ, basisVec_mem_span_iff, Set.mem_ofPred_eq]
    omega
  rw [coord, index_eq, ← value_rank a]
  simp only [ξ]
  rw [dite_eq_left (by omega)]
  congr 2
  omega

/-- PAPER. Definition 25.7, second item: a basis `B` and a vector `x` define the weighted flag `ξ` that is compatible
with `B`, with `x_B(ξ) = x`. -/
theorem existsUnique_of_basis (B : GL (Fin δ) ℂ) (x : Fin δ → ℝ) :
    ∃! ξ : WFlag δ, ξ.Compatible B ∧ ξ.coord B = x :=
  existsUnique_of_exists_of_unique (exists_of_basis B x) fun _ _ h h' => h.1.eq_of_coord_eq h'.1 (h.2.trans h'.2.symm)

/-- The weighted flag that the basis `B` and the vector `x` define. -/
@[expose] noncomputable def ofBasis (B : GL (Fin δ) ℂ) (x : Fin δ → ℝ) : WFlag δ :=
  (existsUnique_of_basis B x).choose

theorem compatible_ofBasis (B : GL (Fin δ) ℂ) (x : Fin δ → ℝ) : (ofBasis B x).Compatible B :=
  (existsUnique_of_basis B x).choose_spec.1.1

theorem coord_ofBasis (B : GL (Fin δ) ℂ) (x : Fin δ → ℝ) : (ofBasis B x).coord B = x :=
  (existsUnique_of_basis B x).choose_spec.1.2

theorem Compatible.eq_ofBasis (h : ξ.Compatible B) : ξ = ofBasis B (ξ.coord B) :=
  h.eq_of_coord_eq (compatible_ofBasis _ _) (coord_ofBasis _ _).symm

theorem Compatible.permBasis (h : ξ.Compatible B) (σ : Equiv.Perm (Fin δ)) : ξ.Compatible (permBasis B σ) := by
  intro k
  obtain ⟨s, hs⟩ := h k
  refine ⟨σ ⁻¹' s, hs.trans ?_⟩
  conv_lhs => rw [← σ.surjective.image_preimage s, Set.image_image]
  rfl

theorem Sorted.compatible (h : ξ.Sorted B) : ξ.Compatible B := fun k => ⟨_, h k⟩

theorem Sorted.coord_eq (h : ξ.Sorted B) : ξ.coord B = ξ.plus := funext fun a =>
  congrArg ξ.x <| eq_of_forall_ge_iff fun k => by rw [index_le_iff, h k, basisVec_mem_span_iff, block_le_iff a.2]; rfl

/-- A compatible basis can be ordered so that `x_B(ξ) = ξ⁺`. -/
theorem Compatible.exists_sorted (h : ξ.Compatible B) : ∃ σ, ξ.Sorted (QL.permBasis B σ) := by
  let σ := Tuple.sort (ξ.index B)
  refine ⟨σ, fun k => ((h.permBasis σ).X_eq_index k).trans ?_⟩
  congr 2
  ext a
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, dim, h.X_eq_index, finrank_span_basisVec,
    ← card_equiv σ (s := {b | (ξ.index B ∘ σ) b ≤ k}) (by simp)]
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort (ξ.index B))).symm

theorem Compatible.exists_perm (h : ξ.Compatible B) : ∃ σ : Equiv.Perm (Fin δ), ξ.coord B ∘ σ = ξ.plus :=
  h.exists_sorted.imp fun _ hσ => hσ.coord_eq

/-! ## Common compatible bases; the scalar product -/

section Choice

variable {Y W : Submodule ℂ (Fin δ → ℂ)} {s : Set (Fin δ → ℂ)}

/-- The vectors `s` of `W` form a basis of `W` modulo `Y`. -/
private structure BasisMod (Y W : Submodule ℂ (Fin δ → ℂ)) (s : Set (Fin δ → ℂ)) : Prop where
  subset : s ⊆ W
  indep : LinearIndepOn ℂ Y.mkQ s
  spans : W.map Y.mkQ ≤ span ℂ (Y.mkQ '' s)

private theorem exists_basisMod (Y W : Submodule ℂ (Fin δ → ℂ)) : ∃ s, BasisMod Y W s := by
  obtain ⟨s, subset, -, spans, indep⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℂ Y.mkQ) (Set.empty_subset (W : Set (Fin δ → ℂ)))
  exact ⟨s, subset, indep, spans⟩

private theorem BasisMod.le (h : BasisMod Y W s) : W ≤ Y ⊔ span ℂ s := by
  have := map_le_iff_le_comap.1 h.spans
  rwa [← map_span, comap_map_mkQ] at this

private theorem BasisMod.disjoint (h : BasisMod Y W s) : Disjoint (span ℂ s) Y := by
  simpa using range_ker_disjoint (f := Y.mkQ) (v := fun x : s => x.1) h.indep

end Choice

/-- After Definition 25.7, the chosen vectors span: `X_k ∩ X'_j` is spanned by the chosen vectors in it, by induction
on `k + j`. -/
private theorem inf_le_span_choice {s : ℕ → ℕ → Set (Fin δ → ℂ)}
    (hs : ∀ k j, BasisMod (ξ.X (k - 1) ⊓ ρ.X j ⊔ ξ.X k ⊓ ρ.X (j - 1)) (ξ.X k ⊓ ρ.X j) (s k j))
    (hk : k ≤ ξ.len) (hj : j ≤ ρ.len) :
    ξ.X k ⊓ ρ.X j ≤ span ℂ ((⋃ k ∈ Icc 1 ξ.len, ⋃ j ∈ Icc 1 ρ.len, s k j) ∩ ↑(ξ.X k ⊓ ρ.X j)) := by
  induction hn : k + j using Nat.strong_induction_on generalizing k j with | h n ih =>
  rcases k.eq_zero_or_pos with rfl | hk0
  · simp [ξ.X_zero]
  rcases j.eq_zero_or_pos with rfl | hj0
  · simp [ρ.X_zero]
  refine (hs k j).le.trans (sup_le (sup_le ?_ ?_) (span_mono (Set.subset_inter ?_ (hs k j).subset)))
  · refine (ih _ (by omega) (by omega) hj rfl).trans (span_mono (Set.inter_subset_inter_right _ ?_))
    exact inf_le_inf_right _ (ξ.monotone_X (k.sub_le 1))
  · refine (ih _ (by omega) hk (by omega) rfl).trans (span_mono (Set.inter_subset_inter_right _ ?_))
    exact inf_le_inf_left _ (ρ.monotone_X (j.sub_le 1))
  · exact Set.subset_iUnion₂_of_subset k (mem_Icc.2 ⟨hk0, hk⟩) (Set.subset_biUnion_of_mem (mem_Icc.2 ⟨hj0, hj⟩))

/-- After Definition 25.7, the chosen vectors are linearly independent. The pairs `(k, j)` are added in lexicographic
order: the earlier vectors lie in `X_(k-1) + X_k ∩ X'_(j-1)`, which meets `X_k ∩ X'_j` in
`X_(k-1) ∩ X'_j + X_k ∩ X'_(j-1)` by the modular law. -/
private theorem linearIndepOn_choice {s : ℕ → ℕ → Set (Fin δ → ℂ)}
    (hs : ∀ k j, BasisMod (ξ.X (k - 1) ⊓ ρ.X j ⊔ ξ.X k ⊓ ρ.X (j - 1)) (ξ.X k ⊓ ρ.X j) (s k j))
    (T : Finset (ℕ ×ₗ ℕ)) : LinearIndepOn ℂ id (⋃ p ∈ T, s (ofLex p).1 (ofLex p).2) := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert p T hp ih =>
    rw [Finset.set_biUnion_insert]
    obtain ⟨k, j⟩ := p
    have earlier : span ℂ (⋃ p ∈ T, s (ofLex p).1 (ofLex p).2) ≤ ξ.X k ⊓ ρ.X (j - 1) ⊔ ξ.X (k - 1) := by
      refine span_le.2 (Set.iUnion₂_subset fun q hq => (hs _ _).subset.trans (SetLike.coe_subset_coe.2 ?_))
      rcases Prod.Lex.lt_iff.1 (hp q hq) with hk | ⟨hk, hj⟩
      · exact le_sup_of_le_right (inf_le_left.trans (ξ.monotone_X (Nat.le_sub_one_of_lt hk)))
      · exact le_sup_of_le_left (inf_le_inf (ξ.monotone_X hk.le) (ρ.monotone_X (Nat.le_sub_one_of_lt hj)))
    have modular : ρ.X j ⊓ (ξ.X k ⊓ ρ.X (j - 1) ⊔ ξ.X (k - 1)) = ξ.X (k - 1) ⊓ ρ.X j ⊔ ξ.X k ⊓ ρ.X (j - 1) := by
      rw [inf_comm, sup_inf_assoc_of_le _ (inf_le_right.trans (ρ.monotone_X (j.sub_le 1))), sup_comm]
    refine .id_union (.of_comp _ (hs k j).indep) ih (disjoint_iff_inf_le.2 ?_)
    refine le_trans (le_inf inf_le_left ?_) (hs k j).disjoint.le_bot
    exact (inf_le_inf ((span_le.2 (hs k j).subset).trans inf_le_right) earlier).trans modular.le

/-- PAPER. After Definition 25.7: two weighted flags have a common compatible basis: choose, for all `k` and `j`,
vectors of `X_k ∩ X'_j` that form a basis modulo `X_(k-1) ∩ X'_j + X_k ∩ X'_(j-1)`. -/
theorem exists_compatible_pair (ξ ρ : WFlag δ) : ∃ B, ξ.Compatible B ∧ ρ.Compatible B := by
  choose s hs using fun k j => exists_basisMod (ξ.X (k - 1) ⊓ ρ.X j ⊔ ξ.X k ⊓ ρ.X (j - 1)) (ξ.X k ⊓ ρ.X j)
  have spans {k j} := inf_le_span_choice (k := k) (j := j) hs
  have indep : LinearIndepOn ℂ id (⋃ k ∈ Icc 1 ξ.len, ⋃ j ∈ Icc 1 ρ.len, s k j) :=
    (linearIndepOn_choice hs ((Icc 1 ξ.len ×ˢ Icc 1 ρ.len).map toLex.toEmbedding)).mono <|
      Set.iUnion₂_subset fun k hk => Set.iUnion₂_subset fun j hj =>
        Set.subset_iUnion₂_of_subset (toLex (k, j)) (mem_map_of_mem _ (mem_product.2 ⟨hk, hj⟩)) le_rfl
  obtain ⟨B, hB⟩ := exists_range_basisVec indep <| by
    simpa [ξ.X_top, ρ.X_top] using spans le_rfl le_rfl
  have inf_eq {k j} (hk : k ≤ ξ.len) (hj : j ≤ ρ.len) :
      ξ.X k ⊓ ρ.X j = span ℂ (basisVec B '' (basisVec B ⁻¹' ↑(ξ.X k ⊓ ρ.X j))) := by
    rw [Set.image_preimage_eq_range_inter, hB]
    exact (spans hk hj).antisymm (span_le.2 Set.inter_subset_right)
  refine ⟨B, fun k => ⟨basisVec B ⁻¹' ξ.X k, ?_⟩, fun j => ⟨basisVec B ⁻¹' ρ.X j, ?_⟩⟩
  · simpa only [X_min_len, ρ.X_top _ le_rfl, inf_top_eq] using inf_eq (min_le_right k _) le_rfl
  · simpa only [X_min_len, ξ.X_top _ le_rfl, top_inf_eq] using inf_eq le_rfl (min_le_right j _)

theorem exists_compatible (ξ : WFlag δ) : ∃ B, ξ.Compatible B := (exists_compatible_pair ξ ξ).imp fun _ h => h.1

/-- A common compatible basis can be ordered along the first flag. -/
theorem exists_sorted_compatible (ξ ρ : WFlag δ) : ∃ B, ξ.Sorted B ∧ ρ.Compatible B := by
  obtain ⟨B, hξ, hρ⟩ := exists_compatible_pair ξ ρ
  obtain ⟨σ, hσ⟩ := hξ.exists_sorted
  exact ⟨_, hσ, hρ.permBasis σ⟩

theorem exists_sorted (ξ : WFlag δ) : ∃ B, ξ.Sorted B := (exists_sorted_compatible ξ ξ).imp fun _ h => h.1

/-- The dimensions in the scalar product count the vectors of a common compatible basis. -/
private theorem Compatible.finrank_quotient (h : ξ.Compatible B) (h' : ρ.Compatible B) (hk : 1 ≤ k) (hj : 1 ≤ j) :
    finrank ℂ (↥(ξ.X k ⊓ ρ.X j) ⧸ (ξ.X (k - 1) ⊓ ρ.X j ⊔ ξ.X k ⊓ ρ.X (j - 1)).submoduleOf (ξ.X k ⊓ ρ.X j)) =
      #{a | ξ.index B a = k ∧ ρ.index B a = j} := by
  have inf_eq (k j) : ξ.X k ⊓ ρ.X j = span ℂ (basisVec B '' {a | ξ.index B a ≤ k ∧ ρ.index B a ≤ j}) := by
    rw [h.X_eq_index, h'.X_eq_index, span_basisVec_inf]
    rfl
  have le : ξ.X (k - 1) ⊓ ρ.X j ⊔ ξ.X k ⊓ ρ.X (j - 1) ≤ ξ.X k ⊓ ρ.X j :=
    sup_le (inf_le_inf_right _ (ξ.monotone_X (k.sub_le 1))) (inf_le_inf_left _ (ρ.monotone_X (j.sub_le 1)))
  have add := finrank_quotient_add_finrank ((ξ.X (k - 1) ⊓ ρ.X j ⊔ ξ.X k ⊓ ρ.X (j - 1)).submoduleOf (ξ.X k ⊓ ρ.X j))
  rw [(submoduleOfEquivOfLe le).finrank_eq] at add
  refine Nat.add_right_cancel (add.trans ?_)
  rw [inf_eq, inf_eq, inf_eq, ← span_union, ← Set.image_union, ← Set.ofPred_or, finrank_span_basisVec,
    finrank_span_basisVec, ← card_union_of_disjoint (by rw [disjoint_filter]; grind), ← filter_or]
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and]
  omega

/-- PAPER. After Definition 25.7: `⟨ξ, ρ⟩ = ⟨x_B(ξ), x_B(ρ)⟩` for every common compatible basis. -/
theorem Compatible.inner_eq (h : ξ.Compatible B) (h' : ρ.Compatible B) : ξ.inner ρ = ξ.coord B ⬝ᵥ ρ.coord B := by
  rw [inner, sum_congr rfl fun k hk => sum_congr rfl fun j hj => by
    rw [h.finrank_quotient h' (mem_Icc.1 hk).1 (mem_Icc.1 hj).1]]
  simp only [card_filter, Nat.cast_sum, mul_sum]
  rw [sum_congr rfl fun k _ => sum_comm, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem _ (ξ.index_mem B a) (by simp +contextual [eq_comm]),
    sum_eq_single_of_mem _ (ρ.index_mem B a) (by simp +contextual [eq_comm])]
  simp [coord]

theorem norm_nonneg (ξ : WFlag δ) : 0 ≤ ξ.norm := Real.sqrt_nonneg _

theorem norm_sq (ξ : WFlag δ) : ξ.norm ^ 2 = ξ.plus ⬝ᵥ ξ.plus :=
  Real.sq_sqrt (sum_nonneg fun _ _ => mul_self_nonneg _)

theorem Compatible.norm_sq (h : ξ.Compatible B) : ξ.norm ^ 2 = ξ.coord B ⬝ᵥ ξ.coord B := by
  obtain ⟨σ, e⟩ := h.exists_perm
  rw [ξ.norm_sq, ← e, comp_equiv_dotProduct_comp_equiv]

theorem Compatible.norm_eq (h : ξ.Compatible B) : ξ.norm = √(ξ.coord B ⬝ᵥ ξ.coord B) := by
  rw [← h.norm_sq, Real.sqrt_sq ξ.norm_nonneg]

theorem inner_le (ξ ρ : WFlag δ) : ξ.inner ρ ≤ ξ.norm * ρ.norm := by
  obtain ⟨B, h, h'⟩ := exists_compatible_pair ξ ρ
  rw [h.inner_eq h', h.norm_eq, h'.norm_eq]
  simpa only [dotProduct, sq] using Real.sum_mul_le_sqrt_mul_sqrt univ (ξ.coord B) (ρ.coord B)

private theorem ext0_plus (h : ξ.dim (k - 1) ≤ g) (h' : g < ξ.dim k) : extendByZero ξ.plus g = ξ.x k := by
  rw [extendByZero, dite_eq_left (h'.trans_le (ξ.dim_le k))]
  exact plus_eq h h'

/-- `u(ξ⁺) = ∑_(k ≤ ℓ) (x_k - x_(k+1)) u(g_k)`, for the extension `u(·)` of Definition 16.1. -/
theorem extend_plus (ξ : WFlag δ) (u : ℕ → ℝ) :
    extend u ξ.plus = ∑ k ∈ Icc 1 ξ.len, (ξ.x k - ξ.x (k + 1)) * u (ξ.dim k) := by
  refine (sum_of_injOn ξ.dim (fun j hj k hk e => ?_) (fun k hk => ?_) (fun g hg hn => ?_) fun k hk => ?_).symm
  · by_contra hn
    wlog h : j < k generalizing j k
    · exact this k hk j hj e.symm (Ne.symm hn) (by omega)
    exact ((ξ.monotone_dim (Nat.le_sub_one_of_lt h)).trans_lt (dim_pred_lt hk)).ne e
  · exact mem_Icc.2 ⟨(Nat.zero_le _).trans_lt (dim_pred_lt hk), ξ.dim_le k⟩
  · have hg : g - 1 < δ := by grind
    have lower := ξ.dim_pred_block_le hg
    have upper := ξ.lt_dim_block hg
    have ne : ξ.dim (ξ.block (g - 1)) ≠ g := fun e => hn ⟨_, block_mem hg, e⟩
    rw [ext0_plus lower upper, ext0_plus (g := g) (k := ξ.block (g - 1)) (by omega) (by omega), sub_self, zero_mul]
  · have := dim_pred_lt hk
    rw [ext0_plus (k := k) (by omega) (by omega)]
    rcases (mem_Icc.1 hk).2.eq_or_lt with rfl | h
    · rw [ξ.x_out (_ + 1) (by omega), dim_len, extendByZero_of_le _ le_rfl]
    · rw [ext0_plus (g := ξ.dim k) (k := k + 1) le_rfl (dim_lt_succ h)]

end WFlag

end QL
