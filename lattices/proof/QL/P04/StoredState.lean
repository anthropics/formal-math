/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P04.Lemmas.Stored
import QL.P04.Hybrid.Hybrid
import QL.P04.Prelim.Par
import QL.P04.Prelim.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Paper 4, Appendix A.2: states as they are stored, by bases and Gram matrices -/

public section

namespace QL.P04

open Matrix
open scoped MatrixOrder

/-! ## Blocks, and Lemma 2.6 in the forms that the operations on states need -/

section
variable {ι κ ρ κ' : Type}

section
variable [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype κ'] [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]
  [DecidableEq κ']

/-- Lemma 2.6 (b), if the first block is compressed to the span of the rows of `T`. -/
theorem sch_blocks {H : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hH : H.PosDef) {T : Matrix ρ ι ℝ}
    (hT : Function.Injective fun v => v ᵥ* T) :
    let H' := fromBlocks T 0 0 1 * H * (fromBlocks T 0 0 1)ᵀ
    H'.PosDef ∧ sch Sum.inl H' = T * sch Sum.inl H * Tᵀ ∧ H'.toBlocks₂₂ = H.toBlocks₂₂ ∧
      ∀ e : κ' → κ, e.Injective → sch (Sum.inr ∘ e) H ≤ sch (Sum.inr ∘ e) H' := by
  have hE : Function.Injective fun v => v ᵥ* fromBlocks T 0 0 (1 : Matrix κ κ ℝ) := fun v w h => by
    simp only [vecMul_fromBlocks, vecMul_zero, add_zero, zero_add, vecMul_one] at h
    have first := hT (congrArg (· ∘ Sum.inl) h)
    exact funext fun | .inl a => congrFun first a | .inr a => congrFun h (.inr a)
  refine ⟨hH.conj hE, ((res_drop Sum.inl_injective Sum.inl_injective hH _ hE (by simp)).2
    fun u hu => ⟨Sum.elim 0 (u ∘ Sum.inr), rfl, ?_⟩).symm, ?_, fun e he => ?_⟩
  · rw [vecMul_fromBlocks]
    exact funext fun | .inl a => by simpa using (congrFun hu a).symm | .inr a => by simp
  · rw [← fromBlocks_toBlocks H]
    simp [fromBlocks_multiply, fromBlocks_transpose]
  · have hi := Sum.inr_injective (α := ι).comp he
    have := (res_drop hi (Sum.inr_injective.comp he) hH _ hE (by
      rintro (a | a) ha b
      · rfl
      · exact one_apply_ne fun h => ha ⟨b, congrArg _ h.symm⟩)).1
    rwa [show (fromBlocks T 0 0 (1 : Matrix κ κ ℝ)).submatrix (Sum.inr ∘ e) (Sum.inr ∘ e) = 1 from
      submatrix_one e he, transpose_one, Matrix.one_mul, Matrix.mul_one] at this

end

/-! ### Families of bases -/

variable {n k : ℕ}

theorem Fam.Lists.image {ι ρ α : Type} {F : Fam n ι} {i : ℕ} {e : ρ → ι} (h : F.Lists i e) (g : ι → α) :
    g '' {a | F.lev a = i} = Set.range (g ∘ e) :=
  Set.range_comp g e ▸ congrArg _ (Set.ext fun a => ⟨h.onto a, fun ⟨b, e⟩ => e ▸ h.lev b⟩)

theorem Fam.lists_val (F : Fam n ι) (i : ℕ) : F.Lists i (Subtype.val : F.At i → ι) :=
  ⟨Subtype.val_injective, Subtype.property, fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩

theorem Fam.Lists.comp {F : Fam n ι} {i : ℕ} {σ : κ → ι} (hσ : σ.Injective) {e : ρ → κ} (h : (F.comap σ).Lists i e)
    (hi : ∀ b, F.lev b = i → ∃ a, σ a = b) : F.Lists i (σ ∘ e) :=
  ⟨hσ.comp h.inj, h.lev, fun b hb => by
    obtain ⟨a, rfl⟩ := hi b hb
    exact (h.onto a hb).imp fun _ => congrArg σ⟩

theorem Fam.lists_inl {F : Fam n ι} {l f : ℕ} (u : Fin f → Fin n → ℤ) (h : ∀ a, l < F.lev a) :
    (F.cons l u).Lists l Sum.inl :=
  ⟨Sum.inl_injective, fun _ => rfl, fun | .inl a, _ => ⟨a, rfl⟩ | .inr a, e => absurd e (h a).ne'⟩

theorem Fam.Lists.inr {F : Fam n ι} {l f i : ℕ} (u : Fin f → Fin n → ℤ) {e : ρ → ι} (h : F.Lists i e) (hi : l ≠ i) :
    (F.cons l u).Lists i (Sum.inr ∘ e) :=
  Fam.Lists.comp (F := F.cons l u) Sum.inr_injective h fun | .inl _, e => absurd e hi | .inr a, _ => ⟨a, rfl⟩

private theorem Fam.Lists.equiv {F : Fam n ι} {i : ℕ} {e : ρ → ι} (h : F.Lists i e) :
    ∃ σ : ρ ≃ F.At i, e = Subtype.val ∘ σ :=
  ⟨.ofBijective (fun a => ⟨e a, h.lev a⟩) ⟨fun _ _ e => h.inj (congrArg Subtype.val e),
    fun b => (h.onto b.1 b.2).imp fun _ => Subtype.ext⟩, rfl⟩

/-- A block below the others is adjoined. -/
theorem Fam.From.cons {F : Fam n ι} {j f : ℕ} (h : F.From k (j + 1)) (hj : j < k) (hf : 1 ≤ f) {u : Fin f → Fin n → ℤ}
    (w : Fin f → Fin n → ℤ) (hw : ∀ a b, w a ⬝ᵥ u b = if a = b then 1 else 0) : (F.cons j u).From k j := by
  classical
  have lt (a) : j < F.lev a := h.le_lev a
  obtain ⟨w', hw'⟩ := h.primitive
  refine ⟨⟨?_, ?_, ?_, Sum.elim w w', ?_⟩, ?_, fun i hi hk => ?_⟩
  · exact fun | .inl _ => hj.le | .inr a => h.lev_le a
  · exact fun | .inl _, _, e, _ => absurd e hj.ne | _, .inl _, _, e => absurd e hj.ne
              | .inr a, .inr b, e, e' => congrArg _ (h.top a b e e')
  · exact fun | .inl _, .inl _, _, e => congrArg _ (Fin.ext e) | .inl _, .inr b, e, _ => absurd e (lt b).ne
              | .inr a, .inl _, e, _ => absurd e (lt a).ne' | .inr a, .inr b, e, e' => congrArg _ (h.inj a b e e')
  · rintro (a | a) (b | b) e e'
    · simpa [Fam.cons] using hw a b
    · exact absurd e (lt b).ne
    · exact absurd e (lt a).ne'
    · exact (hw' a b e e').trans (by simp)
  · exact fun | .inl _ => le_rfl | .inr a => (lt a).le
  · exact hi.eq_or_lt.elim (fun e => ⟨.inl ⟨0, hf⟩, e⟩) fun e => (h.onto i e hk).imp' Sum.inr fun _ => id

theorem Fam.From.comap {F : Fam n ι} {j : ℕ} (h : F.From k j) {e : κ → ι} (he : e.Injective)
    (onto : ∀ b, ∃ a, F.lev (e a) = F.lev b) : (F.comap e).From k j :=
  ⟨h.toValid.comap he, fun _ => h.le_lev _, fun i hi hk => by
    obtain ⟨b, rfl⟩ := h.onto i hi hk
    exact onto b⟩

theorem Fam.gram_cons {F : Fam n ι} {l f : ℕ} (hl : l ≠ k) (u : Fin f → Fin n → ℤ) (B : Matrix (Fin n) (Fin n) ℝ) :
    ((F.cons l u).gram k B).submatrix Sum.inl Sum.inl =
      (Matrix.of u).map (↑) * (B * Bᵀ) * ((Matrix.of u).map (↑))ᵀ := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_mul]
  ext a b
  exact (ite_eq_left rfl).trans (ite_eq_right hl)

/-! ### The matrices `U_i` -/

theorem Removed.mem_at {out : Removed n} {i v} : v ∈ out.at i ↔ (i, v) ∈ out := by simp [Removed.at]

variable [Fintype ι] [Fintype κ] [Fintype ρ]

omit [Fintype ι] in
theorem Fam.Lists.completesAt_iff {F : Fam n ι} {out : Removed n} {i : ℕ} {e : ρ → ι} (h : F.Lists i e) :
    F.CompletesAt out i ↔ Fintype.card ρ + (out.at i).length = n ∧
      Submodule.span ℤ (Set.range (F.u ∘ e) ∪ {v | v ∈ out.at i}) = ⊤ := by
  obtain ⟨σ, rfl⟩ := h.equiv
  rw [CompletesAt, ← Nat.card_congr σ, Nat.card_eq_fintype_card, Set.range_comp, Set.range_comp, σ.range_eq_univ,
    Set.image_univ, Subtype.range_coe_subtype]

omit [Fintype ι] in
theorem Fam.Completes.comap {F : Fam n ι} {out : Removed n} (h : F.Completes k out) (σ : κ ≃ ι) :
    (F.comap σ).Completes k out where
  used x hx := (h.used x hx).imp' σ.symm fun _ e => (congrArg F.lev (σ.apply_symm_apply _)).trans e
  full a ha := (Fam.lists_val ..).completesAt_iff.2 ((((F.comap σ).lists_val _).comp σ.injective
    fun b _ => σ.surjective b).completesAt_iff.1 (h.full (σ a) ha))

/-- A block `l` with `U_l = I` is adjoined. -/
theorem Fam.Completes.cons_one {F : Fam n ι} {out : Removed n} (h : F.Completes k out) {l : ℕ}
    (above : ∀ a, l < F.lev a) : (F.cons l (1 : Matrix (Fin n) (Fin n) ℤ)).Completes k out := by
  refine ⟨fun x hx => (h.used x hx).imp' .inr fun _ => id, ?_⟩
  rintro (a | a) ha
  · have none : out.at l = [] := List.eq_nil_iff_forall_not_mem.2 fun v hv =>
      (h.used _ (Removed.mem_at.1 hv)).elim fun b e => (above b).ne' e
    refine (Fam.lists_inl _ above).completesAt_iff.2 ⟨by simp [none], top_unique ?_⟩
    rw [← (Pi.basisFun ℤ (Fin n)).span_eq]
    refine Submodule.span_mono (Set.Subset.trans ?_ Set.subset_union_left)
    rintro _ ⟨j, rfl⟩
    exact ⟨j, funext fun r => (one_apply.trans (by simp [Pi.single_apply, eq_comm]) : (1 : Matrix _ _ ℤ) j r = _)⟩
  · exact ((F.lists_val _).inr _ (above a).ne).completesAt_iff.2 ((F.lists_val _).completesAt_iff.1 (h.full a ha))

/-- The basis `u` of the lowest block is replaced by `u'`, and the vectors `new` join the removed columns of `U_l`. -/
theorem Fam.Completes.replace {F : Fam n ι} {out : Removed n} {l f j : ℕ} {u : Fin f → Fin n → ℤ}
    (h : (F.cons l u).Completes k out) (above : ∀ a, l < F.lev a) {u' : Fin j → Fin n → ℤ} (hj : 1 ≤ j)
    {new : List (Fin n → ℤ)} (card : j + new.length = f)
    (span : ∀ a, u a ∈ Submodule.span ℤ (Set.range u' ∪ {v | v ∈ new})) :
    (F.cons l u').Completes k (new.map (l, ·) ++ out) := by
  have split (i) : Removed.at (new.map (l, ·) ++ out) i = (if l = i then new else []) ++ out.at i := by
    split_ifs with e <;> simp [Removed.at, List.filter_map, Function.comp_def, e]
  constructor
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨.inl ⟨0, hj⟩, rfl⟩
    · rcases h.used x hx with ⟨a | a, e⟩
      exacts [⟨.inl ⟨0, hj⟩, e⟩, ⟨.inr a, e⟩]
  rintro (a | a) ha
  · obtain ⟨count, full⟩ := (Fam.lists_inl u above).completesAt_iff.1 (h.full (.inl ⟨0, by omega⟩) ha)
    refine (Fam.lists_inl u' above).completesAt_iff.2 ?_
    rw [split, ite_eq_left rfl, List.length_append]
    refine ⟨by simp only [Fintype.card_fin] at count ⊢; omega, top_unique (full ▸ Submodule.span_le.2 ?_)⟩
    rintro v (⟨b, rfl⟩ | hv)
    · exact Submodule.span_mono (Set.union_subset_union_right _ fun _ => List.mem_append_left _) (span b)
    · exact Submodule.subset_span (.inr (List.mem_append_right _ hv))
  · refine ((F.lists_val _).inr u' (above a).ne).completesAt_iff.2 ?_
    rw [split, ite_eq_right (above a).ne]
    exact ((F.lists_val _).inr u (above a).ne).completesAt_iff.1 (h.full (.inr a) ha)

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]

/-- A basis of a primitive sublattice of `ℤⁿ` is part of a basis of `ℤⁿ`. -/
private theorem exists_complement {u w : ρ → Fin n → ℤ} (dual : ∀ a b, w a ⬝ᵥ u b = if a = b then 1 else 0) :
    ∃ l : List (Fin n → ℤ), Fintype.card ρ + l.length = n ∧ Submodule.span ℤ (Set.range u ∪ {v | v ∈ l}) = ⊤ := by
  let φ := (Matrix.of w).mulVecLin
  have retract (c : ρ → ℤ) : φ (∑ a, c a • u a) = c := by
    ext b
    simp [φ, mulVec, dual, -zsmul_eq_mul]
  let b := Module.finBasis ℤ (LinearMap.ker φ)
  refine ⟨.ofFn fun j => b j, ?_, top_unique fun v _ => ?_⟩
  · have := (LinearMap.ker φ).finrank_quotient_add_finrank
    rw [(φ.quotKerEquivOfSurjective fun c => ⟨_, retract c⟩).finrank_eq] at this
    simpa using this
  · have inKer : v - ∑ a, φ v a • u a ∈ LinearMap.ker φ := by rw [LinearMap.mem_ker, map_sub, retract, sub_self]
    rw [← sub_add_cancel v (∑ a, φ v a • u a)]
    refine add_mem ?_ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span (.inl ⟨a, rfl⟩)))
    rw [show v - _ = (⟨_, inKer⟩ : LinearMap.ker φ) from rfl, ← b.sum_repr ⟨_, inKer⟩, Submodule.coe_sum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (.inr (by simp)))

/-- The matrices `U_i` exist. -/
theorem Fam.Valid.exists_completes {F : Fam n ι} (h : F.Valid k) : ∃ out, F.Completes k out := by
  obtain ⟨w, hw⟩ := h.primitive
  choose l hl using fun (i : ℕ) (hi : i < k) => exists_complement (ρ := F.At i) (u := F.u ∘ Subtype.val)
    (w := w ∘ Subtype.val) fun a b =>
      (hw a b (a.2.trans b.2.symm) (a.2.symm ▸ hi)).trans (by simp [Subtype.ext_iff])
  let rows (i : ℕ) : Removed n := if hi : i < k ∧ ∃ a, F.lev a = i then (l i hi.1).map (i, ·) else []
  have level {i x} (hx : x ∈ rows i) : x.1 = i ∧ ∃ a, F.lev a = i := by
    unfold rows at hx
    split_ifs at hx with used
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨rfl, used.2⟩
    · cases hx
  refine ⟨(List.range k).flatMap rows, fun x hx => ?_, fun a ha => (F.lists_val _).completesAt_iff.2 ?_⟩
  · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hx
    exact (level hi).1 ▸ (level hi).2
  · suffices Removed.at ((List.range k).flatMap rows) (F.lev a) = l _ ha from this ▸ hl _ ha
    obtain ⟨s, t, e⟩ := List.append_of_mem (List.mem_range.2 ha)
    have other := List.nodup_cons.1 (List.nodup_middle.1 (e ▸ List.nodup_range))
    have none {s : List ℕ} (hs : F.lev a ∉ s) : (s.flatMap rows).filter (·.1 = F.lev a) = [] :=
      List.filter_eq_nil_iff.2 fun x hx => by
        obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
        simpa [(level hx).1] using ne_of_mem_of_not_mem hi hs
    rw [List.mem_append, not_or] at other
    simp [Removed.at, e, none other.1.1, none other.1.2, rows, ha, List.filter_map, Function.comp_def]

/-- The coordinates in block `k` play no role. -/
theorem hybrid_congr {q : ℕ} [NeZero q] {F F' : Fam n ι} (hl : F.lev = F'.lev)
    (hu : ∀ a, F.lev a < k → F.u a = F'.u a) :
    hybrid k q F = hybrid k q F' := by
  have : F.blocks k q = F'.blocks k q := by
    ext y a
    exact forall₂_congr fun i b => hl ▸ imp_congr_right fun e => by rw [hu b (e ▸ i.2)]
  ext1 Ω
  unfold hybrid Fam.given Fam.last
  rw [this, hl]

namespace Par

variable {P : Par} {B : Matrix (Fin P.n) (Fin P.n) ℝ} {F : Fam P.n ι} {H : Matrix ι ι ℝ} {i : ℕ} {e : ρ → ι}

theorem inv_iff (h : F.Lists i e) :
    P.Inv B F H i ↔ ((P.e i : ℝ) ^ 2 / 2) • (F.gram P.k B).submatrix e e ≤ sch e H := by
  obtain ⟨σ, rfl⟩ := h.equiv
  rw [sch_comp_equiv, Inv, ← submatrix_le_iff σ]
  rfl

theorem admAt_iff (h : F.Lists i e) (hH : H.PosDef) :
    P.AdmAt F H i ↔ ∀ a, P.low i ≤ √(distSq (sch e H) {b | F.pos (e b) < F.pos (e a)} a) := by
  obtain ⟨σ, rfl⟩ := h.equiv
  rw [sch_comp_equiv, AdmAt, ← σ.forall_congr_right]
  exact forall_congr' fun a => by
    rw [distSq_block σ.injective (posDef_sch Subtype.val_injective hH).posSemidef, ← σ.image_preimage {b | _ < _}]
    rfl

variable {F' : Fam P.n κ} {H' : Matrix κ κ ℝ} {e' : ρ → κ}

theorem Inv.mono (hi : P.Inv B F H i) (h : F.Lists i e) (h' : F'.Lists i e')
    (hg : (F'.gram P.k B).submatrix e' e' = (F.gram P.k B).submatrix e e) (le : sch e H ≤ sch e' H') :
    P.Inv B F' H' i := by
  rw [inv_iff h', hg]
  exact ((inv_iff h).1 hi).trans le

/-- PAPER. P04, after Definition 5.1: the condition on a basis of `Λ_i` is preserved if the Schur complement onto block
`i` does not decrease. -/
theorem AdmAt.mono (ha : P.AdmAt F H i) (h : F.Lists i e) (h' : F'.Lists i e') (hH : H.PosDef) (hH' : H'.PosDef)
    (hp : ∀ a, F'.pos (e' a) = F.pos (e a)) (le : sch e H ≤ sch e' H') : P.AdmAt F' H' i :=
  (admAt_iff h' hH').2 fun a => ((admAt_iff h hH).1 ha a).trans <| Real.sqrt_le_sqrt <|
    distSq_mono (posDef_sch h.inj hH).posSemidef le (by simp only [hp]; exact subset_rfl) a

theorem Inv.comap (hi : P.Inv B F H i) (σ : κ ≃ ι) : P.Inv B (F.comap σ) (H.submatrix σ σ) i :=
  hi.mono (((F.comap σ).lists_val i).comp σ.injective fun b _ => σ.surjective b) (Fam.lists_val ..) rfl
    (sch_submatrix ..).ge

theorem AdmAt.comap (ha : P.AdmAt F H i) (hH : H.PosDef) (σ : κ ≃ ι) : P.AdmAt (F.comap σ) (H.submatrix σ σ) i :=
  ha.mono (((F.comap σ).lists_val i).comp σ.injective fun b _ => σ.surjective b) (Fam.lists_val ..) hH
    (hH.submatrix σ.injective) (fun _ => rfl) (sch_submatrix ..).ge

end Par

end

/-! ## First properties of stored states -/

namespace State

variable {P : Par} {B : Matrix (Fin P.n) (Fin P.n) ℝ} {s : State ℝ P.n}

theorem Pre.f_pos (h : s.Pre B) : 1 ≤ s.f ∧ s.f ≤ P.n := by
  constructor
  · obtain ⟨a | a, e⟩ := h.fam.onto s.l le_rfl h.le_k
    exacts [a.pos, absurd e (h.above a).ne']
  · refine le_trans ?_ (h.fam.toValid.card_at (one_le_two.trans P.two_le_n) s.l)
    simpa using Fintype.card_le_of_injective (fun a : Fin s.f => (⟨.inl a, rfl⟩ : s.fam.At s.l))
      fun _ _ e => Sum.inl_injective (congrArg Subtype.val e)

theorem Pre.top (h : s.Pre B) (e : s.l = P.k) : s.f = 1 ∧ s.r = 0 :=
  ⟨le_antisymm (Fin.subsingleton_iff_le_one.1 ⟨fun a b => Sum.inl_injective (h.fam.top (.inl a) (.inl b) e e)⟩)
    h.f_pos.1, Nat.eq_zero_of_not_pos fun r => (h.fam.lev_le (.inr ⟨0, r⟩)).not_gt (e ▸ h.above _)⟩

theorem Pre.lists (h : s.Pre B) : s.fam.Lists s.l Sum.inl := Fam.lists_inl _ h.above

theorem lists_above (s : State ℝ P.n) {i : ℕ} (hi : s.l < i) :
    s.fam.Lists i (Sum.inr ∘ (Subtype.val : s.up.At i → _)) :=
  (s.up.lists_val i).inr _ hi.ne

theorem Pre.posDef_N (h : s.Pre B) : s.N.PosDef := posDef_sch Sum.inl_injective h.posDef

theorem Pre.posDef_gram (h : s.Pre B) : (s.gram B).PosDef := (h.fam.posDef_gram h.unit).submatrix Sum.inl_injective

theorem bee_zero {O : Oracle P.Query} : s.bee O 0 = s.bee₀ O := by simp [bee, bee₀, raised]

/-- (Schur bound) for block `l`. -/
theorem Pre.inv_N (h : s.Pre B) : ((P.e s.l : ℝ) ^ 2 / 2) • s.gram B ≤ s.N :=
  (Par.inv_iff h.lists).1 (h.inv _ le_rfl h.le_k)

theorem Pre.valid_famExt (h : s.Pre B) : s.famExt.From P.k (s.l - 1) := by
  have := h.one_le; have := h.le_k
  refine Fam.From.cons (by rw [Nat.sub_add_cancel h.one_le]; exact h.fam) (by omega) (one_le_two.trans P.two_le_n)
    (1 : Matrix _ _ ℤ) fun a b => ?_
  simp [dotProduct, one_apply]

theorem Pre.pred_lt (h : s.Pre B) (a) : s.l - 1 < s.fam.lev a :=
  (Nat.sub_one_lt_of_le h.one_le le_rfl).trans_le (h.fam.le_lev a)

theorem Pre.full_famExt (h : s.Pre B) : s.famExt.Completes P.k s.out := h.full.cons_one h.pred_lt

theorem gram_eq (hl : s.l ≠ P.k) :
    s.gram B = (Matrix.of s.u).map (↑) * (B * Bᵀ) * ((Matrix.of s.u).map (↑))ᵀ := Fam.gram_cons hl s.u B

theorem gram_famExt (hl : s.l - 1 ≠ P.k) : (s.famExt.gram P.k B).submatrix .inl .inl = B * Bᵀ := by
  refine (Fam.gram_cons hl _ B).trans ?_
  rw [show Matrix.of (1 : Matrix (Fin P.n) (Fin P.n) ℤ) = 1 from rfl, Matrix.map_one _ Int.cast_zero Int.cast_one,
    transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem Valid.posDef_root (h : s.Valid B) : (s.S * s.Sᵀ).PosDef :=
  (h.posDef_N.smul (by norm_num)).of_le h.root.1

theorem ext₀_eq {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] (s : State 𝕜 P.n) (x) :
    s.ext₀ x = fromBlocks (((P.e (s.l - 1) ^ 2 : ℚ) : 𝕜) • 1)
      (fromCols (((P.e (s.l - 1) / P.s : ℚ) : 𝕜) • (x * s.Sᵀ)) 0)
      (fromCols (((P.e (s.l - 1) / P.s : ℚ) : 𝕜) • (x * s.Sᵀ)) 0)ᵀ (s.raised (((P.κ : ℚ) : 𝕜) • (xᵀ * x))) := by
  have he := (Par.e_pos (P := P) (s.l - 1)).ne'
  have corner : ((P.e (s.l - 1) ^ 2 : ℚ) : 𝕜) * ((P.σ (s.l - 1))⁻¹ : ℚ) = (P.e (s.l - 1) / P.s : ℚ) := by
    rw [← Rat.cast_mul, Par.σ]
    congr 1
    field_simp
  have kappa : ((P.e (s.l - 1) / P.s : ℚ) : 𝕜) * ((P.σ (s.l - 1))⁻¹ : ℚ) = P.κ := by
    rw [← Rat.cast_mul, Par.σ, Par.κ]
    congr 1
    field_simp
  have column : (((P.e (s.l - 1) ^ 2 : ℚ) : 𝕜) • (1 : Matrix _ _ 𝕜)) * s.hat x =
      fromCols (((P.e (s.l - 1) / P.s : ℚ) : 𝕜) • (x * s.Sᵀ)) 0 := by
    rw [hat, mul_fromCols, Matrix.smul_mul, Matrix.one_mul, smul_smul, corner, Matrix.mul_zero]
  rw [ext₀, shear_conj, Matrix.mul_assoc, column, ← column, transpose_mul, transpose_smul, transpose_one, column,
    raised, hat, transpose_fromCols, fromRows_mul_fromCols, ← kappa]
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, transpose_mul, transpose_transpose,
    Matrix.mul_assoc, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero]

/-- The blocks of `H[x]` (Appendix A.2, Operations). -/
theorem ext_eq {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] (B : Matrix (Fin P.n) (Fin P.n) 𝕜) (s : State 𝕜 P.n) (x) :
    s.ext B x = fromBlocks (((P.e (s.l - 1) ^ 2 : ℚ) : 𝕜) • (B * Bᵀ))
      (fromCols (((P.e (s.l - 1) / P.s : ℚ) : 𝕜) • (B * x * s.Sᵀ)) 0)
      (fromCols (((P.e (s.l - 1) / P.s : ℚ) : 𝕜) • (B * x * s.Sᵀ)) 0)ᵀ (s.raised (((P.κ : ℚ) : 𝕜) • (xᵀ * x))) := by
  simp only [ext, ext₀_eq, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, transpose_one, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, mul_fromCols,
    transpose_fromCols, fromRows_mul, transpose_smul, transpose_mul, Matrix.mul_assoc, smul_zero]

end State

end QL.P04
