/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Lattice.Given.Basic
public import QL.Lattice.Filtration.Polygon
public import QLStatement.Base.Tie.Text.Calls
public import PaperDetails.P01.ListDecoding

/-! # The canonical filtration in coordinates and the filtration oracle

Paper 1, Definition 9.10 and Lemma 11.6. -/

public section

namespace QL

open Euclid

variable {r : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
/-- The canonical filtration `[X_0, …, X_s]` of `ℤ^r` with the Gram matrix `G`. -/
@[expose] noncomputable def filtrationOf (G : Matrix (Fin r) (Fin r) ℚ) : List (Submodule ℤ (Fin r → ℤ)) :=
  if h : IsDiscreteLattice (latOf (vecsOf G) ⊤) then
    (List.range ((degree h).len + 1)).map fun i => (term h i).comap (latticePoint (vecsOf G))
  else []

/-- In every basis with the Gram matrix `G`, `filtrationOf G` gives the terms of the canonical filtration. -/
theorem IsGram.map_filtrationOf {G : Matrix (Fin r) (Fin r) ℚ} {b : Fin r → F} (h : IsGram G b) :
    (filtrationOf G).map (latOf b) = terms (h.isLat ⊤) := by
  have hv := isGram_vecsOf h.posDef
  obtain ⟨f, hW, hf⟩ := exists_isometry hv.linearIndependent (hv.gram_eq.trans h.gram_eq.symm)
  let e := isoLinearImage (hv.isLat ⊤) hf (hW ⊤ ▸ h.isLat ⊤)
  rw [show terms (h.isLat ⊤) = terms (hW ⊤ ▸ h.isLat ⊤ : IsDiscreteLattice (linearImage f _)) by congr 1; simp [hW],
    filtrationOf, dite_eq_left (hv.isLat ⊤), terms, ← e.len_eq, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, ← hW, latOf, Submodule.map_comap_eq_self, term, term, ← e.map_term]
  · rfl
  exact ((degree _).term i).2.le.trans (Submodule.map_top _).le

theorem Given.Realizes.map_filtration {q : Given r} {b : Fin r → F} {Λ ζ} (h : q.Realizes b Λ ζ)
    (hΛ : IsDiscreteLattice Λ) :
    (filtrationOf q.G).map (latOf b) = terms hΛ := by
  obtain rfl := h.lat_eq
  exact h.map_filtrationOf

/-- The answer to a query is its canonical filtration. -/
@[expose] def filtAns : AllowedAnswers filtSig := fun x Y => Y = filtrationOf x.q.G

theorem askFiltration_sure {q : Given r} {b : Fin r → F} (h : IsGram q.G b) (n : ℕ) (W : Submodule ℤ (Fin r → ℤ)) :
    (askFiltration n q W).Sure filtAns fun Y => Y.map (latOf b) = terms (h.isLat W) := by
  rintro _ ⟨_, rfl, rfl⟩
  have := (h.basisOf W).map_filtrationOf
  simp only [List.map_map, Function.comp_def, latOf_map_vecMul]
  refine this.trans ?_
  congr 1
  simp [latOf_basisOf_top]

theorem askFiltration_asked {q : Given r} {n : ℕ} {W : Submodule ℤ (Fin r → ℤ)} {ans : AllowedAnswers filtSig}
    {x : FiltQuery} (h : (askFiltration n q W).Asked ans x) : x = ⟨n, _, q.sub W⟩ :=
  h.elim id fun ⟨_, _, h⟩ => h.elim

private theorem exists_getLast {α : Type} (y : ℕ → α) (p : α × α → Bool) (s : ℕ) :
    ∃ i ≤ s, (i = 0 ∨ 1 ≤ i ∧ p (y (i - 1), y i)) ∧ (∀ j, i ≤ j → j < s → ¬p (y j, y (j + 1))) ∧
      (((((List.range s).map fun i => (y i, y (i + 1))).filter p).map Prod.snd).getLast?).getD (y 0) = y i := by
  induction s with
  | zero => simp
  | succ s ih =>
    obtain ⟨i, h1, h2, h3, h4⟩ := ih
    by_cases hp : p (y s, y (s + 1))
    · exact ⟨s + 1, le_rfl, .inr ⟨by omega, hp⟩, by omega, by simp [List.range_succ, hp]⟩
    · exact ⟨i, by omega, h2, fun j le lt => (Nat.lt_succ_iff_lt_or_eq.1 lt).elim (h3 j le) (· ▸ hp),
        by simpa [List.range_succ, hp] using h4⟩

variable {G : Matrix (Fin r) (Fin r) ℚ} {b : Fin r → F} (h : IsGram G b) {a : ℕ} {L : ℚ} {l : ℝ}
include h

/-- P01 Lemma 11.6 (a): `nd W` and `λ` compare as `(det G)^a` and `L^(rk W)`, for the Gram matrix `G` of `W ≠ 0` and
`L = λ^(2a)`. -/
theorem IsGram.nd_lt_iff (hr : 1 ≤ r) (ha : 1 ≤ a) (hl : 0 < l) (hL : l ^ (2 * a) = L) :
    (normalizedDet (latOf b ⊤) < l ↔ G.det ^ a < L ^ r) ∧ (normalizedDet (latOf b ⊤) = l ↔ G.det ^ a = L ^ r) ∧
      (l < normalizedDet (latOf b ⊤) ↔ L ^ r < G.det ^ a) := by
  have e : latticeRank (latOf b ⊤) = r := by simp [h.rk_latOf]
  obtain ⟨h1, h2⟩ := (h.isLat ⊤).nd_le_iff_pow ((h.isLat ⊤).rk_eq_zero_iff.not.1 (by omega)) hl ha
  rw [h.covol_top_sq, hL, e, ← Rat.cast_pow, ← Rat.cast_pow, Rat.cast_le] at h1 h2
  exact ⟨lt_iff_lt_of_le_iff_le h2, by rw [le_antisymm_iff, le_antisymm_iff, h1, h2], lt_iff_lt_of_le_iff_le h1⟩

theorem IsGram.along_pair {p : TermPair r} (hs : IsSaturated (latOf b p.1) (latOf b p.2)) :
    latticeRank (quotientLattice (latOf b p.1) (latOf b p.2)) = p.rank ∧
      covolume (quotientLattice (latOf b p.1) (latOf b p.2)) ^ 2 = p.det G := by
  have hr := hs.rk_along_add (h.isLat _)
  rw [h.rk_latOf, h.rk_latOf] at hr
  refine ⟨(Nat.sub_eq_of_eq_add hr.symm).symm, ?_⟩
  rw [TermPair.det, Rat.cast_div, ← h.covol_sq, ← h.covol_sq, hs.covol_eq_mul (h.isLat _), ← div_pow,
    mul_div_cancel_left₀ _ (h.isLat _).covol_pos.ne']

/-- P01 Lemma 11.6 (a) for a quotient of `W₁ ⊊ W₂`. -/
theorem IsGram.stepLe_iff {W₁ W₂ : Submodule ℤ (Fin r → ℤ)} (hs : IsSaturated (latOf b W₁) (latOf b W₂)) (hne : W₁ ≠ W₂)
    (ha : 1 ≤ a) (hl : 0 < l) (hL : l ^ (2 * a) = L) :
    StepLe G a L W₁ W₂ ↔ normalizedDet (quotientLattice (latOf b W₁) (latOf b W₂)) ≤ l := by
  have h2 := h.isLat W₂
  have hA := hs.isLat_along h2
  have h0 : quotientLattice (latOf b W₁) (latOf b W₂) ≠ ⊥ := fun e => hne (h.latOf_injective (congrArg Subtype.val
    ((degree h2).eq_of_le_of_rk_eq (a := ⟨_, hs⟩) le_top (by simpa [hA.rk_eq_zero_iff.2 e] using! hs.rk_along_add h2))))
  obtain ⟨e, e'⟩ := h.along_pair (p := (W₁, W₂)) hs
  rw [(hA.nd_le_iff_pow h0 hl ha).1, hL, e, e', StepLe]
  norm_cast

variable {X : Submodule ℤ F} {hX : IsDiscreteLattice X} {Y : List (Submodule ℤ (Fin r → ℤ))}
  (hY : Y.map (latOf b) = terms hX) {i : ℕ}
include hY

omit h in
theorem latOf_term {W} (hW : Y[i]? = some W) : i ≤ (degree hX).len ∧ latOf b W = term hX i := by
  have := congrArg (·[i]?) hY
  simp only [List.getElem?_map, hW, terms, Option.map_some, eq_comm (a := some _), Option.map_eq_some_iff,
    List.getElem?_eq_some_iff, List.length_range, List.getElem_range] at this
  obtain ⟨_, ⟨h, rfl⟩, e⟩ := this
  exact ⟨Nat.le_of_lt_succ h, e.symm⟩

omit h in
theorem length_termPairs : (termPairs Y).length = (degree hX).len := by
  simpa [termPairs, terms] using! congrArg (·.length - 1) hY

/-- The pair number `i` is `(M_i, M_(i+1))`, and `α_(i+1)^(2g)` is rational. -/
theorem IsGram.termPairs_spec {p : TermPair r} (hp : (termPairs Y)[i]? = some p) :
    i < (degree hX).len ∧ latOf b p.1 = term hX i ∧ latOf b p.2 = term hX (i + 1) ∧ 1 ≤ p.rank ∧
      stepNd hX (i + 1) ^ (2 * p.rank) = p.det G := by
  rw [termPairs, List.getElem?_zip_eq_some, List.getElem?_tail] at hp
  obtain ⟨⟨-, e1⟩, hi, e2⟩ := And.intro (latOf_term hY hp.1) (latOf_term hY hp.2)
  have hlt := (degree hX).term_lt_term i.lt_succ_self hi
  obtain ⟨e, e'⟩ := h.along_pair (p := p) (e1 ▸ e2 ▸ Sat.isSaturated_of_le hlt.le)
  refine ⟨hi, e1, e2, Nat.sub_pos_of_lt ?_, ?_⟩
  · rw [← h.rk_latOf, ← h.rk_latOf, e1, e2]
    exact (degree hX).rk_strictMono hlt
  · rw [pow_mul', ← e, ← e', e1, e2, ← (isLat_along_term hX i.le_succ).nd_pow]
    rfl

omit h hY in
open Classical in
private theorem belowOf_compared : belowOf Y (compared G a L Y) =
    ((((termPairs Y).filter fun p => StepLe G a L p.1 p.2).map Prod.snd).getLast?).getD ⊥ := by
  have tail : Y.tail = (termPairs Y).map Prod.snd := (List.map_snd_zip (by simp)).symm
  rw [belowOf, compared, tail, List.zip_map', List.filter_map, List.map_map]
  exact congr((List.map _ (List.filter $(funext fun _ => decide_eq_decide.2 .rfl) _)).getLast?.getD ⊥)

omit hY in
/-- P01 Lemma 11.6 (b): `belowOf` computes `X^{≤ λ}` from the canonical filtration of `X`. -/
theorem IsGram.latOf_belowOf {X : Submodule ℤ F} (hX : IsDiscreteLattice X) {Y : List (Submodule ℤ (Fin r → ℤ))}
    (hY : Y.map (latOf b) = terms hX) (ha : 1 ≤ a) (hl : 0 < l) (hL : l ^ (2 * a) = L) :
    latOf b (belowOf Y (compared G a L Y)) = below hX l := by
  classical
  rw [belowOf_compared]
  let y (i : ℕ) := (term hX i).comap (latticePoint b)
  have hc (W) : (latOf b W).comap (latticePoint b) = W := Submodule.comap_map_eq_of_injective h.latticePoint_injective W
  have hy (i) (hi : i ≤ (degree hX).len) : latOf b (y i) = term hX i := by
    obtain ⟨W, -, e⟩ := List.mem_map.1 (hY ▸ List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hi)) :
      term hX i ∈ Y.map (latOf b))
    simp only [y, ← e, hc]
  obtain rfl : Y = (List.range ((degree hX).len + 1)).map y := by
    simpa [terms, Function.comp_def, hc] using congrArg (List.map (Submodule.comap (latticePoint b))) hY
  have hp (i) (hi : i < (degree hX).len) : StepLe G a L (y i) (y (i + 1)) ↔ stepNd hX (i + 1) ≤ l := by
    have hlt := (degree hX).term_lt_term i.lt_succ_self hi
    rw [h.stepLe_iff _ _ ha hl hL, hy _ hi.le, hy _ hi, stepNd, Nat.add_sub_cancel]
    · rw [hy _ hi.le, hy _ hi]
      exact Sat.isSaturated_of_le hlt.le
    · exact fun e => hlt.ne (Sat.ext (by rw [← term, ← term, ← hy _ hi.le, ← hy _ hi, e]))
  obtain ⟨i, h1, h2, h3, h4⟩ := exists_getLast y (fun p => StepLe G a L p.1 p.2) (degree hX).len
  have e0 : y 0 = ⊥ := h.latOf_eq_bot_iff.1 (hy 0 (Nat.zero_le _))
  have ez : (List.map y (List.range ((degree hX).len + 1))).zip (List.map y (List.range ((degree hX).len + 1))).tail =
      (List.range (degree hX).len).map fun i => (y i, y (i + 1)) := List.ext_getElem (by simp) (by simp)
  rw [termPairs, ez, ← e0, h4, hy i h1, eq_comm]
  refine below_eq_term hX hl ⟨h2.imp_right fun h5 => ⟨h1, ?_⟩, fun j hj => ?_⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h5.1
    simpa [hp i h1] using h5.2
  · obtain _ | j := j
    · exact i.zero_le
    · obtain ⟨lt, le⟩ := hj.resolve_left j.succ_ne_zero
      exact not_lt.1 fun h5 => h3 j (Nat.le_of_lt_succ h5) lt (by simpa using (hp j lt).2 le)

end QL
