/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Counts.Theorems.ExactTheoremA
import QL.Algo.Lattice.Given.Sizes
public import QL.P01.Exact.Query
public import QL.Complexity.Class
import QL.Algo.Lattice.Basis.Poly
import QL.Poly.Tactic.Reuse.Keep
import QL.Lattice.Module.Filtration

/-! # Membership in NP ∩ coNP (Corollary 24.9) -/

public section

namespace QL

open Module Euclid Machine Promise

/-! ## The two sets and the two tests -/

/-- A module lattice is given by the Gram matrix of a `ℤ`-basis and the matrix of `ζ` (text after Definition 9.3). -/
@[expose] def ModGram : Type := Σ r, Given r

/-- The rank is not written. -/
instance : Enc ModGram := ⟨fun p => enc p.2⟩

/-- The ring degree is the least `n` with `ζ ^ n = -1`. -/
@[expose] def Given.query {r : ℕ} (q : Given r) : FiltQuery :=
  ⟨q.ringDegree, r, q⟩

theorem Given.Valid.query_eq {r n k : ℕ} {q : Given r} (h : q.Valid n k) (hk : 1 ≤ k) : q.query = ⟨n, r, q⟩ := by
  rw [Given.query, h.ringDegree_eq hk]

/-- The data give a module lattice whose rank `k` satisfies `B`; the lattices in inputs are nonzero. -/
@[expose] def ModGram.HasRank (B : ℕ → Prop) (p : ModGram) : Prop := ∃ n k, p.2.Valid n k ∧ 1 ≤ k ∧ B k

theorem ModGram.hasRank_iff {B : ℕ → Prop} {p : ModGram} :
    p.HasRank B ↔ (p.2.query.Valid ∧ 1 ≤ p.2.query.k) ∧ B p.2.query.k := by
  refine ⟨fun ⟨n, k, h, a, b⟩ => ?_, fun h => ⟨_, _, h.1.1, h.1.2, h.2⟩⟩
  obtain ⟨c, hc⟩ := h.pow_two
  have e : FiltQuery.k ⟨n, _, p.2⟩ = k := Nat.div_eq_of_eq_mul_left (hc ▸ Nat.two_pow_pos c) h.rank_eq
  rw [h.query_eq a, FiltQuery.Valid, e]
  exact ⟨⟨h, a⟩, b⟩

/-- The triples `(Λ, j, λ²)` with `Λ` of rank at most `k₀`, `1 ≤ j ≤ rk Λ` and `λ² > 0`. -/
@[expose] def TripleLe (k₀ : ℕ) (p : ModGram × ℕ × ℚ) : Prop :=
  p.1.HasRank (· ≤ k₀) ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ p.1.1 ∧ 0 < p.2.2

theorem ModGram.HasRank.posDef {B : ℕ → Prop} {p : ModGram} (h : p.HasRank B) : p.2.G.PosDef :=
  have ⟨_, _, h, _⟩ := h; h.posDef

private theorem not_hasRank {B : ℕ → Prop} : ¬ModGram.HasRank B ⟨0, 0, 0⟩ := fun ⟨_, _, h, pos, _⟩ =>
  nomatch h.one_le pos

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X W : Submodule ℤ F}
  {r i j : ℕ} {G : Matrix (Fin r) (Fin r) ℚ} {b : Fin r → F}

/-- `nd_j Λ ≤ λ` if and only if `(covol P)² ≤ (λ²) ^ rk P` (proof of Corollary 24.9). -/
theorem Euclid.ndj_le_iff_covol (h : IsDiscreteLattice X) (h₁ : latticeRank (term h i) < j)
    (h₂ : j ≤ latticeRank (term h (i + 1))) {l : ℝ} (hl : 0 < l) : successiveNormalizedDet X j ≤ l ↔
      Euclid.covolume (quotientLattice (term h i) (term h (i + 1))) ^ 2 ≤
        (l ^ 2) ^ latticeRank (quotientLattice (term h i) (term h (i + 1))) := by
  have hP := isLat_along_term h i.le_succ
  have ranks : latticeRank (quotientLattice (term h i) (term h (i + 1))) + latticeRank (term h i) =
      latticeRank (term h (i + 1)) :=
    (Sat.isSaturated_of_le ((degree h).term_mono i.le_succ)).rk_along_add (h.mono ((degree h).term (i + 1)).2.le)
  rw [ndj_eq_stepNd h h₁ h₂]
  simpa [stepNd] using (hP.nd_le_iff_pow (hP.rk_eq_zero_iff.not.1 (fun e => by rw [e] at ranks; omega)) hl le_rfl).1

/-- The test `(covol P)² ≤ (λ²) ^ rk P` is passed. -/
@[expose] def QuotLe (G : Matrix (Fin r) (Fin r) ℚ) (j : ℕ) (L : ℚ) (Y : List (Submodule ℤ (Fin r → ℤ))) : Prop :=
  ∃ p ∈ (Y.zip Y.tail).find? fun p => finrank ℤ p.1 < j ∧ j ≤ finrank ℤ p.2,
    (gramOf G p.2).det / (gramOf G p.1).det ≤ L ^ (finrank ℤ p.2 - finrank ℤ p.1)

theorem quotText_sure {S : Interface} {ans : AllowedAnswers S} {L : ℚ} (Y) :
    (quotText G j L Y).Sure ans fun b => b ↔ QuotLe G j L Y := by
  refine .step_bind ?_
  split
  · next none => exact .pure (by rw [QuotLe, none]; simp)
  · next p found => exact .step_bind (.step (by rw [QuotLe, found]; simp))

/-- The test on the canonical filtration decides `nd_j Λ ≤ λ`: the number on the left of the test is `(covol P)²`,
the exponent on the right is `rk P`. -/
theorem IsGram.quotLe_iff (h : IsGram G b) (h₁ : 1 ≤ j) (h₂ : j ≤ r) {L : ℚ} (hL : 0 < L) :
    QuotLe G j L (filtrationOf G) ↔ successiveNormalizedDet (latOf b ⊤) j ≤ √L := by
  have hY := h.map_filtrationOf
  have hL' : (0 : ℝ) < L := mod_cast hL
  have key {i : ℕ} {p : TermPair r} (hp : (termPairs (filtrationOf G))[i]? = some p)
      (below : finrank ℤ p.1 < j) (above : j ≤ finrank ℤ p.2) :
        successiveNormalizedDet (latOf b ⊤) j ≤ √L ↔ p.det G ≤ L ^ p.rank := by
    obtain ⟨-, e₁, e₂, -⟩ := h.termPairs_spec hY hp
    obtain ⟨rank, covol⟩ := h.along_pair (p := p) (e₁ ▸ e₂ ▸ Sat.isSaturated_of_le ((degree _).term_mono i.le_succ))
    rw [← h.rk_latOf, e₁] at below
    rw [← h.rk_latOf, e₂] at above
    rw [ndj_le_iff_covol _ below above (Real.sqrt_pos.2 hL'), ← e₁, ← e₂, rank, covol, Real.sq_sqrt hL'.le,
      ← Rat.cast_pow, Rat.cast_le]
  have found {p} (hp : (termPairs (filtrationOf G)).find? (fun p => finrank ℤ p.1 < j ∧ j ≤ finrank ℤ p.2) = some p) :
      successiveNormalizedDet (latOf b ⊤) j ≤ √L ↔ p.det G ≤ L ^ p.rank :=
    have between : finrank ℤ p.1 < j ∧ j ≤ finrank ℤ p.2 := by simpa using List.find?_some hp
    (List.getElem?_of_mem (List.mem_of_find?_eq_some hp)).elim fun _ hp => key hp between.1 between.2
  refine ⟨fun ⟨p, hp, le⟩ => (found hp).2 le, fun le => ?_⟩
  obtain ⟨i, hi, below, above⟩ :=
    (degree (h.isLat ⊤)).exists_term_of_le h₁ (h₂.trans_eq (by simp [h.rk_latOf]))
  obtain ⟨p, hp⟩ : ∃ p, (termPairs (filtrationOf G))[i]? = some p :=
    ⟨_, List.getElem?_eq_getElem (hi.trans_eq (length_termPairs hY).symm)⟩
  obtain ⟨-, e₁, e₂, -⟩ := h.termPairs_spec hY hp
  replace below : finrank ℤ p.1 < j := by rwa [← h.rk_latOf, e₁]
  replace above : j ≤ finrank ℤ p.2 := by rwa [← h.rk_latOf, e₂]
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
    (p := fun p : TermPair r => finrank ℤ p.1 < j ∧ j ≤ finrank ℤ p.2)).2
      ⟨p, List.mem_of_getElem? hp, decide_eq_true ⟨below, above⟩⟩)
  exact ⟨q, hq, (found hq).1 le⟩

/-- `Λ` is semistable if and only if the chain is `0 ⊊ Λ` (proof of Corollary 24.9). -/
theorem IsGram.semistable_iff (h : IsGram G b) : filtrationOf G = [⊥, ⊤] ↔ Semistable (latOf b ⊤) := by
  rw [← (List.map_injective_iff.2 h.latOf_injective).eq_iff, h.map_filtrationOf, (h.isLat ⊤).semistable_iff,
    ← Degree.len_eq_one_iff, terms]
  refine ⟨fun e => by simpa using congrArg List.length e, fun e => ?_⟩
  have := (degree (h.isLat ⊤)).term_len
  rw [e] at this ⊢
  exact congrArg₂ (fun a b => [a, b]) (h.latOf_eq_bot_iff.2 rfl).symm (congrArg Subtype.val this)

/-- If `Λ ≠ 0` is not semistable, `Y₁` is a nonzero saturated submodule with `nd Y₁ < nd Λ`. -/
private theorem Euclid.IsModLat.nd_term_one_lt {n k : ℕ} {ζ : F ≃ₗᵢ[ℝ] F} (h : IsModLat n k X ζ) (h₀ : X ≠ ⊥)
    (hs : ¬Semistable X) : term h.isLat 1 ≠ ⊥ ∧ IsSaturated (term h.isLat 1) X ∧ IsSubmod ζ (term h.isLat 1) X ∧
      normalizedDet (term h.isLat 1) < normalizedDet X := by
  obtain ⟨⟨-, ne, least⟩, -⟩ := isDestabilizing_term_one h.isLat h₀
  refine ⟨ne, ((degree _).term 1).2, h.isSubmod_term 1, not_le.1 fun le => hs ⟨h₀, ?_⟩⟩
  exact (h.isLat.minNormalizedDet_le le_rfl h₀).antisymm (le.trans_eq least)

/-- Such a sublattice is a witness. -/
private theorem Euclid.IsDiscreteLattice.not_semistable (h : IsDiscreteLattice X) (hW : W ≤ X) (h₀ : W ≠ ⊥)
    (lt : normalizedDet W < normalizedDet X) :
    ¬Semistable X :=
  fun hs => lt.not_ge (hs.2.ge.trans (h.minNormalizedDet_le hW h₀))

/-- PAPER. Text after Corollary 24.9: if a module lattice `Λ ≠ 0` is not semistable, the first nonzero term `Y₁` of its
canonical filtration is a saturated submodule with `nd Y₁ < nd Λ`; such a sublattice is a witness. -/
theorem Euclid.IsModLat.first_term_witness {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Λ : Submodule ℤ F} {n k s : ℕ} {ζ : F ≃ₗᵢ[ℝ] F} {Y : ℕ → Submodule ℤ F}
    (h : IsModLat n k Λ ζ) (h₀ : Λ ≠ ⊥) (hY : IsCanonical Λ Y s) :
    (¬Semistable Λ → Y 1 ≠ ⊥ ∧ IsSaturated (Y 1) Λ ∧ IsSubmod ζ (Y 1) Λ ∧ normalizedDet (Y 1) < normalizedDet Λ) ∧
      ∀ W ≤ Λ, W ≠ ⊥ → normalizedDet W < normalizedDet Λ → ¬Semistable Λ := by
  obtain ⟨rfl, terms⟩ := (isCanonical_iff h.isLat).1 hY
  exact ⟨fun hs => terms 1 (h.isLat.len_pos h₀) ▸ h.nd_term_one_lt h₀ hs, fun _ => h.isLat.not_semistable⟩

/-- The test `W ≠ 0` and `nd W < nd Λ` on rational numbers. -/
@[expose] def Denser (G : Matrix (Fin r) (Fin r) ℚ) (W : Submodule ℤ (Fin r → ℤ)) : Prop :=
  W ≠ ⊥ ∧ (gramOf G W).det ^ r < G.det ^ finrank ℤ W

theorem IsGram.denser_iff (h : IsGram G b) {W : Submodule ℤ (Fin r → ℤ)} :
    Denser G W ↔ latOf b W ≠ ⊥ ∧ normalizedDet (latOf b W) < normalizedDet (latOf b ⊤) := by
  rw [Denser, ne_eq, ne_eq, h.latOf_eq_bot_iff]
  refine and_congr_right fun h₀ => ?_
  have hW : finrank ℤ W ≠ 0 := h.rk_latOf W ▸ (h.isLat W).rk_eq_zero_iff.not.2 (h.latOf_eq_bot_iff.not.2 h₀)
  have hr : latticeRank (latOf b ⊤) = r := by simp [h.rk_latOf]
  have h₁ : r ≠ 0 := (hW.bot_lt.trans_le (finrank_le_dim W)).ne'
  rw [← Rat.cast_lt (K := ℝ), Rat.cast_pow, Rat.cast_pow, ← h.covol_sq, ← h.covol_top_sq, ← (h.isLat W).nd_pow,
    ← (h.isLat ⊤).nd_pow, hr, h.rk_latOf, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    show r * (2 * finrank ℤ W) = finrank ℤ W * (2 * r) by ring,
    pow_lt_pow_iff_left₀ (h.isLat W).nd_pos.le (h.isLat ⊤).nd_pos.le (by positivity)]

end

section
variable {Γ : Ctx} {p : Γ.ι → ModGram}

private theorem Poly.gramData (h : Poly Γ p) : Poly Γ fun i => (p i).2 := h

theorem Poly.given_query {r : Γ.ι → ℕ} {q : ∀ i, Given (r i)} (h : Poly Γ q) : Poly Γ fun i => (q i).query :=
  filtQuery_mk h.given_ringDegree h

private theorem Poly.hasRank {B : ℕ → Prop} (hq : Poly Γ fun i => (p i).2.query) (hB : Poly (.of ℕ) B) :
    Poly Γ fun i => (p i).HasRank B :=
  ((hq.filtQuery_valid.and' (by poly [un_filtQuery_k])).and' (hB.call hq.un_filtQuery_k.toPoly)).congr_iff fun _ =>
    ModGram.hasRank_iff.symm

/-- The rank is read off the Gram matrix. -/
private instance : Dec ModGram := ⟨fun v => ⟨v.hd.items.length, dec v⟩, fun ⟨r, q⟩ =>
  have key (m) (e : m = r) : (⟨m, dec (enc q)⟩ : Σ r, Given r) = ⟨r, q⟩ := by subst e; rw [Dec.dec_enc]
  key _ (Common.length_items_enc q.G)⟩

private theorem polyDec_modGram : PolyDec Γ fun _ => ModGram :=
  have hr : PolyEnum (Γ.all fun _ => BinaryTree) fun p => Fin p.2.1.hd.items.length := by poly
  have h := PolyDec.matrix hr hr .rat
  Poly.given_mk (h.app Poly.var.val_hd) (h.app Poly.var.val_tl)

end

private theorem Feas.quotText {Γ : Ctx} {r j : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ} {L : Γ.ι → ℚ}
    {Y : ∀ i, List (Submodule ℤ (Fin (r i) → ℤ))} (hG : Poly Γ G) (hj : Poly Γ j) (hL : Poly Γ L) (hY : Poly Γ Y) :
    Brisk Γ (S := fun _ => noInterface) (fun _ => ⊤) fun i => quotText (G i) (j i) (L i) (Y i) := by
  refine .step_option (by poly) (.pure (.const false)) ?_
  enter p hp found
  keep covolume : Poly _ fun i => (gramOf (G i) (p i).2).det / (gramOf (G i) (p i).1).det := by poly
  exact .step _ (by poly)

/-- The term `Y₁` passes the test. -/
theorem ModGram.HasRank.denser_first {B : ℕ → Prop} {p : ModGram} (h : p.HasRank B) (hs : ¬Semistable p.2.lat) :
    ∃ Y₁, (filtrationOf p.2.G)[1]? = some Y₁ ∧ Denser p.2.G Y₁ := by
  obtain ⟨n, k, h, hk, -⟩ := h
  have hb := h.realizes
  have hΛ := hb.isModLat h
  have h₀ : p.2.lat ≠ ⊥ := hΛ.isLat.rk_eq_zero_iff.not.1 (hΛ.rk_eq ▸ (Nat.mul_pos hk hΛ.pos).ne')
  obtain ⟨a, -, -, c⟩ := hΛ.nd_term_one_lt h₀ hs
  have hY := hb.map_filtrationOf
  have hl : 1 ≤ (degree (hb.isLat ⊤)).len :=
    Nat.pos_of_ne_zero fun e => h₀ (congrArg Subtype.val ((degree _).len_eq_zero_iff.1 e)).symm
  have first := List.getElem?_eq_getElem (l := filtrationOf p.2.G) (i := 1)
    (Nat.lt_of_sub_pos (hl.trans_eq ((length_termPairs hY).symm.trans (by simp [termPairs]))))
  exact ⟨_, first, hb.denser_iff.2 ((latOf_term hY first).2 ▸ ⟨a, c⟩)⟩

open Classical in
/-- In every rank, `Y₁` is a witness of polynomial length, checked in polynomial time, that `Λ` is not semistable. -/
theorem isVerifier_denser : ∃ V C c,
    (ofLanguage fun s => ∃ p : ModGram, (p.HasRank ⊤ ∧ ¬Semistable p.2.lat) ∧ s = bitsOf p).InNPBy V C c ∧
      ∀ (p : ModGram) W, MapsBy V C (bitsOf p, bitsOf W) (.pure (decide (p.HasRank ⊤ ∧ Denser p.2.G W))) := by
  obtain ⟨φ, read, same, spelled⟩ := exists_reader (L := fun p : ModGram => p.HasRank ⊤ ∧ ¬Semistable p.2.lat)
    polyDec_modGram ⟨0, 0, 0⟩ (not_hasRank ·.1)
  have hG := Given.poly_G read.gramData
  have hr := hG.enum_of_matrix
  obtain ⟨m, hm, chain⟩ := (Small.filtrationOf (Γ := (Ctx.of _).sub fun s => (φ s).HasRank ⊤) hG.weakenSub
    fun s => s.2.posDef).of_sub (Γ := .of _) (α := fun s => List (Submodule ℤ (Fin (φ s).1 → ℤ)))
      (P := fun s Y => Y = filtrationOf (φ s).2.G)
  have test : Poly ((Ctx.of _).all fun s => Submodule ℤ (Fin (φ s).1 → ℤ)) fun p => Denser (φ p.1).2.G p.2.1 :=
    (Poly.var.eq (Poly.weaken (.zbot (.pi_zero hr (.const 0))))).not.and'
      ((((Poly.const 1).det (hG.weaken.gramOf .var)).rat_pow hr.un.weaken).rat_lt
        (((Poly.const 1).det hG).weaken.rat_pow Poly.var.un_zrank))
  have module : Poly (.of _) fun s => (φ s).HasRank ⊤ :=
    read.gramData.given_query.share fun query => query.hasRank .true
  obtain ⟨V, C, c, h⟩ := exists_checker (A := ofLanguage fun s => (φ s).HasRank ⊤ ∧ ¬Semistable (φ s).2.lat)
    (t := fun s W => .pure (decide ((φ s).HasRank ⊤ ∧ Denser (φ s).2.G W)))
    (R := fun s W => (φ s).HasRank ⊤ ∧ Denser (φ s).2.G W) (.intSub hr.un)
    (.pure (module.weaken.and' test).decide) (fun _ _ => .pure decide_eq_true_iff)
      (hm.le (.call Poly.given.val))
    (fun s ⟨h, ns⟩ => have ⟨Y, hY, d⟩ := h.denser_first ns
      ⟨Y, (leafCount_le_of_mem (List.mem_of_getElem? hY)).trans (chain _ _ ⟨h, rfl⟩), h, d⟩)
    fun s no W ⟨h, d⟩ => have hb := isGram_vecsOf h.posDef
      no ⟨h, (hb.isLat ⊤).not_semistable (latOf_mono le_top) (hb.denser_iff.1 d).1 (hb.denser_iff.1 d).2⟩
  refine ⟨_, C, c, same ▸ (h C le_rfl).1, fun p => ?_⟩
  have runs := ((h C le_rfl).2 (bitsOf p)).1
  rwa [spelled] at runs

/-! ## Corollary 24.9 from Corollary 24.8 and Theorem A (b) -/

section

variable {α : Type} [Enc α] {x : α → FiltQuery} {A : α → Prop} {k₀ : ℕ}
  (hx : Poly (.of α) x) (hv : ∀ a, A a → ((x a).Valid ∧ 1 ≤ (x a).k) ∧ (x a).k ≤ k₀)
include hx hv

/-- Proof of 24.9: the witness consists of the canonical filtration and of a string `π` as in Corollary 24.8; as `k ≤
k₀` and `2kn ≤ β`, it has `poly(β)` bits. -/
private theorem exists_short : ∃ m, PBd (.of α) m ∧ ∀ a (ha : A a), ∃ π,
    leafCount (filtrationOf (x a).q.G, π) ≤ m a ∧ (hv a ha).1.1.Verify (filtrationOf (x a).q.G) π := by
  obtain ⟨C, cert⟩ := exists_certificate
  obtain ⟨m, hm, chain⟩ := (Small.filtrationOf (Γ := (Ctx.of α).sub A) (Given.poly_G (FiltQuery.poly_q hx)).weakenSub
    fun a => (hv _ a.2).1.1.posDef).of_sub (Γ := .of α) (α := fun a => (x a).Chain)
      (P := fun a Y => Y = filtrationOf (x a).q.G)
  refine ⟨_, hm.add ((hx.leafCount.pow (C * k₀ ^ 2)).mul (hx.leafCount.pow C)), fun a ha => ?_⟩
  obtain ⟨⟨h, hk⟩, hk₀⟩ := hv a ha
  have base : 2 * (x a).k * (x a).n ≤ leafCount (x a) := by
    rw [mul_assoc, ← h.rank_eq, two_mul]
    exact (add_le_add (rows_le_leafCount (x a).q.G) (rows_le_leafCount (x a).q.Z)).trans (x a).leafCount_matrices_le
  obtain ⟨π, hπ, v⟩ := cert ⟨x a, h, hk⟩ _ le_rfl
  refine ⟨π, add_le_add (chain a _ ⟨ha, rfl⟩) (hπ.trans (Nat.mul_le_mul_right _ ?_)), v⟩
  exact (Nat.pow_le_pow_left base _).trans (Nat.pow_le_pow_right (BinaryTree.size_pos _) (by gcongr))

variable {D : ∀ a, (x a).Chain → Alg noInterface Bool} {P : ∀ a, (x a).Chain → Prop}
  (hA : Poly ((Ctx.of α).ext (fun _ => FiltQuery) (x · = ·)) fun p => A p.1)
  (hD : Brisk ((Ctx.of α).all fun a => (x a).Chain) (fun _ => ⊤) fun p => D p.1 p.2.1)
  (decides : ∀ a Y, (D a Y).Sure ⊤ fun b => b ↔ P a Y)
include hA hD decides

/-- Proof of 24.9: the verifier reads the input `φ s` off the string `s` and executes Verify; if Verify accepts, the
chain is the canonical filtration, by Theorem A (b), and the verifier decides by the test `D`. It answers `!yes` if `s`
gives no input. -/
private theorem exists_judge {φ : List Bool → α} (read : Poly (.of _) φ) (spelled : ∀ a, φ (bitsOf a) = a)
    (yes : Bool) {L : List Bool → Prop}
    (member : ∀ s, A (φ s) → (L s ↔ (P (φ s) (filtrationOf (x (φ s)).q.G) ↔ yes)))
    (rest : ∀ s, ¬A (φ s) → (L s ↔ !yes)) : ∃ᵈ (V : Source) (C₀ : ℕ), ∀ C, C₀ ≤ C → (ofLanguage L).InNPBy V.plain C C ∧
      ∀ a, A a → ∀ Y π, MapsBy V.plain C (bitsOf a, bitsOf (Y, π)) ((x a).judge (D a) yes Y π) := by
  classical
  obtain ⟨m, hm, short⟩ := exists_short hx hv
  have prepared : Poly (.of _) fun s => (φ s, x (φ s)) := read.share fun input => input.mk (hx.call input)
  let Δ := (Ctx.of _).ext (fun _ => α × FiltQuery) fun s y => (φ s, x (φ s)) = y
  have held : Poly Δ fun p => (φ p.1, x (φ p.1)) := Poly.var.congr (·.2.2.symm)
  have query := held.snd
  have given : Poly Δ fun p => A (φ p.1) := hA.le ((Ctx.Le.call held.fst).cut query fun _ => rfl)
  let Γ := Δ.all fun p => (x (φ p.1)).Chain × List Bool
  have witness : Poly Γ fun p => p.2.1 := .var
  have test : Brisk Γ (fun _ => ⊤) fun p => D (φ p.1.1) p.2.1.1 :=
    hD.le ((Ctx.Le.call held.fst).ext.cut witness.fst fun _ => trivial)
  let R s (w : (x (φ s)).Chain × List Bool) : Prop :=
    if h : A (φ s) then (hv _ h).1.1.Verify w.1 w.2 ∧ (P (φ s) w.1 ↔ yes) else !yes
  have complete s (mem : L s) : ∃ w, leafCount w ≤ m (φ s) + 2 ∧ R s w := by
    by_cases input : A (φ s)
    · obtain ⟨π, le, v⟩ := short _ input
      exact ⟨_, le_add_right le, (dite_eq_left input).mpr ⟨v, (member s input).1 mem⟩⟩
    · exact ⟨([], []), Nat.le_add_left .., (dite_eq_right input).mpr ((rest s input).1 mem)⟩
  have sound s (no : ¬L s) w : ¬R s w := by
    unfold R
    split_ifs with input
    exacts [fun ⟨v, d⟩ => no ((member s input).2 (v.eq _ (hv _ input).1.2 ▸ d)), mt (rest s input).2 no]
  obtain ⟨V, C₀, c, h⟩ := exists_checker_after (A := ofLanguage L) (R := R)
    (t := fun s w => if _ : A (φ s) then (x (φ s)).judge (D (φ s)) yes w.1 w.2 else .pure !yes) prepared
    ((PolyDec.intSub query.un_filtQuery_r).list.prod PolyDec.bool.list)
    (.dite given.weaken (.bind (.verifyQuery (fun p => by exact (hv _ p.2).1.1) (fun p => by exact (hv _ p.2).1.2)
      query.weaken.weakenSub witness.fst.weakenSub witness.snd.weakenSub)
      (.ite Poly.var.eq_true (.bind test.weakenSub.weaken.weakenSub (.pure (Poly.var.eq (.const yes)).decide))
        (.pure (.const false)))) (.pure (.const !yes)))
    (fun s w => by unfold R; split_ifs with input; exacts [(hv _ input).1.1.judge_sure (decides _) _ _ _, .pure .rfl])
    ((hm.le (.call (read.call Poly.given.val))).add (.const 2)) (fun s => complete s.1) sound
  refine ⟨V, max C₀ c, fun C hC => have ⟨verifies, tests⟩ := h C (le_of_max_le_left hC)
    ⟨verifies.mono (le_of_max_le_right hC), fun a ha Y π => ?_⟩⟩
  have runs := (tests (bitsOf a)).1
  rw [spelled] at runs
  simpa only [dite_eq_left ha] using runs (Y, π)

end

/-- The programs `V` and `V'` show that the strings of the `a` with `A a` and `P a` form a language in NP ∩ coNP; they
are the verifiers with the test `D`. -/
@[expose] def JudgedBy {α : Type} [Enc α] (x : α → FiltQuery) (A P : α → Prop)
    (D : ∀ a, (x a).Chain → Alg noInterface Bool) (V V' : Crypto.Prog Empty Empty) (C : ℕ) : Prop :=
  ((ofLanguage fun s => ∃ a, (A a ∧ P a) ∧ s = bitsOf a).InNPBy V C C ∧
    (ofLanguage fun s => ∃ a, (A a ∧ P a) ∧ s = bitsOf a).complement.InNPBy V' C C) ∧
      ∀ a, A a → ∀ Y π, MapsBy V C (bitsOf a, bitsOf (Y, π)) ((x a).judge (D a) true Y π) ∧
        MapsBy V' C (bitsOf a, bitsOf (Y, π)) ((x a).judge (D a) false Y π)

private theorem exists_judges {α : Type} [Enc α] [Dec α] {x : α → FiltQuery} {A P : α → Prop}
    {D : ∀ a, (x a).Chain → Alg noInterface Bool} {Q : ∀ a, (x a).Chain → Prop} {k₀ : ℕ} (hx : Poly (.of α) x)
    (hv : ∀ a, A a → ((x a).Valid ∧ 1 ≤ (x a).k) ∧ (x a).k ≤ k₀)
    (hA : Poly ((Ctx.of α).ext (fun _ => FiltQuery) (x · = ·)) fun p => A p.1)
    (hD : Brisk ((Ctx.of α).all fun a => (x a).Chain) (fun _ => ⊤) fun p => D p.1 p.2.1)
    (decides : ∀ a Y, (D a Y).Sure ⊤ fun b => b ↔ Q a Y) (hd : PolyDec (.of (List Bool)) fun _ => α)
    {d : α} (none : ¬A d) (hP : ∀ a, A a → (Q a (filtrationOf (x a).q.G) ↔ P a)) :
    ∃ᵈ (V : Source) (V' : Source) (C : ℕ), JudgedBy x A P D V.plain V'.plain C := by
  obtain ⟨φ, read, same, spelled⟩ := exists_reader (L := fun a => A a ∧ P a) hd d (none ·.1)
  obtain ⟨V, C, yes⟩ := exists_judge hx hv hA hD decides read spelled true (L := fun s => A (φ s) ∧ P (φ s))
    (fun s h => by simp [h, hP _ h]) fun s h => by simp [h]
  obtain ⟨V', C', no⟩ := exists_judge hx hv hA hD decides read spelled false (L := fun s => ¬(A (φ s) ∧ P (φ s)))
    (fun s h => by simp [h, hP _ h]) fun s h => by simp [h]
  obtain ⟨member, executes⟩ := yes _ (le_max_left C C')
  obtain ⟨other, executes'⟩ := no _ (le_max_right C C')
  refine ⟨V, V', max C C', ?_, fun a ha Y π => ⟨executes a ha Y π, executes' a ha Y π⟩⟩
  rw [same]
  exact ⟨member, other.time, other.complete, fun s hs => other.sound s (not_not.2 hs)⟩

/-- Proof of 24.9, first item: the verifier tests whether the chain is `0 ⊊ Λ`. -/
theorem decides_semistable (k₀ : ℕ) : ∃ᵈ (V : Source) (V' : Source) (C : ℕ),
    JudgedBy (fun p : ModGram => p.2.query) (ModGram.HasRank (· ≤ k₀)) (fun p => Semistable p.2.lat)
      (fun _ => trivialText) V.plain V'.plain C :=
  have hp := Poly.self (δ := ModGram)
  have hr := (Given.poly_G hp.gramData).enum_of_matrix
  exists_judges hp.gramData.given_query (fun _ => ModGram.hasRank_iff.1)
    ((Poly.var.congr (·.2.2.symm)).hasRank (Poly.self.nat_le (.const k₀)))
    (.step _ (Poly.var.eq (Poly.weaken (.cons (.zbot (.pi_zero hr (.const 0))) (.cons (.ztop hr) .nil)))).decide)
    (fun _ _ => .step decide_eq_true_iff) polyDec_modGram not_hasRank fun _ h => (isGram_vecsOf h.posDef).semistable_iff

/-- Proof of 24.9, second item: the verifier makes the test `(covol P)² ≤ (λ²) ^ rk P`. -/
theorem decides_ndj (k₀ : ℕ) : ∃ᵈ (V : Source) (V' : Source) (C : ℕ),
    JudgedBy (fun p : ModGram × ℕ × ℚ => p.1.2.query) (TripleLe k₀)
      (fun p => successiveNormalizedDet p.1.2.lat p.2.1 ≤ √p.2.2)
      (fun p => quotText p.1.2.G p.2.1 p.2.2) V.plain V'.plain C :=
  have hp := Poly.self (δ := ModGram × ℕ × ℚ)
  have hG := Given.poly_G hp.fst.gramData
  have range : Poly (.of _) fun p : ModGram × ℕ × ℚ => 1 ≤ p.2.1 ∧ p.2.1 ≤ p.1.1 ∧ 0 < p.2.2 :=
    ((Poly.const 1).nat_le hp.snd.fst).and' ((hp.snd.fst.nat_le hG.enum_of_matrix.un.toPoly).and' (by poly))
  exists_judges hp.fst.gramData.given_query (fun _ h => ModGram.hasRank_iff.1 h.1)
    (((Poly.var.congr (·.2.2.symm)).hasRank (Poly.self.nat_le (.const k₀))).and' range.weaken)
    (.quotText hG.weaken hp.snd.fst.weaken hp.snd.snd.weaken .var) (fun _ => quotText_sure)
    (polyDec_modGram.prod (.prod .nat .rat)) (d := (⟨0, 0, 0⟩, 0, 0)) (not_hasRank ·.1)
    fun _ h => (isGram_vecsOf h.1.posDef).quotLe_iff h.2.1 h.2.2.1 h.2.2.2

end QL
