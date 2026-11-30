/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Main.Decoding
import QL.P01.Main.Dictionary
import QL.P01.MLWE.Poly
import QL.P01.Decode.Trusted
public import QL.P01.MLWE.Oracle

/-! # Theorem C in the trusted words -/

public section

namespace QL.ModuleLattices

open MLWE Matrix

section Rows

variable {n q d m : ℕ} [NeZero n] {M : Matrix (Fin m) (Fin d) (NegacyclicMod n q)} {ω ϱ c : ℝ} {ωsq : ℚ}

theorem scaled_rowsOf (ω : ℝ) (p : Sol n d m) : scaled ω (rowsOf p) = MLWE.point ω p.1 p.2 := by
  ext ⟨_ | _, _⟩ <;> rfl

theorem mem_map_rowsOf {l : List (Sol n d m)} {p : Pair d m n} :
    p ∈ l.map rowsOf ↔ (Negacyclic.ofRows p.1, Negacyclic.ofRows p.2) ∈ l := by
  rw [List.mem_map]
  exact ⟨fun ⟨_, h, e⟩ => by rwa [← e, ofRows_rowsOf], fun h => ⟨_, h, rowsOf_ofRows p⟩⟩

theorem isListWith_rows {γ₀ : ℝ} {p : Pair d m n} {y}
    (h : Contains γ₀ (Negacyclic.ofRows p.1, Negacyclic.ofRows p.2) y) :
    ∃ l, answerRows y = .inl l ∧ IsListWith γ₀ p l := by
  obtain ⟨l, rfl, list⟩ := h
  exact ⟨_, rfl, rowsOf_ofRows p ▸ list.map rowsOf⟩

/-- The list of all solutions of norm at most `ϱ`, in rows. -/
private theorem isList_rows {u l} (h : IsList ω ϱ M u l) : (l.map rowsOf).Nodup ∧ ∀ p : Pair d m n,
    p ∈ l.map rowsOf ↔ IsSolution M u (Negacyclic.ofRows p.1) (Negacyclic.ofRows p.2) ∧ ‖scaled ω p‖ ≤ ϱ := by
  refine ⟨h.nodup.map fun p p' same => by rw [← ofRows_rowsOf p, same, ofRows_rowsOf], fun p => ?_⟩
  rw [mem_map_rowsOf, h.mem, ← rowsOf_ofRows p, scaled_rowsOf, rowsOf_ofRows]
  rfl

private theorem span_basisPairs (W : Submodule ℤ (Fin ((d + m) * n) → ℤ)) :
    Submodule.span ℤ (scaled ω '' {p | p ∈ (basisPairs (basisQ M) W).map rowsOf}) = latOf (vecsA ω M) W := by
  have scaled_eq (x) : scaled ω (rowsOf (fun j => pointOf (basisQ M) x (.inl j),
      fun i => pointOf (basisQ M) x (.inr i))) = latticePoint (vecsA ω M) x := by
    rw [scaled_rowsOf, latPoint_vecsA, realize_intCast]
    exact congrArg (embedVec _) (funext fun i => by cases i <;> rfl)
  conv_rhs => rw [← listSpan_basisRows W, ← sublattice_eq, sublattice]
  congr 1
  ext z
  simp [basisPairs, scaled_eq]

variable [NeZero q]

private theorem modQ_basisPairs {W p} (hp : p ∈ (basisPairs (basisQ M) W).map rowsOf) :
    reduceVector q (Negacyclic.ofRows p.2) = M *ᵥ reduceVector q (Negacyclic.ofRows p.1) := by
  obtain ⟨x, -, same⟩ := List.mem_map.1 (mem_map_rowsOf.1 hp)
  obtain ⟨first, second⟩ := Prod.mk.inj same
  rw [← first, ← second]
  exact mem_qary.1 ((mem_qary_iff (z := pointOf (basisQ M) x)).2 ⟨_, (pointOf_eq ..).symm⟩)

/-- A sublattice `W ≠ 0` with `nd W ≤ c`, in rows. -/
private theorem dense_rows (hω : ω ≠ 0) (sq : ω ^ 2 = ωsq) {W}
    (h : W ≠ ⊥ ∧ Euclid.normalizedDet (latOf (vecsA ω M) W) ≤ c) :
    (∃ p ∈ (basisPairs (basisQ M) W).map rowsOf, p ≠ 0) ∧
      normalizedDet (Submodule.span ℤ (scaled ω '' {p | p ∈ (basisPairs (basisQ M) W).map rowsOf})) ≤ c := by
  refine ⟨?_, span_basisPairs (M := M) W ▸ h.2⟩
  by_contra! all_zero
  refine h.1 ((realizes_givenA M hω sq).latOf_eq_bot_iff.1 ?_)
  rw [← span_basisPairs, Submodule.span_eq_bot]
  rintro _ ⟨p, hp, rfl⟩
  rw [all_zero p hp]
  ext ⟨_ | _, _⟩ <;> exact (congrArg (_ * ·) Int.cast_zero).trans (mul_zero _)

theorem isAnswer_rows {A : Rows (m * d) n} {u : Rows m n} (hω : ω ≠ 0) (sq : ω ^ 2 = ωsq) {y}
    (h : MLWE.IsAnswer (matOfRows q A) (reduceVector q (Negacyclic.ofRows u)) ω ϱ c y) :
    IsAnswer q A u ω ϱ c (answerRows y) := by
  rcases y with l | l
  · simpa only [answerRows, Sum.map_inl, IsAnswer, isModuleSample_iff] using isList_rows h
  · obtain ⟨W, rfl, dense⟩ := h
    refine ⟨fun p hp => ?_, dense_rows hω sq dense⟩
    rw [isModuleSample_iff, IsSolution, MLWE.sample, map_zero, modQ_basisPairs hp]
    exact (add_zero _).symm.trans (congrArg _ (map_zero (Negacyclic.reduceVectorHom q)).symm)

end Rows

derive_poly answerRows [Poly.rowsOf]

variable {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))}

/-- The radius in Theorem C. -/
noncomputable abbrev listRadius (d m q : ℕ) (ωsq γ₀ η : ℚ) : ℝ := √(radiusSq q d m ωsq γ₀ η)

/-- The algorithm of Theorem C (a); it asks at most `1 + lg n` queries. -/
@[expose, reducible] noncomputable def samplesProblem :=
  listProblem (fun p : Samples => p.1.n) (·.1.k) (fun p => 1 + p.1.n.log2) (·.1.γ₀) Samples.data Samples.text

theorem feasible_samplesProblem : samplesProblem.Feasible := by
  let Γ := roomy samplesProblem.ρ Samples.data
  have input : Poly Γ Samples.data := poly_roomy
  have known : Numbers.Known Γ (·.1) := .of_matrix input.fst input.snd.fst
  have matrix : Poly Γ fun p => matOfRows p.1.q p.2.1 := .matOfRows known.q known.d known.m input.snd.fst
  have vector : Poly Γ fun p => reduceVector p.1.q (Negacyclic.ofRows p.2.2) := .modQ known.q input.snd.snd.cyc_ofRows
  have oracular : Oracular Γ samplesProblem.n samplesProblem.k samplesProblem.queries Samples.text :=
    (oracular_listDecode known.n known.q known.d known.m matrix vector known.ωsq known.γ₀ known.η (·.1.numbers)
      pbd_roomy).map (by poly [answerRows.poly])
  have data : Poly (.given Samples.data) Samples.data := .given
  have given : Numbers.Known (.given Samples.data) (·.1) := .of_matrix data.fst data.snd.fst
  exact feasible_listProblem oracular (fun _ => Nat.one_le_two_pow) (fun x => le_add_right x.1.one_le_d) (·.1.one_lt)
    given.n.toPoly (by poly) given.γ₀

/-- Theorem C on the machine: (a), (b), (c), and the sentence after it; the last sentence of (b) is in
`secretMLWE_of`. -/
theorem listMLWE_of {X : ReportingProg} (h : samplesProblem.SolvedBy stop X) (hs : Certifies stop) :
    ListMLWE X.prog X.C X.verifier listRadius := by
  have solutions (x : Numbers) (A : Rows (x.m * x.d) x.n) (u : Rows x.m x.n) (p : Pair x.d x.m x.n)
      (contains : (listDecode (matOfRows x.q A) (reduceVector x.q (Negacyclic.ofRows u)) x.ωsq x.γ₀ x.η).Sure filtAns
        (Contains x.γ₀ (Negacyclic.ofRows p.1, Negacyclic.ofRows p.2))) :
      Computes X.prog X.C x (A, u) fun y : Answer x.d x.m x.n =>
        ∃ l, y = .inl l ∧ IsListWith x.γ₀ p l ∧ ∀ p ∈ l, IsModuleSample x.q A p.1 p.2 u := by
    refine fun κ hκ => h.solves (i := ⟨x, A, u⟩) (good := fun y => ∃ l, y = .inl l ∧ IsListWith x.γ₀ p l ∧
      ∀ p ∈ l, IsModuleSample x.q A p.1 p.2 u) hs hκ
      ((contains.and (listDecode_sure x.numbers)).bind fun y hy => .pure ?_)
    obtain ⟨l, e, listed⟩ := isListWith_rows hy.1
    have answer := isAnswer_rows x.numbers.ne_zero x.numbers.sq hy.2
    rw [e] at answer
    exact ⟨l, e, listed, fun p hp => ((answer.2 p).1 hp).1⟩
  have finds x A u p contains : Computes X.prog X.C x (A, u) fun y : Answer x.d x.m x.n =>
      ∃ l, y = .inl l ∧ IsListWith x.γ₀ p l :=
    fun κ hκ => (solutions x A u p contains κ hκ).mono le_rfl fun _ ⟨l, e, listed, _⟩ => ⟨l, e, listed⟩
  exact
    { radius := Numbers.hasRadius
      answer x A u κ hκ := h.solvesVerifiably (i := ⟨x, A, u⟩) hs hκ
        ((listDecode_sure x.numbers).bind fun _ hy => .pure (isAnswer_rows x.numbers.ne_zero x.numbers.sq hy))
      contains x _ _ _ _ _ _ _ _ s e _ rate uniform small samples :=
        (MeasureTheory.measureReal_mono fun ω => mt (solutions x _ _ (s ω, e ω))).trans
          (prob_contains rate uniform small samples)
      secret x A₁ _ _ _ unit sample := by
        rw [modQ_eq_sample sample]
        exact secret_eq unit _ _
      arbitrary x _ _ _ _ _ _ _ _ _ _ _ s _ e _ _ _ rate uniform small uniform₁ indep first samples unit matrix
          vector := by
        refine le_trans (MeasureTheory.measureReal_mono fun ω => mt fun contains => finds x _ _ (s ω, e ω) ?_)
          (prob_secret rate uniform small uniform₁ indep first samples unit)
        rwa [modQ_eq_sample (vector ω), matrix, MLWE.sample, neg_mulVec, neg_add_eq_sub]
      rounded x _ _ _ _ _ _ _ _ s _ _ _ hn prime rate uniform rounded samples :=
        (MeasureTheory.measureReal_mono fun ω => mt (solutions x _ _ (s ω, _))).trans
          (prob_rounded rate uniform hn prime rounded samples) }

section Secrets

variable {d m n q l : ℕ} [NeZero n]

private theorem secretRows_inl (A₁ : Matrix (Fin d) (Fin d) (NegacyclicMod n q)) (u₁) (l : List (Sol n d m)) :
    secretRows (.inl l, secretsOf A₁⁻¹ u₁ (.inl l)) =
      .inl ((l.map rowsOf).map fun p => (p, residues (A₁⁻¹ *ᵥ (u₁ - reduceVector q (Negacyclic.ofRows p.1))))) := by
  have secret (p : Sol n d m) : Negacyclic.ofRows (rowsOf p).1 = p.1 := congrArg Prod.fst (ofRows_rowsOf p)
  simp [secretRows, answerRows, secretsOf, List.zip_map', secret]

variable [NeZero q]

theorem modQ_residues (s : Fin l → NegacyclicMod n q) : reduceVector q (Negacyclic.ofRows (residues s)) = s :=
  funext fun i => Negacyclic.coefficients_injective (funext fun t => by simp [residues, liftQ])

theorem residues_eq_iff {s : Fin l → NegacyclicMod n q} {r : Rows l n} :
    residues s = r ↔ (∀ i t, 0 ≤ r i t ∧ r i t < q) ∧ s = reduceVector q (Negacyclic.ofRows r) := by
  constructor
  · rintro rfl
    refine ⟨fun i t => ?_, (modQ_residues s).symm⟩
    simp only [residues, liftQ, of_apply, Negacyclic.coefficients_ofCoefficients]
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
  · rintro ⟨reduced, rfl⟩
    ext i t
    simp only [residues, liftQ, of_apply, Negacyclic.coefficients_ofCoefficients, Negacyclic.coefficients_reduce,
      Negacyclic.coefficients_ofRows,
      ZMod.val_intCast]
    exact Int.emod_eq_of_lt (reduced i t).1 (reduced i t).2

variable {A₁ : Rows (d * d) n} {u₁ : Rows d n} {A : Rows (m * d) n} {u : Rows m n} (h₁ : IsUnit (matOfRows q A₁))
include h₁

theorem isSecretAnswer_rows {ω ϱ c : ℝ} {ωsq : ℚ} (hω : ω ≠ 0) (sq : ω ^ 2 = ωsq) {y}
    (h : MLWE.IsAnswer (-(matOfRows q A * (matOfRows q A₁)⁻¹))
      (reduceVector q (Negacyclic.ofRows u) - (matOfRows q A * (matOfRows q A₁)⁻¹) *ᵥ
        reduceVector q (Negacyclic.ofRows u₁)) ω ϱ c y) :
    IsSecretAnswer q A₁ u₁ A u ω ϱ
      c (secretRows (y, secretsOf (matOfRows q A₁)⁻¹ (reduceVector q (Negacyclic.ofRows u₁)) y)) := by
  rcases y with l | l
  · obtain ⟨nodup, mem⟩ := isList_rows h
    rw [secretRows_inl]
    refine ⟨nodup.map fun _ _ same => congrArg Prod.fst same, fun ⟨p, s₀⟩ => ?_⟩
    simp only [List.mem_map (l := l.map rowsOf), mem, Prod.mk.injEq, residues_eq_iff, isModuleSample_iff]
    constructor
    · rintro ⟨_, ⟨solution, short⟩, rfl, reduced, secret⟩
      obtain ⟨first, second⟩ := (isSolution_iff_samples h₁).1 ⟨solution, secret⟩
      exact ⟨reduced, first, second, short⟩
    · rintro ⟨reduced, first, second, short⟩
      obtain ⟨solution, secret⟩ := (isSolution_iff_samples h₁).2 ⟨first, second⟩
      exact ⟨p, ⟨solution, short⟩, rfl, reduced, secret⟩
  · obtain ⟨W, rfl, dense⟩ := h
    refine ⟨fun p hp => ?_, dense_rows hω sq dense⟩
    have zero {l : ℕ} : reduceVector q (0 : Fin l → Negacyclic ℤ n) = 0 := map_zero (Negacyclic.reduceVectorHom q)
    refine ⟨residues ((matOfRows q A₁)⁻¹ *ᵥ reduceVector q (Negacyclic.ofRows p.1)), ?_, ?_⟩ <;>
      rw [isModuleSample_iff, IsSolution, MLWE.sample, modQ_residues, map_zero, zero, add_zero, mulVec_mulVec]
    · rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h₁), one_mulVec]
    · refine (congrArg _ (map_neg ..)).trans ((map_neg (Negacyclic.reduceVectorHom q) _).trans ?_)
      exact (congrArg _ (modQ_basisPairs hp)).trans (by rw [neg_mulVec, neg_neg])

/-- A list that contains `(s, e)` gives a list that contains `(s, e, s₀)`, as `s₀ = A₁⁻¹ (u₁ - s)`. -/
private theorem isListWith_secretRows {γ₀ : ℝ} {p : Pair d m n}
    {s₀ : Fin d → Fin n → Fin q} (hu₁ : IsModuleSample q A₁ (lift s₀) p.1 u₁) {y}
    (h : Contains γ₀ (Negacyclic.ofRows p.1, Negacyclic.ofRows p.2) y) :
    ∃ l, secretRows (y, secretsOf (matOfRows q A₁)⁻¹ (reduceVector q (Negacyclic.ofRows u₁)) y) = .inl l ∧
      IsListWith γ₀ (p, lift s₀) l := by
  have secret :
      residues ((matOfRows q A₁)⁻¹ *ᵥ
        (reduceVector q (Negacyclic.ofRows u₁) - reduceVector q (Negacyclic.ofRows p.1))) =
      lift s₀ := by
    refine residues_eq_iff.2 ⟨fun i t => ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (s₀ i t).2⟩, ?_⟩
    rw [modQ_eq_sample hu₁, MLWE.sample, ← secret_eq h₁]
  obtain ⟨l, rfl, list⟩ := h
  have rows := (list.map rowsOf).map fun p =>
    (p, residues
      ((matOfRows q A₁)⁻¹ *ᵥ (reduceVector q (Negacyclic.ofRows u₁) - reduceVector q (Negacyclic.ofRows p.1))))
  exact ⟨_, secretRows_inl .., by rwa [rowsOf_ofRows, secret] at rows⟩

end Secrets

attribute [local poly] answerRows.poly in
private derive_poly secretRows [residues]

/-- The algorithm of Theorem C (b); it asks at most `1 + lg n` queries. -/
@[expose, reducible] noncomputable def secretProblem :=
  listProblem (fun p : AllSamples => p.1.n) (·.1.k) (fun p => 1 + p.1.n.log2) (·.1.γ₀) AllSamples.data AllSamples.text

theorem feasible_secretProblem : secretProblem.Feasible := by
  let Γ := roomy secretProblem.ρ AllSamples.data
  have samples : Poly Γ (·.2) := (poly_roomy (x := AllSamples.data)).snd
  have known : Numbers.Known Γ (·.1) := .of_matrix (poly_roomy (x := AllSamples.data)).fst samples.snd.snd.fst
  have square : Poly Γ fun p => matOfRows p.1.q p.2.1 := .matOfRows known.q known.d known.d samples.fst
  have matrix : Poly Γ fun p => matOfRows p.1.q p.2.2.2.1 := .matOfRows known.q known.d known.m samples.snd.snd.fst
  have oracular : Oracular Γ secretProblem.n secretProblem.k secretProblem.queries AllSamples.text :=
    (oracular_secretsText known.n known.q known.d known.m matrix (by poly) known.ωsq known.γ₀ known.η (·.1.numbers)
      pbd_roomy square (by poly)).map (by poly [secretRows.poly])
  have data : Poly (.given AllSamples.data) AllSamples.data := .given
  have given : Numbers.Known (.given AllSamples.data) (·.1) := .of_matrix data.fst data.snd.snd.snd.fst
  exact feasible_listProblem oracular (fun _ => Nat.one_le_two_pow) (fun x => le_add_right x.1.one_le_d) (·.1.one_lt)
    given.n.toPoly (by poly) given.γ₀

open MeasureTheory ProbabilityTheory in
/-- Theorem C (b). -/
theorem secretMLWE_of {X : ReportingProg} (h : secretProblem.SolvedBy stop X) (hs : Certifies stop) :
    SecretMLWE X.prog X.C X.verifier listRadius where
  radius := Numbers.hasRadius
  answer x A₁ u₁ A u κ h₁ hκ := by
    refine h.solvesVerifiably (i := ⟨x, A₁, u₁, A, u⟩) hs hκ ((secretsText_sure x.numbers _ _ _ _).bind ?_)
    rintro ⟨y, secrets⟩ ⟨hy, same⟩
    obtain rfl : secrets = secretsOf _ _ y := same
    exact .pure (isSecretAnswer_rows h₁ x.numbers.ne_zero x.numbers.sq hy)
  finds x σs σe B₀ Ω _ μ _ A A₁ s₀ s u₁ e u B rate uniform small uniform₁ indep samples₁ samples invertible := by
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
      (prob_secret rate uniform small uniform₁ indep samples₁ samples invertible)
    filter_upwards [ae_cond_mem₀ (uniform₁.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton B))]
      with ω (hω : A₁ ω = B)
    refine mt fun contains κ hκ => h.solves (i := ⟨x, lift (A₁ ω), u₁ ω, lift (A ω), u ω⟩)
      (good := fun y => ∃ l, y = .inl l ∧ IsListWith x.γ₀ ((s ω, e ω), lift (s₀ ω)) l) hs hκ ?_
    have unit : IsUnit (matOfRows x.q (lift (A₁ ω))) := by rwa [hω]
    exact .bind (.step_bind (.step_bind (.step_bind (contains.bind fun y hy => .step_bind (.pure
      (isListWith_secretRows unit (p := (s ω, e ω)) (samples₁ ω) hy)))))) fun _ => .pure
  invertible := prob_invertible

end QL.ModuleLattices
