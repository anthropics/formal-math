/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Ideal.Input
public import QL.P01.Ideal.Server
import QL.Quantum.Long.Closings.Many
import QL.Num.Logs.Basic
public import QL.NumberField.Ideal.Iso

/-! # The main results on ideals on the trusted machine, for algorithms of Part 1 that execute long circuits

If the circuits for lattices of rank at most `n` have size `T n poly(β)`, the programs make `k^(lg n) T n poly(β)` steps
on `T n poly(β)` qubits. -/

public section

namespace QL.NumberFields

open NumberField Module Sampler Matrix Alg Long Program
open scoped Function

/-! ## The statements of `QLStatement/P01/Ideals` pass to isomorphic fields -/

/-! ### The notions are invariant under isomorphisms of number fields -/

section Invariance

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (φ : K ≃ₐ[ℚ] K')
  {I : FractionalIdealOf K} {C : ℝ} {m : ℕ}

/-- The complex conjugation of `K'` that corresponds to `c`. -/
@[expose] noncomputable def Conjugation.map (c : Conjugation K) : Conjugation K' :=
  ⟨φ.autCongr c.1, c.2.elim fun σ h => ⟨σ.comp φ.symm, fun x => by simpa using h (φ.symm x)⟩⟩

@[simp] theorem Conjugation.map_apply (c : Conjugation K) (x : K) : (c.map φ).1 (φ x) = φ (c.1 x) := by
  simp [Conjugation.map]

/-- The complex conjugations of isomorphic fields. -/
@[expose] noncomputable def Conjugation.congr : Conjugation K ≃ Conjugation K' where
  toFun := Conjugation.map φ
  invFun := Conjugation.map φ.symm
  left_inv c := Subtype.ext (AlgEquiv.ext fun x => by simp [Conjugation.map])
  right_inv c := Subtype.ext (AlgEquiv.ext fun x => by simp [Conjugation.map])

@[simp] theorem Conjugation.congr_apply (c : Conjugation K) : Conjugation.congr φ c = c.map φ := rfl

include φ

theorem galoisOverReal_of_equiv [h : GaloisOverReal K] : GaloisOverReal K' := by
  refine galoisOverReal_iff.2 fun σ => ?_
  obtain ⟨c, hc⟩ := galoisOverReal_iff.1 h (σ.comp φ)
  exact ⟨φ.autCongr c, fun x => by simpa using hc (φ.symm x)⟩

theorem conjCount_congr : conjugationCount K = conjugationCount K' := Nat.card_congr (Conjugation.congr φ)

theorem degree_congr : finrank ℚ K = finrank ℚ K' := φ.toLinearEquiv.finrank_eq

theorem bigZ_congr : conjugationTerm K = conjugationTerm K' := by
  rw [conjugationTerm, conjugationTerm, conjCount_congr φ, degree_congr φ]

theorem rootDiscr_congr : rootDiscr K = rootDiscr K' := by
  rw [rootDiscr_def, rootDiscr_def, discr_eq_discr_of_algEquiv K φ, degree_congr φ]

theorem traceForm_map (θ : Conjugation K' → K') (x y : K) :
    traceForm θ (φ x) (φ y) = traceForm (fun c => φ.symm (θ (c.map φ))) x y := by
  rw [traceForm, ← (Conjugation.congr φ).sum_comp]
  exact Finset.sum_congr rfl fun c _ => by simp [← Algebra.trace_eq_of_algEquiv φ]

theorem map_mem_mapIdeal {x : K} : φ x ∈ mapIdeal φ I ↔ x ∈ I := by simp [mem_mapIdeal]

theorem firstMin_mapIdeal : firstMinimum (mapIdeal φ I) = firstMinimum I := by
  have : {x | x ∈ mapIdeal φ I ∧ x ≠ 0} = φ '' {x | x ∈ I ∧ x ≠ 0} := by
    ext x
    obtain ⟨x, rfl⟩ := φ.surjective x
    simp [map_mem_mapIdeal]
  simp [firstMinimum, this, Set.image_image]

theorem IsIdealBasis.mapIdeal {b : Fin m → K} (h : IsIdealBasis I b) :
    IsIdealBasis (mapIdeal φ I) fun i => φ (b i) := by
  refine ⟨mapIdeal_ne_zero φ h.ne, h.indep.map' φ.toLinearMap φ.toLinearEquiv.ker, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := φ.surjective x
  simpa [map_mem_mapIdeal, ← map_zsmul, ← map_sum, -zsmul_eq_mul] using h.span x

theorem IsScaledForm.of_map {θ : Conjugation K' → K'} {a : ℚ} (h : IsScaledForm C (mapIdeal φ I) θ a) :
    IsScaledForm C I (fun c => φ.symm (θ (c.map φ))) a where
  fixed c := φ.injective (by rw [← Conjugation.map_apply, φ.apply_symm_apply, h.fixed])
  pos := h.pos
  symm x y := by simpa only [traceForm_map] using h.symm (φ x) (φ y)
  integral x hx y hy := by
    simpa only [traceForm_map] using h.integral _ ((map_mem_mapIdeal φ).2 hx) _ ((map_mem_mapIdeal φ).2 hy)
  bounds x := by simpa only [traceForm_map, canonicalNorm_map] using h.bounds (φ x)
  scale := by simpa only [← degree_congr φ, ← bigZ_congr φ, absNorm_mapIdeal] using h.scale

theorem IsShortSet.of_map {y : Fin (finrank ℚ K') → K} (h : IsShortSet C (mapIdeal φ I) fun i => φ (y i))
    (e : finrank ℚ K = finrank ℚ K') : IsShortSet C I fun i => y (i.cast e) where
  indep := (LinearIndependent.of_comp φ.toLinearMap h.indep).comp _ (Fin.cast_injective e)
  mem _ := (map_mem_mapIdeal φ).1 (h.mem _)
  short i := by
    simpa only [canonicalNorm_map, e, bigZ_congr φ, rootDiscr_congr φ, absNorm_mapIdeal] using h.short (i.cast e)
  le := by simpa only [e, bigZ_congr φ, rootDiscr_congr φ, absNorm_mapIdeal, firstMin_mapIdeal] using h.le

theorem IsShortSetIn.of_equiv {E : Type} [Field E] [NumberField E] {J : FractionalIdealOf E} {y}
    (h : IsShortSetIn K' C J y) :
    IsShortSetIn K C J y :=
  ⟨h.indep, h.mem, by simpa only [degree_congr φ, bigZ_congr φ] using h.short⟩

theorem WideEnough.mapIdeal {ε s : ℚ} (h : WideEnough C I ε s) : WideEnough C (mapIdeal φ I) ε s := by
  simpa only [WideEnough, degree_congr φ, bigZ_congr φ, rootDiscr_congr φ, absNorm_mapIdeal] using h

theorem gaussProb_mapIdeal (s : ℝ) (u : K) (A : Set K) :
    gaussProb (mapIdeal φ I) s (φ u) (φ.symm ⁻¹' A) = gaussProb I s u A := by
  let e : {z // z ∈ I} ≃ {z // z ∈ mapIdeal φ I} := φ.toEquiv.subtypeEquiv fun _ => (map_mem_mapIdeal φ).symm
  have coe (z) : (e z : K') = φ z := rfl
  have mem (z) : (e z : K') ∈ φ.symm ⁻¹' A ↔ z.1 ∈ A := by simp [coe]
  let e' : {z : I | z.1 ∈ A} ≃ {z : mapIdeal φ I | z.1 ∈ φ.symm ⁻¹' A} := e.subtypeEquiv fun z => (mem z).symm
  have coe' (z) : (e' z : K') = φ z := rfl
  simp only [gaussProb, gaussianShare, gaussianSum, ← e.tsum_eq, ← e'.tsum_eq, coe, coe', ← map_sub, canonicalNorm_map]

theorem IsGiven.map {n k : ℕ} {x : Tables n k} {o : Basis (Fin n) ℤ (𝓞 K)} {c : Fin k ≃ Conjugation K}
    (h : x.Gives o c) : x.Gives (mapBasis φ o) (c.trans (Conjugation.congr φ)) := by
  refine ⟨fun i j => RingOfIntegers.ext ?_, fun a j => ?_⟩
  · simpa [coe_mapBasis] using congrArg (fun y : 𝓞 K => φ y) (h.mul i j)
  · simpa [coe_mapBasis] using congrArg φ (h.conj a j)

end Invariance

/-! ### From a field in `ℂ` to any isomorphic field -/

/-- The same tables give the field `K'`. -/
@[expose] noncomputable def IsGiven.inp {K : Type} [Field K] [NumberField K] [GaloisOverReal K]
    {K' : Subfield ℂ} [NumberField K'] {k : ℕ} {o : Basis (Fin (finrank ℚ K')) ℤ (𝓞 K)} {c : Fin k ≃ Conjugation K}
    {x : Tables (finrank ℚ K') k} (h : x.Gives o c) (φ : K ≃ₐ[ℚ] K') : FieldInp :=
  have := galoisOverReal_of_equiv φ
  ⟨K', k, mapBasis φ o, c.trans (Conjugation.congr φ), x, h.map φ⟩

/-- Every such number field is isomorphic to a subfield of `ℂ`, with the same tables. -/
theorem fieldsCovered : FieldsCovered := by
  intro K _ _ _ n k o c x gives
  obtain ⟨K', _, φ, rfl⟩ := exists_subfield o
  refine ⟨gives.inp φ, φ.toRingEquiv, rfl, congrArg _ (funext fun i => coe_mapBasis ..), congrArg _ ?_⟩
  exact funext fun a => funext ((c a).map_apply φ)

namespace FieldInp

variable {K : Type} [Field K] [NumberField K] {F : FieldInp} {φ : K ≃ₐ[ℚ] F.K} {o : Basis (Fin F.n) ℤ (𝓞 K)}
  (ho : F.o = mapBasis φ o)
include ho

theorem rows_eq {m : ℕ} (B : Matrix (Fin m) (Fin F.n) ℚ) : F.rows B = fun i => φ (element o (B i)) :=
  funext fun _ => by rw [rows, ho, element_mapBasis]

theorem sum_rows {m : ℕ} (B : Matrix (Fin m) (Fin F.n) ℚ) (z : Fin m → ℤ) :
    ∑ j, z j • F.rows B j = φ (∑ j, z j • element o (B j)) := by
  simp [rows_eq ho, -zsmul_eq_mul]

variable {C₂ : ℕ} (hC : 1 ≤ C₂)

include hC in
theorem subfields_sure {E : IntermediateField ℚ K} {J : FractionalIdealOf E}
    {B : Matrix (Fin (finrank ℚ E)) (Fin F.n) ℚ} (hB : IsIdealBasisIn J fun i => element o (B i)) :
    IsSubBasis (F.rows B) ∧ (shortVectors C₂ (F.rows B)).Sure part1Ans
      fun Y => ∃ y : Fin (finrank ℚ E) → E, (∀ i, (y i : K) = ∑ j, Y i j • element o (B j)) ∧
        IsShortSetIn K (idealC C₂) J y := by
  let _ : Algebra E F.K := ((φ : K →+* F.K).comp (algebraMap E K)).toAlgebra
  have basis : IsIdealBasisIn J (F.rows B) := rows_eq ho B ▸ hB.map φ fun _ => rfl
  refine ⟨⟨E, _, inferInstance, _, J, basis⟩, (NumberFields.subfields_sure hC basis).mono ?_⟩
  rintro Y ⟨y, coords, short⟩
  exact ⟨y, fun i => φ.injective ((coords i).trans (sum_rows ho ..)), short.of_equiv φ⟩

variable {I : FractionalIdealOf K} {B : Matrix (Fin F.n) (Fin F.n) ℚ} (hB : IsIdealBasis I fun i => element o (B i))
include hB

theorem basis : IsIdealBasis (mapIdeal φ I) (F.rows B) := rows_eq ho B ▸ hB.mapIdeal φ

include hC

theorem forms_sure {c : Fin F.k ≃ Conjugation K} (hc : F.c = c.trans (Conjugation.congr φ)) :
    (integralForm C₂ (spanIdeal (F.rows B))).Sure part1Ans fun r =>
      IsScaledForm (idealC C₂) I (fun a => element o ((F.formCoords r).1 (c.symm a))) r.2 := by
  rw [spanIdeal_eq (basis ho hB)]
  refine (integralForm_sure hC (basis ho hB).ne).mono fun r form => ?_
  convert form.of_map φ with a
  rw [AlgEquiv.eq_symm_apply, ← element_mapBasis, ← ho]
  exact (elt_coordQ _).trans (by simp [hc])

theorem vectors_sure (hn : finrank ℚ K = F.n) : (shortVectors C₂ (F.rows B)).Sure part1Ans fun Y =>
    IsShortSet (idealC C₂) I fun i => ∑ j, Y (i.cast hn) j • element o (B j) :=
  (NumberFields.vectors_sure hC (basis ho hB)).mono fun Y short =>
    IsShortSet.of_map φ (y := fun i => ∑ j, Y i j • element o (B j)) (by simpa only [sum_rows ho] using short) hn

variable {ε : ℚ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2)
include h0 h1

variable {x : Aux F.K} (ok : AuxOk C₂ (mapIdeal φ I) (F.rows B) ε x) {σ : ℚ} (hs : WideEnough (idealC C₂) I ε σ)
  (u : Fin F.n → ℚ)
include ok hs

theorem draw_ok : Part1.Ok F.n (Part1.draw (idealDraw (F.rows B) ε (element F.o u) σ x)) :=
  idealDraw_ok (basis ho hB) hC h0 h1 ok (hs.mapIdeal φ) _

theorem draw_near {μ : PMF (Fin F.n → ℤ)} (hμ : μ ∈ drawLaws (idealDraw (F.rows B) ε (element F.o u) σ x)) (A : Set K) :
    |μ.prob {z | ∑ j, z j • element o (B j) ∈ A} - gaussProb I σ (element o u) A| ≤ 2 * ε := by
  have pos : (0 : ℝ) < σ := Rat.cast_pos.2 (draw_ok ho hC hB h0 h1 ok hs u).1.sSq_pos
  have sample :
      μ.prob {z | ∑ j, z j • element o (B j) ∈ A} = (μ.map fun z => ∑ j, z j • F.rows B j).prob (φ.symm ⁻¹' A) := by
    simp only [PMF.pr_map, sum_rows ho, Set.preimage, Set.mem_ofPred_eq, φ.symm_apply_apply]
  have ideal :
      gaussProb I σ (element o u) A = (idealAt (mapIdeal φ I) √σ (ι₀ (element F.o u))).prob (φ.symm ⁻¹' A) := by
    rw [pr_idealAt pos, ho, element_mapBasis, gaussProb_mapIdeal]
  rw [sample, ideal]
  exact (PMF.abs_pr_sub_le_tv ..).trans (tv_sample (basis ho hB) hC h0 h1 ok (hs.mapIdeal φ) _ hμ)

end FieldInp

/-- The fields for which `C₂` is as in Lemma 29.11, up to isomorphism. -/
abbrev deviating (C₂ : ℕ) : Fields := fun K _ _ =>
  ∀ (K' : Type) [Field K'] [NumberField K'] [GaloisOverReal K'], (K ≃ₐ[ℚ] K') → Deviation K' C₂

/-! ## The main results -/

/-- `T(n) β^C` -/
@[expose] noncomputable def longQubits (T : ℕ → ℝ) (C n _k β : ℕ) : ℝ := T n * β ^ C

/-- `k^(lg n) T(n) β^C` -/
@[expose] noncomputable def longSteps (T : ℕ → ℝ) (C n k β : ℕ) : ℝ := k ^ Real.logb 2 n * (T n * β ^ C)

theorem longQubits_TT (C : ℕ) : longQubits (IntLat.TT 0 · 1) C = printedQubits C := by
  ext; simp [longQubits, printedQubits, IntLat.TT]

private theorem longSteps_TT (C : ℕ) : longSteps (IntLat.TT 0 · 1) C = printedSteps C := by
  ext; simp [longSteps, printedSteps, IntLat.TT]

/-- Five programs. -/
structure Programs : Type where
  (forms vectors subfields aux : Resumed)
  sample : Long.Source

variable {run : ∀ q : Part1.Query, Alg runSig (Part1.Answer q)} {F T : ℕ → ℝ} {F₀ : ℕ → ℕ}

/-! ### One program for an algorithm over Part 1 -/

private theorem ok_callRank {n} : ∀ {q}, Part1.Ok n q → Part1.Ok (callRank q) q
  | .inl _, ⟨pos, _, form⟩ => ⟨pos, le_rfl, form⟩
  | .inr (.inl _), ⟨valid, _, even⟩ | .inr (.inr _), ⟨valid, _, even⟩ => ⟨valid, le_rfl, even⟩

private theorem Serves.le_of_ok (h : Serves run F F₀ T) {n} : ∀ {q}, Part1.Ok n q → F (callRank q) ≤ F₀ n
  | .inl _, ⟨pos, le, _⟩ => h.le _ _ pos le
  | .inr (.inl _), ⟨valid, le, _⟩ | .inr (.inr _), ⟨valid, le, _⟩ => h.le _ _ valid.pos le

private theorem pow_log_add_one_le {n k : ℕ} (hk : 1 ≤ k) :
    ((k ^ Nat.log 2 n : ℕ) + 1 : ℝ) ≤ k ^ Real.logb 2 n * 2 := by
  logs [Real.natLog_le_logb n 2]

namespace Serves

section
variable (h : Serves run F F₀ T)
include h

private theorem gauge {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n) (pos : ∀ i, 1 ≤ n i) {same}
    (blind : Indifferent same n) : Gauge Γ (fun i => F₀ (n i)) (fun i => T (n i)) same := by
  obtain ⟨c, bound⟩ := h.bound
  refine ⟨_, _, ⟨h.poly hn, blind.comp F₀⟩, hn.un_succ.bd.pow c, fun i => ⟨?_, mod_cast bound _ (pos i)⟩⟩
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _))

/-- The steps of `𝓘₁`. -/
private theorem timed_idealSample {Γ : Ctx} {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Based (K i)] [∀ i, Enumeration (Conjugation (K i))] {b : ∀ i, Fin (finrank ℚ (K i)) → K i} {ε sSq : Γ.ι → ℚ}
    {u : ∀ i, K i} {x : ∀ i, Aux (K i)} (h1 : Poly Γ fun i => (1 : K i)) (hn : PolyU Γ fun i => finrank ℚ (K i))
    (hb : Poly Γ b) (hε : Poly Γ ε) (hs : Poly Γ sSq) (hu : Poly Γ u) (hx : Poly Γ x)
    (ok : ∀ i, Part1.Ok (finrank ℚ (K i)) (Part1.draw (idealDraw (b i) (ε i) (u i) (sSq i) (x i)))) :
    Timed Γ runAll (fun i => (idealSample (b i) (ε i) (u i) (sSq i) (x i)).subst run)
      (fun i => F (finrank ℚ (K i))) fun i => F (finrank ℚ (K i)) := by
  dsimp only [idealSample, bind_eq, Alg.subst, subst_step]
  keep dual := poly_subDual h1 (fun _ => le_rfl) hb
  keep form := poly_double (poly_intGram h1 (fun _ => le_rfl) hx.fst.snd dual)
  keep inner := poly_innGram h1 (fun _ => le_rfl) hx.snd.snd dual
  keep center := .lam (enum_degree h1) (by poly)
  let q i := idealDraw (b i) (ε i) (u i) (sSq i) (x i)
  have query : Poly Γ q := poly_draw hn form inner hx.snd.fst center hs hε
  have valid i := ok_callRank (ok i)
  have call : PolyT Γ fun i => InterfaceCode.q (S := Part1) (Part1.draw (q i)) :=
    (PolyT.const _).cons (PolyT.cons (Γ := Γ) (b := fun i => enc (q i)) (.const _) query)
  have timed := h.served.call call valid
  obtain ⟨c, short⟩ := h.served.sure
  replace timed : Timed Γ runAll (fun i => run (Part1.draw (q i))) _ _ :=
    ⟨timed.feas.resize_sure (feas_askDraw (c := c) query).small fun i a out => short _ (valid i) a out,
      timed.events, timed.fits⟩
  exact timed.bind (fun _ _ ⟨_, h, mem⟩ => h _ mem) (.step [30, 6, 3] .var)

end

variable {𝓢 : Setting} {draw : ∀ q, Alg runSig (drawSig.Answer q)} (answers : AnswersOn (S := drawSig) 𝓢.circuits draw)
  (h : Serves (Part1.runs 𝓢.even draw) F F₀ T)
include answers h

/-- ONE Las Vegas program for an algorithm over Part 1 that makes `E poly` executions and rounds on average. They are
carried out one after the other, on lattices of rank at most `n` (proof of Theorem 26.3). -/
theorem exists_vegas {ι : Type} {ρ γ : ι → Type} [∀ i, Enc (ρ i)] [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)]
    {x : ∀ i, ρ i} {n E p : ι → ℕ} {R : ι → ℝ} {t : ∀ i, Alg Part1 (γ i)} (hn : PolyU (.given x) n) (pos : ∀ i, 1 ≤ n i)
    (feas : ∀ c, Feas (.given x) (fun _ => part1Bits c) t) (ok : ∀ i, (t i).Asks part1Ans (Part1.Ok (n i)))
    (hp : PBd (.given x) p) (events : ∀ i, (t i).wp (part1Laws.fn 1) 1 0 ≤ (p i * E i : ℕ))
    (count : ∀ i, E i + 1 ≤ R i * 2) : ∃ᵈ (s : Resumed) (C₀ : ℕ) (e : ℕ), ∃ books : Books, ∀ i, ∀ C ≥ C₀,
      (OnWritten (x i) _ fun β σ => RunsCircuits σ s.prog 𝓢.circuits ((t i).subst (Part1.texts 𝓢.even))
        (books σ.told (enc (n i))).1 ∧ CircuitQubits s.prog σ.told σ.input (T (n i) * β ^ C)) ∧
      ∀ good, ((t i).Sure part1Ans fun y => leafCount y ≤ (leafCount (x i) + 2) ^ e → good y) →
        VegasGiven s.prog (x i) (fun β => R i * (T (n i) * β ^ C)) (T (n i) * · ^ C) good := by
  have many : TimedMany (.given x) (fun i => (t i).subst (Part1.runs 𝓢.even draw)) E (fun i => F₀ (n i))
      fun i => F₀ (n i) := by
    refine h.served.subst_many h.refines (fun _ => part1Bits_le) feas (hp.add (.const 1))
      (fun i => (events i).trans (by gcongr; omega)) fun i => (ok i).mono fun q call => ?_
    have factor : (1 : ℝ) ≤ (p i + 1 : ℕ) := mod_cast Nat.succ_pos _
    have size_le := (h.le_of_ok call).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) factor)
    exact ⟨ok_callRank call, size_le, size_le⟩
  have size := h.gauge hn pos (same := Eq on fun i => enc (n i)) fun _ _ e => Enc.Injective.inj e
  obtain ⟨s, C₀, e, books, H⟩ := exists_vegasGiven answers (u := fun i => (t i).subst (Part1.texts 𝓢.even))
    (by simp only [subst_subst]; exact many) size size (fun _ => le_rfl) count
  exact ⟨s, C₀, e, books, fun i C hC => (H i C hC).imp_right fun vegas good sure =>
    vegas good (by rw [subst_subst]; exact h.refines.sure_subst sure)⟩

section
variable {ι : Type} {K ρ : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, GaloisOverReal (K i)]
  [∀ i, Enc (ρ i)] {x : ∀ i, ρ i} {k : ι → ℕ} (count : ∀ i, k i = conjugationCount (K i))
  (hn : PolyU (.given x) fun i => finrank ℚ (K i))
include count hn

/-- The case of Theorem 26.3. -/
private theorem exists_vegas_ideal {γ : ι → Type} [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] {t : ∀ i, Alg Part1 (γ i)}
    (feas : ∀ c, Feas (.given x) (fun _ => part1Bits c) t) (ok : ∀ i, (t i).Asks part1Ans (Part1.Ok (finrank ℚ (K i))))
    {r : ι → ℕ} (hr : PBd (.given x) r)
    (events : ∀ i, (t i).wp (part1Laws.fn 1) 1 0 ≤ idealCount (finrank ℚ (K i)) (conjugationCount (K i)) (r i)) :
    ∃ᵈ (s : Resumed) (C₀ : ℕ) (e : ℕ), ∃ books : Books, ∀ i, ∀ C ≥ C₀, let n := finrank ℚ (K i)
      (OnWritten (x i) _ fun β σ => RunsCircuits σ s.prog 𝓢.circuits ((t i).subst (Part1.texts 𝓢.even))
        (books σ.told (enc n)).1 ∧ CircuitQubits s.prog σ.told σ.input (longQubits T C n (k i) β)) ∧
      ∀ good, ((t i).Sure part1Ans fun y => leafCount y ≤ (leafCount (x i) + 2) ^ e → good y) →
        VegasGiven s.prog (x i) (longSteps T C n (k i)) (longQubits T C n (k i)) good :=
  h.exists_vegas answers hn (fun _ => finrank_pos) feas ok
    (((PBd.const (2 ^ 8)).mul (hn.bd.pow 3)).mul (hr.add (.const 1))) events
    fun i => (pow_log_add_one_le one_le_conjCount).trans_eq (by rw [count])

/-- ONE Las Vegas program carries out `shortVectors` for the bases `b i`. -/
theorem short [∀ i, Based (K i)] [∀ i, Enumeration (Conjugation (K i))] (hC : 1 ≤ 𝓢.C₂) {m : ι → ℕ}
    {b : ∀ i, Fin (m i) → K i} {w} (prepared : (Ctx.given x).Le ((Ctx.given x).on w) fun i => i)
    (one : Poly ((Ctx.given x).on w) fun i => (1 : K i))
    (conj : PolyEnum ((Ctx.given x).on w) fun i => Conjugation (K i)) (hb : Poly ((Ctx.given x).on w) b)
    (ok : ∀ i, IsSubBasis (b i)) (dev : ∀ i, Deviation (K i) 𝓢.C₂) :
    ∃ᵈ (s : Resumed) (C₀ : ℕ), ∃ books : Books, ∀ i, ∀ C ≥ C₀,
      let n := finrank ℚ (K i); let t := shortVectors 𝓢.C₂ (b i)
      (OnWritten (x i) _ fun β σ => RunsCircuits σ s.prog 𝓢.circuits (t.subst (Part1.texts 𝓢.even))
        (books σ.told (enc n)).1 ∧ CircuitQubits s.prog σ.told σ.input (longQubits T C n (k i) β)) ∧
      ∀ good, t.Sure part1Ans good → VegasGiven s.prog (x i) (longSteps T C n (k i)) (longQubits T C n (k i)) good := by
  obtain ⟨s, C₀, _, books, H⟩ := h.exists_vegas_ideal answers count hn (t := fun i => shortVectors 𝓢.C₂ (b i))
    (fun _ => (feas_shortVectors hC conj one hn.bd hb ok).le prepared)
    (fun i => have ⟨_, _, _, _, _, basis⟩ := ok i; shortVectors_asks hC basis)
    ((pbd_rounds_dual one hn.bd hb ok).le prepared)
    fun i => have ⟨_, _, _, _, _, basis⟩ := ok i; shortVectors_events hC basis (dev i)
  exact ⟨s, C₀, books, fun i C le => (H i C le).imp_right fun vegas _ sure => vegas _ (sure.mono fun _ ok _ => ok)⟩

end

omit answers h in
private abbrev _root_.QL.NumberFields.FieldInp.Draws (F : FieldInp) (B : Matrix (Fin F.n) (Fin F.n) ℚ) (ε σ : ℚ)
    (u : Fin F.n → ℚ) (χ : AuxCoords F.n F.k) : Prop :=
  Part1.Ok F.n (Part1.draw (idealDraw (F.rows B) ε (element F.o u) σ (F.aux χ)))

/-- The input of `𝓘₁`. -/
private structure DrawInp : Type extends FieldInp where
  B : Matrix (Fin toFieldInp.n) (Fin toFieldInp.n) ℚ
  (ε σ : ℚ)
  u : Fin toFieldInp.n → ℚ
  χ : AuxCoords toFieldInp.n k
  ok : toFieldInp.Draws B ε σ u χ

/-- ONE program for `𝓘₁`, which executes the circuit once, with a law that its call allows. -/
private theorem exists_sample : ∃ᵈ (s : Long.Source) (C₀ : ℕ), ∃ books, ∀ p : DrawInp, ∀ C ≥ C₀,
    ∀ {Y : Type} {f : (Fin p.n → ℤ) → Y} {D : Set Y → ℝ} {y},
      (∀ μ ∈ drawLaws (idealDraw (p.rows p.B) p.ε (element p.o p.u) p.σ (p.aux p.χ)),
        ∀ A, |μ.prob {z | f z ∈ A} - D A| ≤ y) →
      RunsGiven s.prog books (enc p.n) (p.x, p.B, p.ε, p.σ, p.u, p.χ) 𝓢.circuits 0
        ((idealSample (p.rows p.B) p.ε (element p.o p.u) p.σ (p.aux p.χ)).subst (Part1.texts 𝓢.even))
        (longQubits T C p.n p.k) (longQubits T C p.n p.k) (Samples (p.x, p.B, p.ε, p.σ, p.u, p.χ) C f D y) := by
  obtain ⟨_, prepared, -, known, rest⟩ := known_of_tables DrawInp.toFieldInp (fun p => (p.B, p.ε, p.σ, p.u, p.χ))
  have degree := degree_of_tables DrawInp.toFieldInp (fun p => (p.B, p.ε, p.σ, p.u, p.χ))
  have size :=
    (h.gauge degree (·.gives.degree_pos) (same := Eq on fun p => enc p.n) fun _ _ e => Enc.Injective.inj e).mono
    (fun p => h.le_of_ok p.ok) fun _ => le_rfl
  have basis := known.rows known.n.bd rest.fst
  have error := rest.snd.fst
  have width := rest.snd.snd.fst
  have center := poly_elt known.one rest.snd.snd.snd.fst
  have data := known.aux rest.snd.snd.snd.snd
  have timed := (h.timed_idealSample known.one known.n basis error width center data (·.ok)).le prepared
  obtain ⟨s, C₀, books, H⟩ := exists_runsGiven answers (u := fun p : DrawInp =>
      (idealSample (p.rows p.B) p.ε (element p.o p.u) p.σ (p.aux p.χ)).subst (Part1.texts 𝓢.even))
    (by simp only [subst_subst]; exact timed) size size fun _ => le_rfl
  obtain ⟨e, short⟩ := exists_short timed.feas.small
  refine ⟨s, max C₀ e, books, fun p C hC Y f D y near => (H p C (le_of_max_le_left hC)).imp fun μ below =>
    ⟨(below.sure (Sure.bind (subst_subst .. ▸ short C (le_of_max_le_right hC) p) fun y ok => .pure ⟨y, rfl, ok⟩)).ge,
      near_of_below below fun A => ?_⟩⟩
  let q := idealDraw (p.rows p.B) p.ε (element p.o p.u) p.σ (p.aux p.χ)
  have ideal := abs_le.1 (near q.law (fun valid => by simpa [q] using valid.eps_pos.le) A)
  have bound (P : (Fin p.n → ℤ) → Prop) {z} (hz : ∀ μ ∈ drawLaws q, μ.prob {a | P a} ≤ z) :
      ((idealSample (p.rows p.B) p.ε (element p.o p.u) p.σ (p.aux p.χ)).subst (Part1.runs 𝓢.even draw)).prob runLaws P ≤
        .ofReal z := (h.refines.wp _ (ok_callRank p.ok) _).trans (prob_ask_le (L := drawLaws) (q := q) (P := P) hz)
  rw [subst_subst]
  refine ⟨by linarith [q.law.pr_nonneg {z | f z ∈ A}, ideal.2], by linarith [q.law.pr_le_one {z | f z ∈ A}, ideal.1],
    bound _ fun μ hμ => by linarith [(abs_le.1 (near μ hμ A)).2], bound _ fun μ hμ => ?_⟩
  exact (μ.pr_compl {z | f z ∈ A}).trans_le (by linarith [(abs_le.1 (near μ hμ A)).1])

variable (hC : 1 ≤ 𝓢.C₂) {𝒦 : Fields}
  (dev : ∀ (K : Type) [Field K] [NumberField K] [GaloisOverReal K], 𝒦 K → deviating 𝓢.C₂ K)
include hC dev

private theorem forms : ∃ᵈ (s : Resumed) (C₀ : ℕ), ∀ C ≥ C₀, ExecutesForms 𝓢 𝒦 s.prog (longQubits T C) ∧
    FormsOnIdeals 𝒦 s.prog (idealC 𝓢.C₂) (longSteps T C) (longQubits T C) := by
  obtain ⟨_, prepared, -, known, hB⟩ := read_idealInp (C₂ := 𝓢.C₂)
  have ne (p : IdealInp 𝓢.C₂) : spanIdeal (p.rows p.B) ≠ 0 := p.basis.basisIn.spanIdeal_ne_zero
  obtain ⟨s, C₀, _, books, H⟩ := h.exists_vegas_ideal answers (fun p => eq_conjCount p.c) (degree_of_tables ..)
    (t := fun p : IdealInp 𝓢.C₂ => (integralForm 𝓢.C₂ (spanIdeal (p.rows p.B))).bind fun r => .pure (p.formCoords r))
    (fun _ => ((feas_integralForm hC known.enum known.one known.n.bd hB ne).bind (.pure (by poly))).le prepared)
    (fun p => (integralForm_asks hC (ne p)).bind fun _ _ => .pure)
    ((pbd_rounds_forms known.one known.n.bd hB ne).le prepared) fun p => integralForm_events hC (ne p) p.dev
  refine ⟨s, C₀, fun C le => ⟨⟨books, fun F hF B 𝔪 basis => ?_⟩, fun K _ _ _ hK n k o c x B 𝔪 hx hB => ?_⟩⟩
  · exact spanIdeal_eq basis ▸ (H ⟨F, B, 𝔪, basis, dev _ hF _ .refl⟩ C le).1
  obtain ⟨K', _, φ, rfl⟩ := exists_subfield o
  exact (H ⟨hx.inp φ, B, _, FieldInp.basis (F := hx.inp φ) rfl hB, dev _ hK _ φ⟩ C le).2 _
    ((FieldInp.forms_sure (F := hx.inp φ) rfl hC hB rfl).bind fun _ form => .pure fun _ => form)

private theorem vectors : ∃ᵈ (s : Resumed) (C₀ : ℕ), ∀ C ≥ C₀, ExecutesVectors 𝓢 𝒦 s.prog (longQubits T C) ∧
    ShortInIdeals 𝒦 s.prog (idealC 𝓢.C₂) (longSteps T C) (longQubits T C) := by
  obtain ⟨_, prepared, -, known, hB⟩ := read_idealInp (C₂ := 𝓢.C₂)
  obtain ⟨s, C₀, books, H⟩ := h.short answers (fun p => eq_conjCount p.c) (degree_of_tables ..) hC prepared
    known.one known.enum hB (·.isSubBasis) (·.dev)
  refine ⟨s, C₀, fun C le => ⟨⟨books, fun F hF B I basis => (H ⟨F, B, I, basis, dev _ hF _ .refl⟩ C le).1⟩,
    fun K _ _ _ hK => ?_⟩⟩
  suffices ∀ n (hn : finrank ℚ K = n) k (o : Basis (Fin n) ℤ (𝓞 K)) c (x : Tables n k) (B : Matrix _ _ ℚ) I,
      x.Gives o c → IsIdealBasis I (fun i => element o (B i)) → VegasGiven s.prog (x, B) (longSteps T C n k)
        (longQubits T C n k) fun r : Matrix (Fin n) (Fin n) ℤ =>
          IsShortSet (idealC 𝓢.C₂) I fun i => ∑ j, r (i.cast hn) j • element o (B j)
    from this _ rfl
  intro n hn k o c x B I hx hB
  obtain ⟨K', _, φ, rfl⟩ := exists_subfield o
  exact (H ⟨hx.inp φ, B, _, FieldInp.basis (F := hx.inp φ) rfl hB, dev _ hK _ φ⟩ C le).2 _
    (FieldInp.vectors_sure (F := hx.inp φ) rfl hC hB hn)

private theorem subfields : ∃ᵈ (s : Resumed) (C₀ : ℕ), ∀ C ≥ C₀, ExecutesSubfields 𝓢 𝒦 s.prog (longQubits T C) ∧
    ShortInSubfields 𝒦 s.prog (idealC 𝓢.C₂) (longSteps T C) (longQubits T C) := by
  obtain ⟨_, prepared, -, known, hB⟩ := read_subInp (C₂ := 𝓢.C₂)
  obtain ⟨s, C₀, books, H⟩ := h.short answers (fun p => eq_conjCount p.c) (degree_of_tables ..) hC prepared
    known.one known.enum hB (·.basis) (·.dev)
  refine ⟨s, C₀, fun C le => ⟨⟨books, fun F hF E A B I _ basis =>
    (H ⟨F, _, A, B, ⟨E, _, inferInstance, _, I, basis⟩, dev _ hF _ .refl⟩ C le).1⟩,
    fun K _ _ _ hK E n k o c x A B I hx _ hB => ?_⟩⟩
  obtain ⟨K', _, φ, rfl⟩ := exists_subfield o
  obtain ⟨basis, sure⟩ := FieldInp.subfields_sure (F := hx.inp φ) rfl hC hB
  exact (H ⟨hx.inp φ, _, A, B, basis, dev _ hK _ φ⟩ C le).2 _ sure

private theorem samples : ∃ᵈ (s : Resumed) (s₁ : Long.Source) (C₀ : ℕ), ∀ C ≥ C₀,
    ExecutesSamples 𝓢 𝒦 (idealC 𝓢.C₂) (longQubits T C) s.prog s₁.prog ∧
    SamplesInIdeals 𝒦 (idealC 𝓢.C₂) (longSteps T C) (longQubits T C) s.prog s₁.prog C := by
  obtain ⟨_, prepared, -, known, hB, hε⟩ := read_auxInp (C₂ := 𝓢.C₂)
  obtain ⟨s₀, C₀, e, books₀, H₀⟩ := h.exists_vegas_ideal answers (fun p => eq_conjCount p.c) (degree_of_tables ..)
    (t := fun p : AuxInp 𝓢.C₂ => (idealAux 𝓢.C₂ (p.rows p.B) p.ε).bind fun r => .pure (p.auxCoords r))
    (fun _ => ((feas_idealAux known.one hB hε hC known.enum known.n.bd (·.isSubBasis)).bind
      (.pure (by poly))).le prepared)
    (fun p => (idealAux_asks p.basis hC).bind fun _ _ => .pure)
    ((pbd_rounds_dual known.one known.n.bd hB (·.isSubBasis)).le prepared)
    fun p => idealAux_events p.basis hC p.dev
  obtain ⟨s₁, C₁, books₁, H₁⟩ := h.exists_sample answers
  refine ⟨s₀, s₁, max (max C₀ e) (C₁ * (e + 2)), fun C le => ?_⟩
  obtain ⟨⟨le₀, long⟩, raised⟩ := (max_le_iff.1 le).imp_left max_le_iff.1
  have le₁ : C₁ ≤ C := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans raised
  refine ⟨⟨books₀, books₁, fun F hF B ε I basis h0 h1 => ⟨(H₀ ⟨⟨F, B, I, basis, dev _ hF _ .refl⟩, ε⟩ C le₀).1,
    fun σ u χ wide out => ?_⟩⟩, fun K _ _ _ hK n k o c x B ε I hx hB ⟨h0, h1⟩ => ?_⟩
  · have ok := idealDraw_ok basis hC h0 h1 ((idealAux_sure basis hC h0 h1).subst (sure_texts _) _ out) wide
      (element F.o u)
    exact fun κ input given => (H₁ ⟨F, B, ε, σ, u, χ, ok⟩ C le₁ (f := id) (D := 0) (y := 1)
      (fun μ _ _ => by simpa [abs_of_nonneg (μ.pr_nonneg _)] using μ.pr_le_one _) κ input given).1
  obtain ⟨K', _, φ, rfl⟩ := exists_subfield o
  have basis := FieldInp.basis (F := hx.inp φ) rfl hB
  refine (H₀ ⟨⟨hx.inp φ, B, _, basis, dev _ hK _ φ⟩, ε⟩ C le₀).2 _
    ((idealAux_sure basis hC h0 h1).bind fun χ ok => .pure fun short =>
      ⟨short.trans (Nat.pow_le_pow_right (by omega) long), fun σ u wide => ?_⟩)
  rw [← (hx.inp φ).aux_auxCoords χ] at ok
  have once := H₁ ⟨hx.inp φ, B, ε, σ, u, _, FieldInp.draw_ok (F := hx.inp φ) rfl hC hB h0 h1 ok wide u⟩ C₁ le_rfl
    fun _ hμ => FieldInp.draw_near (F := hx.inp φ) rfl hC hB h0 h1 ok wide u hμ
  have ⟨_, bound⟩ := h.bound
  have nonneg : 0 ≤ T (finrank ℚ K') :=
    nonneg_of_mul_nonneg_right ((by positivity : (0 : ℝ) ≤ _).trans (bound _ finrank_pos)) (by positivity)
  have lengths {χ : AuxCoords (finrank ℚ K') k} (short : leafCount χ ≤ (leafCount (x, B, ε) + 2) ^ e) :
      leafCount (x, B, ε, σ, u, χ) ≤ leafCount (x, B, ε, σ, u) +
        (leafCount (x, B, ε, σ, u) + 2) ^ e := by
    have part : leafCount (x, B, ε) + 2 ≤ leafCount (x, B, ε, σ, u) + 2 := by simp [leafCount]
    refine le_trans (le_of_eq ?_) (Nat.add_le_add_left (short.trans (Nat.pow_le_pow_left part _)) _)
    simp [leafCount, add_assoc]
  exact (ReturnsGiven.after (fun κ input given => (once κ input given).2) nonneg (lengths short) raised).imp
    fun _ => (·.mono le₁)

/-- Theorem 26.3 and Propositions 30.5, 30.6, of programs that carry out the algorithms of Section 30. -/
theorem onIdeals : ∃ᵈ (P : Programs) (C₀ : ℕ), ∀ C ≥ C₀,
    𝓢.Executed 𝒦 (idealC 𝓢.C₂) (longQubits T C) P.forms.prog P.vectors.prog P.subfields.prog P.aux.prog P.sample.prog ∧
    OnIdeals 𝒦 (idealC 𝓢.C₂) (longSteps T C) (longQubits T C) C P.forms.prog P.vectors.prog P.subfields.prog P.aux.prog
      P.sample.prog := by
  obtain ⟨s₀, C₀, forms⟩ := h.forms answers hC dev
  obtain ⟨s₁, C₁, vectors⟩ := h.vectors answers hC dev
  obtain ⟨s₂, C₂, subfields⟩ := h.subfields answers hC dev
  obtain ⟨s₃, s₄, C₃, samples⟩ := h.samples answers hC dev
  refine ⟨⟨s₀, s₁, s₂, s₃, s₄⟩, max (max C₀ C₁) (max C₂ C₃), fun C le => ?_⟩
  obtain ⟨runs₀, forms⟩ := forms C (by omega)
  obtain ⟨runs₁, vectors⟩ := vectors C (by omega)
  obtain ⟨runs₂, subfields⟩ := subfields C (by omega)
  obtain ⟨runs₃, samples⟩ := samples C (by omega)
  exact ⟨⟨runs₀, runs₁, runs₂, runs₃⟩, by rw [idealC]; positivity, forms, vectors, subfields, samples⟩

end Serves

/-- The four statements, with the circuit of Proposition 7.3, for fields for which `C₂` is as in Lemma 29.11. -/
theorem exists_printed (C₂ : ℕ) (hC : 1 ≤ C₂) {𝒦 : Fields}
    (dev : ∀ (K : Type) [Field K] [NumberField K] [GaloisOverReal K], 𝒦 K → deviating C₂ K) :
    ∃ᵈ (P : Programs) (C₀ : ℕ), ∀ CT ≥ C₀,
      PrintedIdeals 𝒦 (idealC C₂) C₂ CT P.forms.prog P.vectors.prog P.subfields.prog P.aux.prog P.sample.prog := by
  obtain ⟨t, ht⟩ := exists_server
  obtain ⟨P, C₀, H⟩ := Serves.onIdeals (𝓢 := .printed C₂) ht.answersOn (serves_runs ht) hC dev
  exact ⟨P, C₀, fun CT le => by
    have := H CT le
    rwa [longSteps_TT, longQubits_TT] at this⟩

end QL.NumberFields
