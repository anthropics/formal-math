/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Stab.Conversion.Rules
import QL.P01.Pair.Signs
public import QL.P01.Pair.Prepare.Recover
public import QLStatement.P01.Lemmas.Five.Numbers
public import QL.Close.Long.Hosted
import QL.P01.Adjoint.Poly.Params
import QL.P01.Adjoint.Chains.Params
import QL.P01.Four.Groups.Steps
import QLStatement.P01.Keys.ModuleLWE
public import QLStatement.P01.Lemmas.Five.Rows
import QL.P01.Four.Groups.Prepared

/-! # Sections 34 to 37 for the circuits and in the words of the trusted definitions -/

public section

/-! ## Section 34.2 -/

namespace QL.Pair

/-- Lemma 34.6 on strings, from `recover_eq`. -/
theorem samplesRecovered [Sines] : SamplesRecovered := by
  intro ι _ _ r d ν D RM aSq R₁Sq h Y z coords spans short approx
  let : Enumeration ι := ⟨Finset.univ.toList, Finset.nodup_toList _, by simp⟩
  obtain rfl : Y = fun j => h.good.vec (z j) := funext fun j => Subtype.ext (coords j)
  have recovered := h.recover_eq (aSq * R₁Sq) ⟨spans, short⟩ approx
  rw [h.forward_eq, h.backward_toStr, Scheme.Ok.forward, h.good.toStore_of_mem ⟨spans, short⟩]
  exact funext fun j => (congrArg (intSolve D.e) (congrFun recovered j)).trans (h.isBasis_e.intSolve_latticePoint _)

end QL.Pair

/-! ## Section 35 -/

namespace QL.Adjoint

section
variable {A : Type} [Ring A] {q a : Submodule ℤ A}

private theorem mem_coset_one {x : A} : x ∈ coset 1 a ↔ x - 1 ∈ a :=
  ⟨fun ⟨_, hX, e⟩ => by simpa [← e] using hX, fun hx => ⟨_, hx, by simp⟩⟩

variable (h : NilRing q) (ha : IsIdeal q a)

private theorem image_sub : Units.val '' ((ha.sub h).map (adjoint q h).subtype) = coset 1 a := by
  refine Set.ext fun x => ⟨?_, fun ⟨X, hX, e⟩ => ⟨_, ⟨h.onePlus ⟨X, ha.le hX⟩, by simpa [IsIdeal.mem_sub], rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact mem_coset_one.2 hg
  · simpa using e

private theorem mem_coset {g g' : adjoint q h} (mem : g⁻¹ * g' ∈ ha.sub h) : g'.1.1 ∈ coset g.1.1 a :=
  ⟨_, mem, by simp⟩

include h ha in
/-- The homomorphism `IsIdeal.coset`, for the groups `1 + a` and `1 + a'` as subgroups of the units of `A`. -/
private theorem exists_layerHom {a' : Submodule ℤ A} (ha' : IsIdeal q a') (square : a * a ≤ a') {H H' : Subgroup Aˣ}
    (eH : Units.val '' H = coset 1 a) (eH' : Units.val '' H' = coset 1 a') :
    ∃ (_ : (H'.subgroupOf H).Normal) (φ : Multiplicative a →* H ⧸ H'.subgroupOf H),
      (∀ (X : a) (g : H), g.1.1 = 1 + X.1 → φ (.ofAdd X) = QuotientGroup.mk g) ∧ Function.Surjective φ ∧
      ∀ X : a, φ (.ofAdd X) = 1 ↔ X.1 ∈ a' := by
  have mem {g : Aˣ} : g ∈ H ↔ g.1 - 1 ∈ a := by rw [← mem_coset_one, ← eH, Units.val_injective.mem_set_image]; rfl
  have mem' {g : Aˣ} : g ∈ H' ↔ g.1 - 1 ∈ a' := by rw [← mem_coset_one, ← eH', Units.val_injective.mem_set_image]; rfl
  let e : ha.sub h ≃* H :=
    { toFun g := ⟨g.1.1, mem.2 g.2⟩
      invFun g := ⟨⟨g.1, ha.le (mem.1 g.2)⟩, mem.1 g.2⟩
      map_mul' _ _ := rfl }
  have image : ((ha'.sub h).subgroupOf (ha.sub h)).map e = H'.subgroupOf H :=
    Subgroup.ext fun g => (Subgroup.mem_map_equiv (f := e)).trans (mem' (g := g.1)).symm
  have normal : (H'.subgroupOf H).Normal := image ▸ Subgroup.Normal.map inferInstance _ e.surjective
  obtain ⟨hom, onto, kernel, -⟩ := ha.layer h ha' square
  let quotient := QuotientGroup.congr _ _ e image
  refine ⟨normal, quotient.toMonoidHom.comp (.mk' (fun X => ha.coset h ha' X.toAdd) hom), fun X g value => ?_,
    quotient.surjective.comp onto, fun X => quotient.map_eq_one_iff.trans (kernel X)⟩
  exact congrArg QuotientGroup.mk (Subtype.ext (Units.ext value.symm))

end

/-- Lemma 35.1 in any ring with identity that contains `𝔮̄`. Its parts are `adjoint`, `card_adjoint`,
`IsIdeal.normal_sub`, `IsIdeal.cosets` and `IsIdeal.layer`, which the later proofs use. -/
theorem adjointGroups {A : Type} [Ring A] {q : Submodule ℤ A} (h : NilRing q) : Groups q where
  group := by
    refine ⟨adjoint q h, Set.ext fun x => ⟨?_, fun ⟨X, hX, e⟩ => ?_⟩, card_adjoint h⟩
    · exact fun ⟨_, hg, e⟩ => e ▸ mem_coset_one.2 hg
    · exact ⟨_, (h.onePlus ⟨X, hX⟩).2, by simpa using e⟩
  normal a ha := by
    refine ⟨_, image_sub h ha, fun g hg => ?_⟩
    have mem : g ∈ adjoint q h := mem_coset_one.1 hg
    exact ⟨fun _ ⟨γ, hγ, e⟩ => ⟨_, (ha.normal_sub h).conj_mem γ hγ ⟨g, mem⟩, e ▸ rfl⟩, ha.cosets h ⟨g, mem⟩⟩
  layer a a' ha ha' _ square := by
    refine ⟨fun _ _ => exists_layerHom h ha ha' square, fun central g hg X hX => ?_⟩
    exact mem_coset h ha' ((ha.layer h ha' square).2.2.2 central ⟨g, mem_coset_one.1 hg⟩ ⟨X, ha.le hX⟩ hX)

section
variable {Q : Type} [NonUnitalRing Q] {c : ℕ} (hc : 1 ≤ c)
  (zero : ∀ (x : Q) (l : List Q), l.length + 1 = c → l.foldl (· * ·) x = 0)
include hc zero

open scoped Pointwise in
private theorem nilRing_span {A : Type} [Ring A] (f : Q →ₙ+* A) : NilRing (.span ℤ (Set.range f)) := by
  have products (n : ℕ) : ∀ u ∈ Set.range f ^ (n + 1), ∃ x l, List.length l = n ∧ f (l.foldl (· * ·) x) = u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rintro _ ⟨u, hu, _, ⟨y, rfl⟩, rfl⟩
      obtain ⟨x, l, length, rfl⟩ := ih u hu
      exact ⟨x, l ++ [y], by simpa, by simp⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hc
  refine ⟨?_, _, hc, ?_⟩
  · rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    exact ⟨x * y, map_mul ..⟩
  · rw [Submodule.span_pow, Submodule.span_eq_bot]
    intro u hu
    obtain ⟨x, l, length, rfl⟩ := products n u hu
    rw [zero x l (congrArg _ length), map_zero]

private theorem groups_span {A : Type} [Ring A] {f : Q →ₙ+* A} (inj : Function.Injective f) :
    Groups (.span ℤ (Set.range f)) ∧ Nat.card (Submodule.span ℤ (Set.range f)) = Nat.card Q := by
  have image : Submodule.span ℤ (Set.range f) = LinearMap.range f.toAddMonoidHom.toIntLinearMap :=
    Submodule.span_eq (LinearMap.range f.toAddMonoidHom.toIntLinearMap)
  have e : Q ≃ Submodule.span ℤ (Set.range f) := image ▸ Equiv.ofInjective f inj
  exact ⟨adjointGroups (nilRing_span hc zero f), Nat.card_congr e.symm⟩

omit hc zero in
/-- PAPER. Lemma 35.1, for a finite ring `Q` in which all products of `c` elements vanish, in the ring that is obtained
by adjoining an identity element. -/
theorem adjointGroups_unitization [Finite Q] (hc : 1 ≤ c)
    (zero : ∀ (x : Q) (l : List Q), l.length + 1 = c → l.foldl (· * ·) x = 0) :
    let q : Submodule ℤ (Unitization ℤ Q) := .span ℤ (Set.range Unitization.inr)
    Groups (A := Unitization ℤ Q) q ∧ Nat.card q = Nat.card Q :=
  groups_span hc zero (A := Unitization ℤ Q)
    (f := ⟨⟨Unitization.inr, Unitization.inr_mul ℤ⟩, Unitization.inr_zero ℤ, Unitization.inr_add ℤ⟩)
    Unitization.inr_injective

end

end QL.Adjoint

namespace QL.Pair

open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℚ} {L N : Submodule ℤ (ι → ℚ)} {Ω : EndStr ι} {κ j₀ : ℕ}
  {c : ℕ → Submodule ℤ (Matrix ι ι ℚ)}

/-- PAPER. After Definition 35.4: elements `x_t` and numbers `ε_t` exist. -/
theorem exists_adapted (hP : IsPair S N L) (hc : IsChain (rr L N Ω) c j₀) :
    ∃ (x : Fin (Module.finrank ℤ (rr L N Ω)) → Matrix ι ι ℚ) (ε : _), Adapted (rr L N Ω) (c 0) x ε :=
  let : Enumeration ι := .ofEquiv _ (Fintype.equivFin ι).symm
  ⟨_, _, Adaptable.adapted ⟨hP.fg_rr, rfl, hc.le, hc.two_smul_le (Nat.zero_le _)⟩⟩

/-- PAPER. Definition 35.4, first item, and the sentence after it: the families `(a_t)`, and the strings of `κ D - D₂`
bits, where `2^D₂ = [𝔯 : 𝔮]`, are in bijection with the elements of `Γ(𝔮)`. -/
theorem bijective_strings (hP : IsPair S N L) (hκ : 2 ≤ κ) (hc : IsChain (rr L N Ω) c j₀) {D : ℕ}
    {x : Fin D → Matrix ι ι ℚ} {ε : Fin D → ℕ} (hx : Adapted (rr L N Ω) (c 0) x ε) :
    (∀ g, ∃! a : Fin D → ℕ, (∀ t, a t < 2 ^ κ / ε t) ∧
      g = Gam.of L ((2 : ℤ) ^ κ • N) (c 0) (∑ t, (a t * ε t) • x t)) ∧
    (c 0).toAddSubgroup.relIndex (rr L N Ω).toAddSubgroup = 2 ^ dimTwo (rr L N Ω) (c 0) ∧
    Function.Bijective fun b : F2.V (κ * D - dimTwo (rr L N Ω) (c 0)) =>
      Gam.of L ((2 : ℤ) ^ κ • N) (c 0) (ofBits κ x ε b) :=
  have h := hc.setup hP hκ
  ⟨h.existsUnique_digits hx, relIndex_eq_two_pow hP.fg_rr hx.two_le, h.bijective_ofBits hx rfl⟩

end QL.Pair

/-! ## Lemmas 36.2 and 37.15 -/

namespace QL.Adjoint

open Pair Real

/-- One program computes the numbers of Definition 36.1. -/
theorem parameters : ∃ᵈ (s : Tape.Source) (C : ℕ), Parameters s.det C := by
  let x (p : genPars.ι) := (UnaryNumber.mk p.1.1, p.1.2.2.D, p.1.2.2.μ, p.1.2.2.R₁sq, p.1.2.2.Rsq)
  have short : PBd (Tape.bare genPars.sz) fun p => leafCount (x p) := by
    have all : Poly genPars fun p => (UnaryNumber.mk p.1.1, UnaryNumber.mk p.1.2.1, p.1.2.2) := ⟨.inp, short_genPars⟩
    have par := all.snd.snd
    exact (all.fst.mk ((GenPar.polyU_D par).toPoly.mk ((GenPar.poly_μ par).mk ((GenPar.poly_R₁sq par).mk
      (GenPar.poly_Rsq par))))).leafCount.via id .sz
  have given : Poly (Tape.shown x genPars.sz) x := ⟨.inp, short.via id .sz⟩
  obtain ⟨lam, kap, len, dd, aSq, sSq, nu, sStarSq, ww, ww', muSum, muBar, sz, szMax, eps₁⟩ :=
    poly_params (Γ := Tape.shown x genPars.sz) (·.2.1) given.fst given.snd.fst given.snd.snd.fst given.snd.snd.snd.fst
      given.snd.snd.snd.snd
  have numbers : Poly (Tape.shown x genPars.sz) fun p => table p.1.1 p.1.2.2.D p.1.2.2.μ p.1.2.2.R₁sq p.1.2.2.Rsq :=
    .mk (lam.toPoly.cons <| kap.toPoly.cons <| len.toPoly.cons <| dd.toPoly.cons <| aSq.toPoly.cons <| nu.toPoly.cons <|
      ww.toPoly.cons <| ww'.cons <| muSum.toPoly.cons <| muBar.toPoly.cons <| sz.cons <| szMax.cons .nil)
      (sSq.cons <| sStarSq.cons <| eps₁.cons .nil)
  obtain ⟨s, c, runs⟩ := numbers.exists_dtime short
  obtain ⟨d, small⟩ := (lam.bd.add (kap.bd.add (dd.bd.add nu.bd))).exists_le
  refine ⟨s, c + d, fun r D μ R₁sq Rsq β h rank bits₁ bits => ?_⟩
  let p : genPars.ι := ⟨(r, β, ⟨D, 0, μ, R₁sq, Rsq⟩), h, Nat.zero_le _, rank, bits₁, bits⟩
  refine ⟨?_, fun x mem => ?_⟩
  · have more : (((β + 2) ^ c : ℕ) : ℝ) ≤ (β + 2) ^ (c + d) := mod_cast Nat.pow_le_pow_right (by omega) le_self_add
    exact (runs p).mono more more fun _ => id
  · refine le_trans ?_ ((small p).trans (Nat.pow_le_pow_right (by omega) le_add_self))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    dsimp only [p]
    omega

private theorem Executions.mono {B B' N : ℕ} {size size' : ℕ → Prop} (h : Executions B size N) (le : B ≤ B')
    (imp : ∀ x, size x → size' x) : Executions B' size' N :=
  h.imp fun _ h => ⟨h.1.trans le, fun x mem => imp x (h.2.1 x mem), h.2.2.trans (by gcongr)⟩

/-- The polynomial factor of Lemma 37.15 for `B = β^C'` and `q = (β^C' + 2)^C₀` is at most `β^C`. -/
private theorem factor_le {β m C₀ C' K e C : ℕ} (hm : m ≤ β) (hβ : 2 ≤ β)
    (hC : 2 * C' + 1 + (C' + 2) * C₀ + (K + e) ≤ C) :
    ((1 + (β ^ C' : ℕ)) * (β ^ C' : ℕ) * ((β ^ C' + 2) ^ C₀ : ℕ) * (2 ^ K * m ^ e) : ℝ) ≤ β ^ C := by
  have one : 1 ≤ β ^ C' := Nat.one_le_pow _ _ (by omega)
  have further : 1 + β ^ C' ≤ β ^ C' * β := by nlinarith
  have size : β ^ C' + 2 ≤ β ^ C' * β ^ 2 := by nlinarith [Nat.pow_le_pow_left hβ 2]
  norm_cast
  calc _ ≤ β ^ C' * β * β ^ C' * (β ^ C' * β ^ 2) ^ C₀ * (β ^ K * β ^ e) := by gcongr
    _ = β ^ (2 * C' + 1 + (C' + 2) * C₀ + (K + e)) := by ring
    _ ≤ β ^ C := Nat.pow_le_pow_right (by omega) hC

/-- PAPER. Lemma 37.15: (a), (b). There are at most `B ≤ β^C'` executions and further steps for an operation. The sizes
are those of Theorems 37.14 and 36.3 (`Pair.SecondCircuit`, `Pair.GeneratorsCircuit`), with their constant `C₀` and with
`β'` for `β`; in (b), `pars` is the set of the parameters `(r, R₁², R²)` of the circuits. This is the case
`a = b = c = ⌈C'⌉` of `Pair.exists_steps_le`. -/
theorem stepCounts :
    ∀ (C₀ : ℕ) (C' : ℝ), 1 ≤ C' → ∃ C : ℕ, ∀ (m k β B N : ℕ) (Rs : ℝ), 1 ≤ k → k ≤ 2 * m → m ≤ β → 2 ≤ β → 1 ≤ Rs →
      Rs ≤ C' * m ^ 2 → B ≤ (β : ℝ) ^ C' →
      (Executions B (fun x => ∃ (k' r β' : ℕ) (Rsq : ℚ), 1 ≤ k' ∧ k' ≤ r ∧ k' ≤ C' * k ∧ r ≤ C' * m ∧ 1 ≤ Rsq ∧
          √Rsq ≤ Rs ∧ β' ≤ (β : ℝ) ^ C' ∧ x ≤ Four.szK k' r Rsq * (β' + 2) ^ C₀) N →
        N ≤ (k * m : ℝ) ^ logb 2 Rs * β ^ C ∧ N ≤ (k * m : ℝ) ^ (2 * logb 2 m) * β ^ C) ∧
      ∀ D μ (pars : Set (ℕ × ℚ × ℚ)) w d, (∀ p ∈ pars, Params p.1 D μ p.2.1 p.2.2 ∧ p.1 ≤ C' * m ∧ √p.2.2 ≤ Rs) →
        IsGreatest ((fun p => ww p.1 D μ p.2.2) '' pars) w → IsGreatest ((fun p => dd p.1 p.2.2) '' pars) d →
        Executions B (fun x => ∃ p ∈ pars, ∃ β' : ℕ, β' ≤ (β : ℝ) ^ C' ∧ x ≤ sz p.1 D μ p.2.2 * (β' + 2) ^ C₀) N →
        (d : ℝ) ≤ C * logb 2 (4 * m) ^ 2 ∧ N ≤ (w : ℝ) ^ (2 * logb 2 m) * (μ.map (· + d)).prod * β ^ C ∧
          (m / C' ≤ D → N ≤ (D : ℝ) ^ (2 * logb 2 m) * (μ.map (· + d)).prod * β ^ C) := by
  intro C₀ C' one_le
  let c := ⌈C'⌉₊
  obtain ⟨C₁, K, e, K₁, K₂, e', steps⟩ := exists_steps_le c c c
  let C := C₁ + (2 * c + 1 + (c + 2) * C₀ + (K + K₁ + K₂ + e + e'))
  refine ⟨C, fun m k β B N Rs hk hkm hm hβ _ hR hB => ?_⟩
  have round {x y : ℕ} (h : x ≤ C' * y) : x ≤ c * y :=
    mod_cast h.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C') y.cast_nonneg)
  have power {x : ℕ} (h : x ≤ (β : ℝ) ^ C') : x ≤ β ^ c :=
    mod_cast h.trans (rpow_le_rpow_of_exponent_le (mod_cast one_le_two.trans hβ) (Nat.le_ceil C'))
  replace hR : Rs ≤ c * m ^ 2 := by grw [hR, Nat.le_ceil C']
  obtain ⟨two, small, one⟩ := steps (m := m) (by omega)
  refine ⟨fun h => ?_, fun D μ pars w d range hw hd h => ?_⟩
  · have ⟨first, second⟩ := two (q := (β ^ c + 2) ^ C₀) hk hkm hR <| h.mono (power hB)
      fun _ ⟨k', r, _, Rsq, one_le, le_r, le_k, r_le, one_le_R, R_le, bits, size⟩ =>
        ⟨k', r, Rsq, one_le, le_r, round le_k, round r_le, one_le_R, R_le, by
          have := zero_le_one.trans (Four.one_le_szK (Rsq := Rsq) one_le (one_le.trans le_r))
          grw [size, power bits, mul_comm]
          simp⟩
    grw [factor_le (C := C) hm hβ (by omega)] at first second
    exact ⟨first, second⟩
  · have ⟨first, second⟩ := one (q := (β ^ c + 2) ^ C₀) <| h.mono (power hB) fun _ ⟨p, mem, _, bits, size⟩ =>
      have ⟨params, r_le, R_le⟩ := range p mem
      ⟨_, _, _, params, round r_le, R_le.trans hR, hw.2 ⟨p, mem, rfl⟩, hd.2 ⟨p, mem, rfl⟩,
        mod_cast size.trans (by grw [power bits, mul_comm])⟩
    grw [factor_le (C := C) hm hβ (by omega)] at first second
    refine ⟨?_, first, fun hD => second (round ((div_le_iff₀' (by positivity)).1 hD))⟩
    obtain ⟨p, mem, rfl⟩ := hd.1
    obtain ⟨params, r_le, R_le⟩ := range p mem
    grw [small params (round r_le) (R_le.trans hR)]
    gcongr
    exact le_self_add

end QL.Adjoint
