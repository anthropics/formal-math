/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.Reg09.Quantum.Texts
public import QL.Cited.Reg09.Eff.Gap
import QL.Quantum.Texts.Calls.Obeys
import QL.Lattice.Smoothing.Smooth

/-! # Programs for `DGS`, `GIVP` and `GapSVP` from quantum algorithms with an oracle ([Reg09], [PRS17]) -/

public section

namespace QL.Reg09

open Common Cryptography Process Real
open Euclid (smoothingParameter)

theorem nearGauss_point {n : ℕ} {B : RatMatrix n n} {r δ : ℝ} {μ : PMF (Coef n)} {ν : PMF (RatVector n)}
    (hB : HasIndependentColumns B) (hr : 0 < r)
    (near : ν.totalVariation (μ.map (point B)) + μ.totalVariation (gauss B r) ≤ δ) :
    NearGaussian B 0 r δ (ν.map some) := fun A => by
  refine (abs_sub_le _ (((μ.map (point B)).map some).prob {o | ∃ v ∈ o, toSpace v ∈ A}) _).trans
    ((add_le_add ((PMF.abs_pr_sub_le_tv ..).trans (PMF.tv_map_le ..)) ?_).trans near)
  rw [PMF.map_comp]
  exact nearGauss_of_tv hB hr le_rfl A

/-- Up to `2^-κ`, the programs sample from `O` and run `givp`, `gapSvp` on it, for a lawful `O`. -/
structure Carries {M : Type 1} (R : Access M) (P₁ P₂ P₃ : M) {Z : Type} [Enc Z] (u : ℕ) (z : Z) {n : ℕ} (κ : ℕ)
    (Law : (RatMatrix n n × ℚ → PMF (Coef n)) → Prop) : Prop where
  dgs : ∀ x, Proper x → ∃ O, Law O ∧ R.Near P₁ u (z, x) κ ((O x).map (point x.1))
  sivp : ∀ B, HasIndependentColumns B → ∃ O, Law O ∧ R.Near P₂ u (z, B) κ ((givp B).call fun w => O (B, w))
  gap : ∀ y, Proper y → ∃ O, Law O ∧ R.Near P₃ u (z, y) κ ((gapSvp y.1 y.2).call O)

/-- Lawful `O` are within `dist ε - 2^-κ` of `D_(L,r)` if `wide (√(2 n) η_ε(L)/α) r`. -/
structure Accurate {n : ℕ} (κ : ℕ) (Law : (RatMatrix n n × ℚ → PMF (Coef n)) → Prop) (wide : ℝ → ℝ → Prop) (α : ℝ)
    (dist : ℝ → ℝ) : Prop where
  n_pos : 1 ≤ n
  α_pos : 0 < α
  le_one : α ≤ 1
  of_lt : ∀ {x y}, x < y → wide x y
  le : ∀ {x y}, wide x y → x ≤ y
  small : ∀ {ε}, dist ε < 1 → ε ≤ 1 / 10
  near : ∀ {ε O B} {w : ℚ}, 0 < ε → Law O → HasIndependentColumns B →
    wide (√(2 * n) * smoothingParameter ε (latticeOf B) / α) √w →
    (O (B, w)).totalVariation (gauss B √w) ≤ dist ε - 1 / 2 ^ κ

/-- A width above the smoothing parameter is positive. -/
theorem pos_of_eta_le {n : ℕ} {B : RatMatrix n n} {α ε : ℝ} {w : ℚ} (hn : 1 ≤ n) (hα : 0 < α)
    (hB : HasIndependentColumns B) (hε : 0 < ε) (le : √(2 * n) * smoothingParameter ε (latticeOf B) / α ≤ √w) :
    0 < w := by
  have lattice := isLat_latP B
  have eta_pos := Euclid.eta_pos lattice (lattice.one_le_rk_iff.1 (by rwa [hB.rk_latP])) hε
  exact_mod_cast sqrt_pos.1 (le.trans_lt' (by positivity))

namespace Carries

section
variable {M : Type 1} {R : Access M} {P₁ P₂ P₃ : M} {Z : Type} [Enc Z] {u n κ : ℕ} {z : Z} {Law wide dist} {α ε δ r : ℝ}
  (run : Carries R P₁ P₂ P₃ u z (n := n) κ Law) (h : Accurate κ Law wide α dist)
include run h

/-- `DGS` -/
theorem samples (hε : 0 < ε) (hδ : dist ε ≤ δ) :
    R.Samples P₁ u z n (fun L => wide (√(2 * n) * smoothingParameter ε L / α)) δ := by
  intro B w hB wide
  have pos := pos_of_eta_le h.n_pos h.α_pos hB hε (h.le wide)
  obtain ⟨O, hO, near⟩ := run.dgs (B, w) ⟨hB, pos⟩
  exact near _ fun _ near => nearGauss_point hB (sqrt_pos.2 (mod_cast pos)) (by linarith [h.near hε hO hB wide])

omit run in
private theorem samplesSmooth (hε : 0 < ε) {O} (hO : Law O) : SamplesSmooth α ε (dist ε - 1 / 2 ^ κ) O :=
  fun _ _ hB lt => h.near hε hO hB (h.of_lt lt)

/-- `GIVP` and the problems `A` that are at most as hard, by Lemma 3.17. -/
theorem givp (hε : 0 < ε) {A} (sub : Search.Sub A (GIVP n (2 * √2 * n / α) (smoothingParameter ε)))
    (hr : r ≤ 1 - givpErr n (dist ε)) :
    R.Solves P₂ u z A r := by
  intro B hB
  obtain ⟨O, hO, near⟩ := run.sivp B (sub B hB).1
  refine near _ fun ν near => hr.trans (le_trans ?_ (sub.wins_le hB _))
  rcases lt_or_ge (dist ε) 1 with small | large
  · have rare := (samplesSmooth h hε hO).givp_spec (sub B hB).1 h.n_pos h.α_pos h.le_one hε (h.small small)
    exact (sub_le_sub_left (givpErr_sub_add_le h.n_pos (by positivity)) 1).trans (Search.le_wins near rare)
  · have calls : 1 ≤ n ^ 2 * dist ε := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (mod_cast h.n_pos)) large
    have vacuous : 1 ≤ givpErr n (dist ε) :=
      le_add_of_le_of_nonneg (le_add_of_le_of_nonneg calls (by positivity)) (by positivity)
    exact (sub_nonpos.2 vacuous).trans (PMF.pr_nonneg ..)

/-- `GapSVP`, by Lemmas 3.20 and 2.11. -/
theorem gapSvp (hr : r ≤ 1 - gapErr n (dist (2⁻¹ ^ n))) : R.Solves P₃ u z (GapSVP n (100 * √2 * n / α)) r := by
  intro y hy
  have basis : HasIndependentColumns y.1 := hy.elim (·.1) (·.1)
  obtain ⟨O, hO, near⟩ := run.gap y ⟨basis, hy.elim (·.2.1) (·.2.1)⟩
  have rare := (samplesSmooth h (by positivity) hO).gapSvp_spec (d := y.2) basis h.n_pos h.α_pos h.le_one
  refine near _ fun ν near => hr.trans (le_trans ?_ (Search.le_wins near rare))
  have rank : (1 : ℝ) ≤ n := mod_cast h.n_pos
  have calls : (1 : ℝ) ≤ n * (256 * n ^ 4) :=
    one_le_mul_of_one_le_of_one_le rank (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ rank))
  have rounding : (1 : ℝ) / 2 ^ κ ≤ n * (256 * n ^ 4) * (1 / 2 ^ κ) := le_mul_of_one_le_left (by positivity) calls
  unfold gapErr
  linarith

end

/-- The printed form: negligible errors. -/
theorem reaches {M : Type 1} {R : ℕ → Access M} {P₁ P₂ P₃ : M} {Z : Type} [Enc Z] {u κ : ℕ → ℕ} {z : ℕ → Z}
    {hyp : ℕ → Prop} {Law : ∀ n, (RatMatrix n n × ℚ → PMF (Coef n)) → Prop} {wide} {α γ : ℕ → ℝ} {dist : ℕ → ℝ → ℝ}
    (run : ∀ n, hyp n → Carries (R n) P₁ P₂ P₃ (u n) (z n) (n := n) (κ n) (Law n))
    (accurate : ∀ n, hyp n → Accurate (κ n) (Law n) wide (α n) (dist n))
    (negligible : ∀ ε, Crypto.Negligible ε → Crypto.Negligible fun n => dist n (ε n))
    (sivp : ∀ᶠ n in .atTop, hyp n → Access.Solves (R n) P₂ (u n) (z n) (SIVP n (γ n)) (2 / 3)) :
    Reaches R u z hyp wide α γ P₁ P₂ P₃ := by
  refine ⟨fun ε pos hε => ?_, sivp⟩
  have sample := negligible ε hε
  have smooth := negligible (2⁻¹ ^ ·) (by negl)
  have vectors {δ : ℕ → ℝ} (hδ : Crypto.Negligible δ) : Crypto.Negligible fun n => givpErr n (δ n) := by negl [givpErr]
  have answer {δ : ℕ → ℝ} (hδ : Crypto.Negligible δ) : Crypto.Negligible fun n => gapErr n (δ n) := by negl [gapErr]
  refine ⟨_, (sample.max (vectors sample)).max (answer smooth), fun n h => ⟨?_, ?_, ?_⟩⟩
  · exact (run n h).samples (accurate n h) (pos n) (le_max_of_le_left (le_max_left ..))
  · exact (run n h).givp (accurate n h) (pos n) (.refl _) (sub_le_sub_left (le_max_of_le_left (le_max_right ..)) 1)
  · exact (run n h).gapSvp (accurate n h) (sub_le_sub_left (le_max_right ..) 1)

end Carries

/-! ## The parameters that the programs are told -/

section
variable {ι : Type} {Z : ι → Type} [∀ i, Enc (Z i)] {u : ι → ℕ} {z : ∀ i, Z i}

/-- A given number that is at most the number told is known in unary. -/
theorem polyU_told {x : ι → ℕ} (hx : Poly (told u z) x) (le : ∀ i, x i ≤ u i) : PolyU (told u z) x :=
  .of_le hx poly_told.1 le

end

/-- The input of a uniform algorithm for `LWE` is computed from the parameters and the samples. -/
theorem le_handed {Z : ℕ → Type} [∀ n, Enc (Z n)] {u m q p : ℕ → ℕ} {z : ∀ n, Z n} {a : ℕ → ℚ}
    (hn : PolyU (told u z) fun n => n) (hm : PolyU (told u z) m) (hq : Poly (told u z) q) (hp : PolyU (told u z) p)
    (ha : Poly (told u z) a) : ((told u z).all fun n => Samples (ZMod (q n)) (ZMod (2 ^ p n)) (m n) n).Le
      (.given (handed m q p a)) fun y => ⟨y.1, y.2.1⟩ :=
  Poly.le_given (((Poly.unary hn).mk (hm.toPoly.mk (hq.mk (hp.toPoly.mk ha)))).weaken.mk .var)

/-! ## Programs that follow the marked texts -/

/-- The party of the text `sampler` is `t`; the oracle `D` of its quantum steps has the laws `C`. -/
structure Sampler (Γ : Ctx) {Ξ I O : Γ.ι → Type} [∀ i, Enc (Ξ i)] [∀ i, Enc (I i)] [∀ i, Enc (O i)] (n κ : Γ.ι → ℕ)
    (good : Γ.ι → Prop) (C : ∀ i, RandomFunction (I i) (fun _ => O i) → RatMatrix (n i) (n i) → Ξ i → RatVector (n i) →
      PMF (Coef (n i)))
    (t : ∀ i, RatMatrix (n i) (n i) → ℚ → Process (stepSig (n i) (Ξ i)) (Coef (n i)))
    (D : ∀ i, Query (n i) (Ξ i) → RatVector (n i) → Text (functionInterface (I i) (Option (O i))) (Coef (n i)))
    (sampler : ∀ i, RatMatrix (n i) (n i) → ℚ → Text (stepSig (n i) (Ξ i)) (Coef (n i))) : Prop where
  prec : PolyU Γ κ
  rank : ∀ i, good i → 1 ≤ n i
  samples : EffT (Γ.ext _ fun i (x : RatMatrix (n i) (n i) × ℚ) => good i ∧ Proper x) (fun _ => false)
    (fun _ => Query.Output)
    fun p => sampler p.1 p.2.1.1 p.2.1.2
  party : ∀ i B w, (sampler i B w).party = t i B w
  asks : ∀ i B w ans x, good i → 0 < w → (t i B w).Asked ans x → x.B = B ∧ 0 < x.w
  heads : Small (Γ.ext _ fun i (x : RatMatrix (n i) (n i) × ℚ) => good i ∧ Proper x) (fun p => Query (n p.1) Unit)
    fun p y => ∃ ans x, (t p.1 p.2.1.1 p.2.1.2).Asked ans x ∧ y = x.head
  out : ∀ i B w c, good i → (t i B w).CanReturn Query.Output c → Query.Output (Ξ := Unit) ⟨B, w, κ i, ()⟩ c
  decodes : ∀ i 𝒪 x y, HasIndependentColumns x.B → (D i x y).party.call 𝒪 = C i 𝒪 x.B x.ξ y

/-- A reduction `text` to `DGS`: a query `x` is `ok` and asks for the basis and squared width `ask x`. -/
private structure Reduction (Δ : Ctx) {n : Δ.ι → ℕ} {Q γ : Δ.ι → Type} [∀ j, Enc (Q j)] [∀ j, Enc (γ j)] (κ : Δ.ι → ℕ)
    (ok : ∀ j, Q j → Prop) (ask : ∀ j, Q j → RatMatrix (n j) (n j) × ℚ)
    (text : ∀ j, Text (functionInterface (Q j) (Coef (n j))) (γ j)) : Prop where
  asks : ∀ j ans x, (text j).party.Asked ans x → ok j x
  proper : ∀ j x, ok j x → Proper (ask j x)
  small : Small Δ Q ok
  reads : Poly (Δ.ext Q ok) fun p => ask p.1 p.2.1
  fast : EffT Δ (S := fun j => functionInterface (Q j) (Coef (n j))) (fun _ => false)
    (fun j x => Query.Output (Ξ := Unit) ⟨(ask j x).1, (ask j x).2, κ j, ()⟩) text

section
variable {Δ : Ctx} {n κ : Δ.ι → ℕ} {B : ∀ j, RatMatrix (n j) (n j)} (hκ : PolyU Δ κ) (hB : Poly Δ B)
include hκ hB

/-- Lemma 3.17 -/
private theorem reduction_givp (rank : ∀ j, 1 ≤ n j) (basis : ∀ j, HasIndependentColumns (B j)) :
    Reduction Δ κ (fun j w => ∃ i ≤ 2 * n j, w = P02.maxNormSq (reduced (B j)) / 4 ^ i) (fun j w => (B j, w))
      fun j => givpText (B j) where
  asks j _ _ := givp_asked (basis j)
  proper j _ := fun ⟨_, _, e⟩ => ⟨basis j, e ▸ div_pos (maxNormSq_pos (rank j) (basis j)) (by positivity)⟩
  small := small_givp hB basis
  reads := hB.weaken.mk (Poly.var.resize_small (small_givp hB basis).weaken (·.2.2))
  fast := effT_givp hB basis (small_output (poly_query hB.weaken .var hκ.weaken .unit))

/-- Lemma 3.20 behind the reduction of [GMSS99] -/
private theorem reduction_gapSvp [Δ.Metered] {d : Δ.ι → ℚ} (hd : Poly Δ d) (proper : ∀ j, Proper (B j, d j)) :
    Reduction Δ κ (fun j x => ∃ ans, (gapSvp (B j) (d j)).Asked ans x) (fun _ x => x) fun j =>
      gapSvpText (B j) (d j) :=
  have small : Small Δ _ fun j x => ∃ ans, (gapSvp (B j) (d j)).Asked ans x :=
    (small_gapSvp hB hd).mono fun _ _ ⟨_, asked⟩ => gapSvp_asked asked
  { small
    asks _ ans _ asked := ⟨ans, asked⟩
    proper j _ := fun ⟨_, asked⟩ => proper_of_asked (proper j) asked
    reads := Poly.var.resize_small small.weaken (·.2.2)
    fast := effT_gapSvp hB hd proper (small_output (poly_query Poly.var.fst Poly.var.snd hκ.weaken .unit)) }

end

namespace Sampler

section
variable {Γ : Ctx} {Ξ I O : Γ.ι → Type} [∀ i, Enc (Ξ i)] [∀ i, Enc (I i)] [∀ i, Enc (O i)] {n κ : Γ.ι → ℕ}
  {good C t D sampler} (h : Sampler Γ (Ξ := Ξ) (I := I) (O := O) n κ good C t D sampler)
include h

private theorem valid {i B w ans x} (hi : good i) (proper : Proper (B, w)) (asked : (t i B w).Asked ans x) :
    x.B = B ∧ x.Valid :=
  have ⟨same, pos⟩ := h.asks i B w ans x hi proper.2 asked
  ⟨same, h.rank i hi, same ▸ proper.1, pos⟩

private theorem stepped {i 𝒪 K} (hi : good i) (steps : Steps (D i) 𝒪 K) :
    Stepped (C i 𝒪) (t i) fun x => (t i x.1 x.2).call K := by
  refine ⟨K, fun B hB => steps _ _ ?_, rfl⟩
  rintro x ⟨rfl, pos⟩
  exact ⟨⟨h.rank i hi, hB, pos⟩, fun y => (h.decodes i 𝒪 x y hB).symm⟩

variable [∀ i, Enc.Injective (I i)] [∀ i, Enc.Injective (O i)] {rd idle} (decoder : Decoder Γ rd idle D) {L : Γ.ι → ℕ}
  (hL : PolyU Γ L)
include decoder hL

private theorem steered_dgs : Steered (Γ.ext _ fun i (x : RatMatrix (n i) (n i) × ℚ) => good i ∧ Proper x)
    (fun p => withSteps (rd p.1) (1 / 2 ^ L p.1) (D p.1) ((sampler p.1 p.2.1.1 p.2.1.2).bind fun c =>
      step [2009, 3, 1, 3] (point p.2.1.1 c)))
    (fun p _ _ β K => ∃ O, Stepped (C p.1 (β.answer (rd p.1))) (t p.1) O ∧ (O p.2.1).map (point p.2.1.1) = K)
    fun p => L p.1 := by
  refine (decoder.le Ctx.Le.refl.ext).steered hL.weaken
    (Spec := fun p 𝒪 K => ∃ O, Stepped (C p.1 𝒪) (t p.1) O ∧ (O p.2.1).map (point p.2.1.1) = K) ?fast h.heads
    (Poly.var.fst.small.mono ?bases) ?asks ?law
  case fast => poly
  case bases =>
    rintro ⟨i, x, hi, proper⟩ _ ⟨_, ⟨ans, y, asked, rfl⟩, rfl⟩
    exact (h.valid hi proper asked).1
  case asks =>
    rintro ⟨i, x, hi, proper⟩ y asked
    have asked : (t i x.1 x.2).Asked Query.Output y := by simpa [h.party] using asked
    exact ⟨(h.valid hi proper asked).2, _, y, asked, rfl⟩
  case law =>
    rintro ⟨i, x, hi, proper⟩ 𝒪 K steps
    exact ⟨_, h.stepped hi steps, by simp [h.party, PMF.map, Function.comp_def]⟩

/-- The sampler answers the queries of a reduction. -/
private theorem steered_reduction {Δ : Ctx} [Δ.Metered] {φ : Δ.ι → Γ.ι} (le : Δ.Le Γ φ) (hi : ∀ j, good (φ j))
    {Q γ : Δ.ι → Type} [∀ j, Enc (Q j)] [∀ j, Enc (γ j)] {ok ask text}
    (r : Reduction Δ (n := fun j => n (φ j)) (Q := Q) (γ := γ) (fun j => κ (φ j)) ok ask text) {mode : HMode} :
    Steered Δ (fun j => withSteps (rd (φ j)) (1 / 2 ^ L (φ j)) (D (φ j))
        ((text j).answered fun x : Q j => sampler (φ j) (ask j x).1 (ask j x).2))
      (fun j _ _ β K => ∃ O, Stepped (C (φ j) (β.answer (rd (φ j)))) (t (φ j)) O ∧
        ((text j).party.call fun x : Q j => O (ask j x)) = K) (fun j => L (φ j)) none mode := by
  have query := le.ext.cut (P := fun i (x : RatMatrix (n i) (n i) × ℚ) => good i ∧ Proper x) r.reads
    fun p => ⟨hi p.1, r.proper _ _ p.2.2⟩
  have fast := r.fast.answered ok (fun j x asked => r.asks j _ x (asked_party.2 asked))
    (fun j x _ c out => h.out _ _ _ c (hi j) (h.party .. ▸ out_party.2 out)) (h.samples.le query)
  refine (decoder.le le).steered (hL.le le)
    (Spec := fun j 𝒪 K => ∃ O, Stepped (C (φ j) 𝒪) (t (φ j)) O ∧ ((text j).party.call fun x : Q j => O (ask j x)) = K)
    fast (r.small.bind (h.heads.le query))
    ((r.small.image (f := fun j x => (ask j x).1) r.reads.fst).mono ?bases) ?asks ?law
  case bases =>
    rintro j _ ⟨_, ⟨x, hx, ans, y, asked, rfl⟩, rfl⟩
    exact ⟨x, hx, (h.valid (hi j) (r.proper j x hx) asked).1⟩
  case asks =>
    intro j y asked
    rw [party_answered] at asked
    obtain ⟨x, outer, inner⟩ := asked_subst asked
    have hx := r.asks j _ x outer
    rw [h.party] at inner
    exact ⟨(h.valid (hi j) (r.proper j x hx) inner).2, x, hx, _, y, inner, rfl⟩
  case law =>
    intro j 𝒪 K steps
    exact ⟨_, h.stepped (hi j) steps, by simp only [party_answered, call_subst, h.party]⟩

/-- Lemma 3.17 in front of the sampler, for the bases `B`. -/
theorem steered_givp {Δ : Ctx} [Δ.Metered] {φ : Δ.ι → Γ.ι} (le : Δ.Le Γ φ) (hi : ∀ j, good (φ j))
    {B : ∀ j, RatMatrix (n (φ j)) (n (φ j))} (hB : Poly Δ B) (basis : ∀ j, HasIndependentColumns (B j)) {mode : HMode} :
    Steered Δ (fun j => withSteps (rd (φ j)) (1 / 2 ^ L (φ j)) (D (φ j))
        ((givpText (B j)).answered (S := dgsSig (n (φ j))) (sampler (φ j) (B j))))
      (fun j _ _ β K => ∃ O, Stepped (C (φ j) (β.answer (rd (φ j)))) (t (φ j)) O ∧
        ((givp (B j)).call fun w => O (B j, w)) = K) (fun j => L (φ j)) none mode :=
  h.steered_reduction decoder hL le hi (reduction_givp (h.prec.le le) hB (fun j => h.rank _ (hi j)) basis)

variable [Γ.Metered]

private theorem steered_sivp :
    Steered (Γ.ext (fun i => RatMatrix (n i) (n i)) fun i B => good i ∧ HasIndependentColumns B)
    (fun p => withSteps (rd p.1) (1 / 2 ^ L p.1) (D p.1)
      ((givpText p.2.1).answered (S := dgsSig (n p.1)) (sampler p.1 p.2.1)))
    (fun p _ _ β K => ∃ O, Stepped (C p.1 (β.answer (rd p.1))) (t p.1) O ∧
      ((givp p.2.1).call fun w => O (p.2.1, w)) = K)
    fun p => L p.1 :=
  h.steered_givp decoder hL Ctx.Le.refl.ext (·.2.2.1) .var (·.2.2.2)

private theorem steered_gap : Steered (Γ.ext (fun i => RatMatrix (n i) (n i) × ℚ) fun i y => good i ∧ Proper y)
    (fun p => withSteps (rd p.1) (1 / 2 ^ L p.1) (D p.1)
      ((gapSvpText p.2.1.1 p.2.1.2).answered (S := anySig (n p.1)) fun x => sampler p.1 x.1 x.2))
    (fun p _ _ β K => ∃ O, Stepped (C p.1 (β.answer (rd p.1))) (t p.1) O ∧ (gapSvp p.2.1.1 p.2.1.2).call O = K)
    fun p => L p.1 :=
  h.steered_reduction decoder hL Ctx.Le.refl.ext (·.2.2.1)
    (reduction_gapSvp h.prec.weaken Poly.var.fst Poly.var.snd (·.2.2.2))

end

end Sampler

variable {ι : Type} {u n κ : ι → ℕ} {Z Ξ I O : ι → Type} [∀ i, Enc (Z i)] {z : ∀ i, Z i} [∀ i, Enc (Ξ i)]
  [∀ i, Enc (I i)] [∀ i, Enc.Injective (I i)] [∀ i, Enc (O i)] [∀ i, Enc.Injective (O i)] {good C t rd idle D sampler}

/-- The three programs, which call the circuit for the runs `R i` of given programs. -/
theorem Sampler.exists_running [∀ i, Dec (I i)]
    (h : Sampler (told u z) (Ξ := Ξ) (I := I) (O := O) n κ good C t D sampler)
    (decoder : Decoder (told u z) (fun _ => reading) idle D) {R : ∀ i, I i → Text outcomeSig (Option (O i))}
    {W : ∀ i, RandomFunction (I i) fun _ => O i}
    (given : Delivers ((told u z).all I) (fun p => R p.1 p.2.1) fun p => W p.1 p.2.1)
    (decode : PolyDec (told u z) I) : ∃ᵈ (s₁ : MadeQ) (s₂ : MadeQ) (s₃ : MadeQ), ∀ i, good i →
      Follow (@Running _ _ _ _ (R i)) s₁.qalg s₂.qalg s₃.qalg (u i) (z i) reading (κ i) (D i) (sampler i) ∧
      Carries @PolyQuantumProgram.Returns s₁.qalg s₂.qalg s₃.qalg (u i) (z i) (κ i) (Stepped (C i (W i)) (t i)) := by
  have close {X γ : ι → Type} [∀ i, Enc (X i)] [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] {P : ∀ i, X i → Prop}
      {A Spec}
      (steered : Steered ((told u z).ext X P) (γ := fun p => γ p.1) A Spec fun p => κ p.1) :=
    ((steered.running (R := fun p : ((told u z).ext X P).ι => R p.1) (W := fun p : ((told u z).ext X P).ι => W p.1)
      (given.le Ctx.Le.refl.ext.under)
      decoder.short.weaken decode.weaken).le told_le_ext).exists_serves (.const QuantumCircuit.empty) fun _ =>
        QuantumCircuit.wf_empty
  obtain ⟨s₁, h₁⟩ := close (γ := fun i => RatVector (n i)) (h.steered_dgs decoder h.prec)
  obtain ⟨s₂, h₂⟩ := close (γ := fun i => Fin (n i) → RatVector (n i)) (h.steered_sivp decoder h.prec)
  obtain ⟨s₃, h₃⟩ := close (γ := fun _ => Bool) (h.steered_gap decoder h.prec)
  refine ⟨s₁, s₂, s₃, fun i hi => ⟨⟨fun B w hB hw => (h₁ ⟨i, (B, w), hi, hB, hw⟩).1,
    fun B hB => (h₂ ⟨i, B, hi, hB⟩).1, fun B d hB hd => (h₃ ⟨i, (B, d), hi, hB, hd⟩).1⟩, fun x hx => ?_,
      fun B hB => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨_, ⟨_, _, _, answers, O, spec, rfl⟩, near⟩ := (h₁ ⟨i, x, hi, hx⟩).2
    exact ⟨O, answers ▸ spec, near⟩
  · obtain ⟨_, ⟨_, _, _, answers, O, spec, rfl⟩, near⟩ := (h₂ ⟨i, B, hi, hB⟩).2
    exact ⟨O, answers ▸ spec, near⟩
  · obtain ⟨_, ⟨_, _, _, answers, O, spec, rfl⟩, near⟩ := (h₃ ⟨i, y, hi, hy⟩).2
    exact ⟨O, answers ▸ spec, near⟩

omit [∀ i, Enc.Injective (I i)] [∀ i, Enc.Injective (O i)] in
/-- The three programs compute the number `u` themselves. -/
theorem exists_untold (hu : Poly (.given z) u) {R : ∀ i, I i → Text outcomeSig (Option (O i))} {good : ι → Prop}
    {D : ∀ i, Query (n i) (Ξ i) → RatVector (n i) → Text (functionInterface (I i) (Option (O i))) (Coef (n i))}
    {sampler : ∀ i, RatMatrix (n i) (n i) → ℚ → Text (stepSig (n i) (Ξ i)) (Coef (n i))}
    {Law : ∀ i, (RatMatrix (n i) (n i) × ℚ → PMF (Coef (n i))) → Prop}
    (s₁ s₂ s₃ : MadeQ) (h : ∀ i, good i →
      Follow (@Running _ _ _ _ (R i)) s₁.qalg s₂.qalg s₃.qalg (u i) (z i) reading (κ i) (D i) (sampler i) ∧
      Carries @PolyQuantumProgram.Returns s₁.qalg s₂.qalg s₃.qalg (u i) (z i) (κ i) (Law i)) :
    ∃ᵈ (s₁ : MadeQAfter) (s₂ : MadeQAfter) (s₃ : MadeQAfter), ∀ i, good i →
      Follow (@Running _ _ _ _ (R i)) s₁.qalg s₂.qalg s₃.qalg (u i) (z i) reading (κ i) (D i) (sampler i) ∧
      Carries @PolyQuantumProgram.Returns s₁.qalg s₂.qalg s₃.qalg (u i) (z i) (κ i) (Law i) := by
  have ticker (X : ι → Type) [∀ i, Enc (X i)] := exists_ticker_given (u := fun p : Σ i, X i => u p.1)
    (hu.le (Poly.le_given (x := z) (Poly.given (x := fun p : Σ i, X i => (z p.1, p.2))).fst))
  obtain ⟨g, finds⟩ := ticker fun i => RatMatrix (n i) (n i) × ℚ
  obtain ⟨g', finds'⟩ := ticker fun i => RatMatrix (n i) (n i)
  refine ⟨(g, s₁), (g', s₂), (g, s₃), fun i hi => ?_⟩
  obtain ⟨follow, carries⟩ := h i hi
  refine ⟨⟨fun B w hB hw => ?_, fun B hB => ?_, fun B d hB hd => ?_⟩,
    fun x hx => (carries.dgs x hx).imp fun _ => .imp_right fun near Φ hΦ => (near Φ hΦ).after (finds ⟨i, x⟩),
    fun B hB => (carries.sivp B hB).imp fun _ => .imp_right fun near Φ hΦ => (near Φ hΦ).after (finds' ⟨i, B⟩),
    fun y hy => (carries.gap y hy).imp fun _ => .imp_right fun near Φ hΦ => (near Φ hΦ).after (finds ⟨i, y⟩)⟩
  · obtain ⟨_, -, near⟩ := carries.dgs (B, w) ⟨hB, hw⟩
    exact (follow.sample B w hB hw).after (finds ⟨i, B, w⟩) (near ⊤ fun _ _ => trivial)
  · obtain ⟨_, -, near⟩ := carries.sivp B hB
    exact (follow.sivp B hB).after (finds' ⟨i, B⟩) (near ⊤ fun _ _ => trivial)
  · obtain ⟨_, -, near⟩ := carries.gap (B, d) ⟨hB, hd⟩
    exact (follow.gap B d hB hd).after (finds ⟨i, B, d⟩) (near ⊤ fun _ _ => trivial)

namespace Sampler

variable (h : Sampler (told u z) (Ξ := Ξ) (I := I) (O := O) n κ good C t D sampler)
  (decoder : Decoder (told u z) rd idle D) {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G]
  [Gates.Kitted G] [Density.Cnot G] [Density.Cnot.Poly G] {𝒪 : ∀ i, QBox G → RandomFunction (I i) fun _ => O i}
  (reads : ∀ i, Reads (rd i) (𝒪 i)) (hu : Poly (.given z) u)
include h reads hu

omit [∀ i, Enc.Injective (I i)] [∀ i, Enc.Injective (O i)] in
/-- The instance is a further input. -/
private theorem exists_following {X γ : ι → Type} [∀ i, Enc (X i)] [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)]
    {P : ∀ i, X i → Prop} {A : ∀ p : ((told u z).ext X P).ι, Printed (γ p.1)}
    {Spec : ∀ p : ((told u z).ext X P).ι, RandomFunction (I p.1) (fun _ => O p.1) → PMF (γ p.1) → Prop}
    (steered : Steered ((told u z).ext X P) A (fun p _ _ β => Spec p (β.answer (rd p.1))) fun p => κ p.1 + 1) :
    ∃ᵈ s : MadeBoxAfter, ∀ p, s.prog.FollowsOver G (2⁻¹ ^ (κ p.1 + 1)) (u p.1) (z p.1, p.2.1) (A p) ∧
      ∀ b, ∃ K, Spec p (𝒪 p.1 b) K ∧ Access.Near b.access s.prog (u p.1) (z p.1, p.2.1) (κ p.1) K := by
  have par := (told_le_ext (u := u) (x := z) (P := P)).trans Ctx.Le.refl.ext
  have input : Poly (.given fun p : ((told u z).ext X P).ι => (z p.1, p.2.1)) fun p => (z p.1, p.2.1) := .given
  exact (steered.le told_le_ext).exists_over_untold (h.prec.le par) (hu.le input.fst.le_given)
    (Claim := fun p b => Spec p (𝒪 p.1 b))
    (fun p C wf σ K spec => (reads p.1).calls .. ▸ spec) (fun p C wf K spec => (reads p.1).given .. ▸ spec)
    fun p E σ hσ β K same spec => (reads p.1).device .. ▸ same (I p.1) .. ▸ spec

include decoder in
/-- The three programs; they compute the number `u` themselves. -/
theorem exists_follow : ∃ᵈ (s₁ : MadeBoxAfter) (s₂ : MadeBoxAfter) (s₃ : MadeBoxAfter), ∀ i, good i →
    Follow (@QProg.FollowsOver G _ _ _ _ (2⁻¹ ^ (κ i + 1))) s₁.prog s₂.prog s₃.prog (u i) (z i) (rd i) (κ i + 1) (D i)
      (sampler i) ∧ ∀ b : QBox G,
      Carries b.access s₁.prog s₂.prog s₃.prog (u i) (z i) (κ i) (Stepped (C i (𝒪 i b)) (t i)) := by
  obtain ⟨s₁, h₁⟩ :=
    exists_following h reads hu (X := fun i => RatMatrix (n i) (n i) × ℚ) (γ := fun i => RatVector (n i))
    (Spec := fun p 𝒪 K => ∃ O, Stepped (C p.1 𝒪) (t p.1) O ∧ (O p.2.1).map (point p.2.1.1) = K)
    (h.steered_dgs decoder h.prec.un_succ)
  obtain ⟨s₂, h₂⟩ := exists_following h reads hu (X := fun i => RatMatrix (n i) (n i))
    (γ := fun i => Fin (n i) → RatVector (n i))
    (Spec := fun p 𝒪 K => ∃ O, Stepped (C p.1 𝒪) (t p.1) O ∧ ((givp p.2.1).call fun w => O (p.2.1, w)) = K)
    (h.steered_sivp decoder h.prec.un_succ)
  obtain ⟨s₃, h₃⟩ := exists_following h reads hu (X := fun i => RatMatrix (n i) (n i) × ℚ) (γ := fun _ => Bool)
    (Spec := fun p 𝒪 K => ∃ O, Stepped (C p.1 𝒪) (t p.1) O ∧ (gapSvp p.2.1.1 p.2.1.2).call O = K)
    (h.steered_gap decoder h.prec.un_succ)
  exact ⟨s₁, s₂, s₃, fun i hi => ⟨⟨fun B w hB hw => (h₁ ⟨i, (B, w), hi, hB, hw⟩).1, fun B hB => (h₂ ⟨i, B, hi, hB⟩).1,
    fun B d hB hd => (h₃ ⟨i, (B, d), hi, hB, hd⟩).1⟩, fun b =>
    ⟨fun x hx => exists_exists_and_eq_and.1 ((h₁ ⟨i, x, hi, hx⟩).2 b),
      fun B hB => exists_exists_and_eq_and.1 ((h₂ ⟨i, B, hi, hB⟩).2 b),
      fun y hy => exists_exists_and_eq_and.1 ((h₃ ⟨i, y, hi, hy⟩).2 b)⟩⟩⟩

end Sampler

end QL.Reg09
