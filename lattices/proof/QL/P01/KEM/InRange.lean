/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.KEM.Table
import QL.P01.Main.Dictionary
import Mathlib.NumberTheory.Bertrand
import QL.P01.KEM.Codec
public import QL.P01.KEM.Laws
import QL.Host.Device.Formats

/-! Section 12.5: Lemma 12.13 for tables; Theorem C applies to the families for `n ≥ 2^30`. -/

open scoped QL.P01.ModuleLWE

namespace QL.KEM

open MLWE ModuleLattices MeasureTheory ProbabilityTheory Real Crypto

public theorem draws_rows {n q d m : ℕ} [NeZero n] [NeZero q] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → Fin (m * d) → Fin n → Fin q} {s : Ω → Rows d n} {e : Ω → Rows m n} {σ τ : Measure ℤ}
    (hA : HasLaw A (uniformOn Set.univ) μ) (hs : ∀ i t, HasLaw (s · i t) σ μ)
    (he : ∀ i t, HasLaw (e · i t) τ μ) (hi : Independent μ s e) (hiA : IndepFun A (fun ω => allCoeffs (s ω) (e ω)) μ) :
    Draws μ σ τ (fun ω => matOfRows q (lift (A ω))) (Negacyclic.ofRows <| s ·) (Negacyclic.ofRows <| e ·) := by
  refine ⟨hasLaw_matOfRows hA, ?_, ?_, ?_, ?_⟩ <;> simp only [coef_ofRows_pair, Negacyclic.coefficients_ofRows]
  exacts [hs, he, hi.2, hiA.comp (φ := tables) .of_discrete measurable_id]

variable {P V : Prog Empty Empty} {C : ℕ} {ϱ}

private theorem unique_of_oneSmall {a d m q Bs Be : ℕ} {A : Rows (m * d) (2 ^ a)} [NeZero q]
    (one : OneSmall Bs Be (matOfRows q A)) (u) :
    {p : Pair d m (2 ^ a) | IsModuleSample q A p.1 p.2 u ∧ Bounded Bs Be p}.Subsingleton := by
  rintro p ⟨hp, small⟩ p' ⟨hp', small'⟩
  rw [isModuleSample_iff] at hp hp'
  have coef {k B : ℕ} {r : Rows k (2 ^ a)} (h : ∀ i t, |r i t| ≤ B) : CoefLe B (rows (Negacyclic.ofRows r)) :=
    fun i t => by simpa [rows] using h i t
  obtain ⟨first, second⟩ := one _ _ _ _ (hp.symm.trans hp') (coef small.1) (coef small.2) (coef small'.1)
    (coef small'.2)
  exact Prod.ext (Negacyclic.ofRows_injective first) (Negacyclic.ofRows_injective second)

private theorem ambiguous_le {a d m q Bs Be : ℕ} [NeZero q] : ambiguous d m (2 ^ a) q Bs Be ≤
    (unif (Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q))).real {A | ¬OneSmall Bs Be A} :=
  (measureReal_mono (s₂ := {A | ¬OneSmall Bs Be (matOfRows q (lift A))})
    fun _ (bad : ∃ _, _) one => bad.elim fun u two => two (unique_of_oneSmall one u)).trans_eq
    ((hasLaw_matOfRows (HasLaw.id (μ := uniformOn Set.univ))).measureReal_eq (p := fun A => ¬OneSmall Bs Be A)
      .of_discrete)

/-- Lemma 12.13 for tables of coefficients. -/
public theorem uniqueBounded : UniqueBounded := by
  intro a d m q Bs Be hq
  have := NeZero.mk (Nat.ne_zero_of_lt hq)
  refine ambiguous_le.trans ((prob_not_oneSmall hq).trans_eq ?_)
  push_cast
  rfl

/-! ### The last sentence of Section 12.5 -/

/-- The numbers in the text after Lemma 12.13; `V` is the second moment of the coefficients of `s`, `B` and `R` bound
the error before rounding and the rounding error. -/
structure Family.Tight (F : Family) (V : ℚ) (B R : ℕ) : Prop where
  listed : F ∈ families
  range : -R ≤ F.lo ∧ F.hi ≤ R
  sum : F.Be = B + R
  nonneg : 0 ≤ V
  base : 4 * (7 * 30 + 20 : ℝ) ^ (2 * (F.d + F.m)) ≤ (V * (F.d + F.m) * 2 ^ 30) ^ F.d
  growth : (7 * 30 + 27) ^ (2 * (F.d + F.m)) ≤ 2 ^ F.d * (7 * 30 + 20) ^ (2 * (F.d + F.m))

section
variable {F : Family} {x : Numbers} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {A : Ω → Fin (x.m * x.d) → Fin x.n → Fin x.q} {s : Ω → Rows x.d x.n} {e v : Ω → Rows x.m x.n}

private theorem add_map_zero {l n q : ℕ} (r v : Rows l n) : (r + v.map fun c => (0 : ZMod q → ℤ) c) = r :=
  add_zero r

/-- A pair `p` that satisfies the bounds and lies in a list of solutions is singled out, unless `A` is ambiguous. -/
private theorem prob_not_singles [IsProbabilityMeasure μ] {p : Ω → Pair x.d x.m x.n}
    (uniform : HasLaw A (uniformOn Set.univ) μ) (bounded : ∀ᵐ ω ∂μ, Bounded F.Bs F.Be (p ω)) :
    μ.real {ω | ¬F.Singles P C x (lift (A ω)) (v ω) (p ω)} ≤ ambiguous x.d x.m x.n x.q F.Bs F.Be +
      μ.real {ω | ¬ModuleLattices.Computes P C x (lift (A ω), v ω) fun y : ModuleLattices.Answer x.d x.m x.n =>
        ∃ l, y = .inl l ∧ IsListWith x.γ₀ (p ω) l ∧ ∀ p ∈ l, IsModuleSample x.q (lift (A ω)) p.1 p.2 (v ω)} := by
  rw [ambiguous, ← uniform.measureReal_eq .of_discrete]
  refine le_trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae (bounded.mono fun ω within bad => ?_)))
    (measureReal_union_le ..)
  refine or_iff_not_imp_left.2 fun one listed => bad fun κ hκ => (listed κ hκ).mono le_rfl ?_
  rintro _ ⟨l, answer, mem, solutions⟩
  refine ⟨l, answer, mem, fun p' => ⟨fun hp => ?_, fun same => same ▸ ⟨mem.1, within⟩⟩⟩
  exact not_not.1 (not_exists.1 one (v ω)) ⟨solutions p' hp.1, hp.2⟩ ⟨solutions _ mem.1, within⟩

namespace Family.Tight

variable {V : ℚ} {B R : ℕ} (h : F.Tight V B R)
include h

private theorem unique {a q : ℕ} {χ : ZMod q → ℤ} (mem : F.Member a χ) (ha : 30 ≤ a) :
    ambiguous F.d F.m (2 ^ a) q F.Bs F.Be ≤ (1 / 2) ^ 2 ^ a :=
  have := NeZero.mk mem.prime.ne_zero
  ambiguous_le.trans (prob_not_oneSmall_le h.listed mem (by omega))

variable (lawS : Centered F.lawS F.Bs V) (lawE : ∀ᵐ z : ℤ ∂F.lawE, |z| ≤ B)
include lawS lawE

private theorem bounded (drawn : F.Drawn μ A s e v) {χ : ZMod x.q → ℤ} (mem : F.Member x.a χ) :
    ∀ᵐ ω ∂μ, Bounded F.Bs F.Be (s ω, e ω + (v ω).map fun c => χ c) := by
  refine (ae_all_iff.2 fun i => ae_all_iff.2 fun t => ((drawn.lawS i t).ae_iff .of_discrete).2 lawS.bound).and
    (ae_all_iff.2 fun i => ae_all_iff.2 fun t =>
      (((drawn.lawE i t).ae_iff .of_discrete).2 lawE).mono fun ω le => ?_)
  have rounding := mem.range (v ω i t)
  rw [h.sum]
  exact (abs_add_le ..).trans (by
    exact_mod_cast add_le_add le (abs_le.2 ⟨h.range.1.trans rounding.1, rounding.2.trans h.range.2⟩))

omit lawE in
private theorem rate {σs σe B₀ : ℝ} (ranks : (x.d, x.m) = (F.d, F.m)) (prime : x.q.Prime) (ha : 30 ≤ x.a)
    (low : x.LowRate σs σe B₀) (drawn : F.Drawn μ A s e v) (moment : ∀ i t, Moment μ (s · i t) σs) :
    x.Rate σs σe B₀ := by
  obtain ⟨hd, hm⟩ := Prod.mk.inj ranks
  have le : (V : ℝ) ≤ σs ^ 2 :=
    (lawS.integral_sq (drawn.lawS ⟨0, x.one_le_d⟩ 0)).ge.trans (moment ⟨0, x.one_le_d⟩ 0).2
  refine .of_params low.omega (largeModulus_of_smallRate prime ha x.one_le_d (mod_cast x.one_lt.le) (mod_cast x.pos.le)
    (mod_cast h.nonneg) le low.smallRate ?_ ?_) low.smallRate <;> rw [hd, hm]
  exacts [h.base, h.growth]

private theorem identified {W : Prog Empty Empty} (H : ListMLWE P C W ϱ) : F.Identified P C where
  unique _ _ _ := h.unique
  plain x σs σe B₀ Ω _ μ _ A s e u ranks mem hn low drawn small := by
    have ha := (Nat.pow_le_pow_iff_right one_lt_two).1 hn
    have unique := h.unique mem ha
    rw [← (Prod.mk.inj ranks).1, ← (Prod.mk.inj ranks).2] at unique
    have bounded : ∀ᵐ ω ∂μ, Bounded F.Bs F.Be (s ω, e ω) := by
      simpa only [add_map_zero] using h.bounded lawS lawE drawn mem
    exact (prob_not_singles drawn.uniform bounded).trans (add_le_add unique (H.contains x _ _ _ Ω μ A s e u
      (h.rate lawS ranks mem.prime ha low drawn small.moment_s) drawn.uniform small drawn.sample))
  rounded x σs σe B₀ Ω _ μ _ A s e v χ ranks mem hn low drawn rounded := by
    have ha := (Nat.pow_le_pow_iff_right one_lt_two).1 hn
    have unique := h.unique mem ha
    rw [← (Prod.mk.inj ranks).1, ← (Prod.mk.inj ranks).2] at unique
    exact (prob_not_singles drawn.uniform (h.bounded lawS lawE drawn mem)).trans (add_le_add unique
      (H.rounded x _ _ _ Ω μ A s e v χ (le_trans (by norm_num) hn) mem.prime
        (h.rate lawS ranks mem.prime ha low drawn rounded.moment_s) drawn.uniform rounded drawn.sample))

end Family.Tight

end

private theorem exists_tight : ∀ F ∈ families,
    ∃ V B R, F.Tight V B R ∧ Centered F.lawS F.Bs V ∧ ∀ᵐ z : ℤ ∂F.lawE, |z| ≤ B := by
  have b := centered_binomial
  have f := centered_flat
  simp only [families, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨_, _, 0, ?_, b 3, (b 3).bound⟩, ⟨_, _, 0, ?_, b 2, (b 2).bound⟩, ⟨_, _, 0, ?_, b 2, (b 2).bound⟩,
    ⟨_, _, 2, ?_, b 3, (b 2).bound⟩, ⟨_, _, 2, ?_, b 2, (b 2).bound⟩, ⟨_, _, 1, ?_, b 2, (b 2).bound⟩,
    ⟨_, _, 2 ^ 12, ?_, f 2, (f 2).bound⟩, ⟨_, _, 2 ^ 12, ?_, f 4, (f 4).bound⟩,
    ⟨_, _, 2 ^ 12, ?_, f 2, (f 2).bound⟩⟩ <;>
    refine ⟨by repeat constructor, by decide, rfl, ?_, ?_, by decide⟩ <;> norm_num [kemKey, kemCipher, dsaKey]

/-- PAPER. Before Lemma 12.13: in the families the coefficients of `s` and `e` are bounded. -/
public theorem Family.Drawn.bounded {F : Family} {x : Numbers} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → Fin (x.m * x.d) → Fin x.n → Fin x.q} {s : Ω → Rows x.d x.n} {e' v : Ω → Rows x.m x.n}
    (drawn : F.Drawn μ A s e' v) (hF : F ∈ families) {χ : ZMod x.q → ℤ} (mem : F.Member x.a χ) :
    ∀ᵐ ω ∂μ, Bounded F.Bs F.Be (s ω, e' ω + (v ω).map fun c => χ c) :=
  have ⟨_, _, _, tight, lawS, lawE⟩ := exists_tight F hF
  tight.bounded lawS lawE drawn mem

/-- Section 12.5, last sentence, and the last sentence before Table 12.1: the solution is identified in the list. -/
public theorem identifiedFrom30_of (H : ListMLWE P C V ϱ) : IdentifiedFrom30 P C := fun F hF =>
  have ⟨_, _, _, tight, lawS, lawE⟩ := exists_tight F hF
  tight.identified lawS lawE H

/-! ### Theorem C applies to the families -/

namespace Family.Meets

variable {F : Family} {E c} {ωsq γ₀ η : ℚ} {a₀ k' : ℕ} (h : F.Meets E c ωsq γ₀ η a₀ k') (H : F.Identified P C)
include h

private theorem lowRate {x : Numbers} {χ : ZMod x.q → ℤ}
    (hx : (x.d, x.m, x.γ₀, x.η, x.ωsq) = (F.d, F.m, γ₀, η, ωsq)) (mem : F.Member x.a χ) (hn : 2 ^ 30 ≤ x.n) :
    x.LowRate E.σs E.σe E.B₀ := by
  obtain ⟨⟩ := F
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
  have eω : E.ω = x.ω := by
    rw [Numbers.ω, ← h.ω]
    exact (sqrt_sq (div_pos E.σe_pos E.σs_pos).le).symm
  exact (Numbers.Rate.of_params eω (h.large mem (h.degree_le.trans ((Nat.pow_le_pow_iff_right one_lt_two).1 hn)))
    (h.smallRate mem)).toLowRate

include H

/-- Theorem C (c) in a family. -/
private theorem solved_rounded : F.Solved P C γ₀ η ωsq k' := by
  intro x χ Ω _ μ _ A s e v hx mem hn hq drawn
  have low := h.lowRate hx mem hn
  obtain ⟨⟩ := F
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
  have ha : 30 ≤ x.a := (Nat.pow_le_pow_iff_right one_lt_two).1 hn
  have draws := draws_rows drawn.uniform drawn.lawS drawn.lawE drawn.independent drawn.independent_A
  have zero := h.prob_zero_le draws
  simp only [map_eq_zero_iff _ Negacyclic.ofRows_injective] at zero
  refine (H.rounded x _ _ _ Ω μ A s e v χ rfl mem hn low drawn
    (.of_roundedHyp (h.rounded mem draws).1)).trans
    (le_trans ?_ (tail_le h.rank h.tail (by omega) x.two_le hq))
  rw [x.bad_eq, Nat.cast_add, two_mul ((1 / 2 : ℝ) ^ _), ← add_assoc _ _ ((1 / 2 : ℝ) ^ _), add_comm]
  exact add_le_add_left (add_le_add le_rfl zero) _

/-- Theorem C (a) in a family without rounding: the route of Section 12.5 for keys of ML-KEM. -/
private theorem solved_plain (unrounded : F.lo = 0 ∧ F.hi = 0) : F.Solved P C γ₀ η ωsq k' := by
  intro x χ Ω _ μ _ A s e v hx mem hn hq drawn
  obtain rfl : χ = 0 := funext fun y =>
    ((mem.range y).2.trans_eq unrounded.2).antisymm (unrounded.1.ge.trans (mem.range y).1)
  have low := h.lowRate hx mem hn
  obtain ⟨⟩ := F
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
  have ha : 30 ≤ x.a := (Nat.pow_le_pow_iff_right one_lt_two).1 hn
  have draws := draws_rows drawn.uniform drawn.lawS drawn.lawE drawn.independent drawn.independent_A
  obtain ⟨-, small, zero⟩ := h.rounded mem draws
  have tail : Decays k' (x.d + x.m) x.η (E.B₀ ^ 4) :=
    have := E.one_le
    { h.tail with norm := h.tail.norm.trans (by gcongr; linarith [pow_pos (one_pos.trans_le this) 4]) }
  have bound := H.plain x _ _ _ Ω μ A s e v rfl mem hn low drawn (.of_indepCoef small)
  rw [← pZero_eq, zero, x.bad_eq, Nat.cast_add] at bound
  have target := tail_le h.rank tail (by omega) x.two_le hq
  simp only [add_map_zero]
  linarith [exp_pos (-x.η ^ 2 * ((x.d + x.m) * x.n) / E.B₀ ^ 4), pow_pos (one_half_pos (α := ℝ)) x.n]

end Family.Meets

/-- Section 12.5, before Table 12.1: Theorem C applies to the families for all sufficiently large `n`. -/
public theorem familiesFrom30_of (H : ListMLWE P C V ϱ) : FamiliesFrom30 P C :=
  have found := identifiedFrom30_of H
  { key512 := meets_key512.solved_plain (found _ (by simp [families])) ⟨rfl, rfl⟩
    key768 := meets_key768.solved_plain (found _ (by simp [families])) ⟨rfl, rfl⟩
    key1024 := meets_key1024.solved_plain (found _ (by simp [families])) ⟨rfl, rfl⟩
    cipher512 := meets_cipher512.solved_rounded (found _ (by simp [families]))
    cipher768 := meets_cipher768.solved_rounded (found _ (by simp [families]))
    cipher1024 := meets_cipher1024.solved_rounded (found _ (by simp [families]))
    dsa44 := meets_dsa44.solved_rounded (found _ (by simp [families]))
    dsa65 := meets_dsa65.solved_rounded (found _ (by simp [families]))
    dsa87 := meets_dsa87.solved_rounded (found _ (by simp [families])) }

theorem Family.Solved.publicKeys {k l η k' ωsq} (H : (dsaKey k l η).Solved P C (26 / 25) (1 / 100) ωsq k') :
    PublicKeysSolved P C k l η ωsq k' := by
  intro x Ω _ μ _ A s₁ s₂ t hx hq hr ha hl hD ht
  have := H x _ Ω μ A s₁ s₂ t hx (member_lowPart k l η
    ((Nat.pow_le_pow_iff_right one_lt_two).1 (le_trans (by norm_num) ha)) hq hr) ha hl hD
  have e (ω) : (t ω + (t ω).map fun c => -lowPart (c : ZMod x.q)) =
      (t ω).map fun c => 2 ^ 13 * highPart (c : ZMod x.q) := by
    ext i j
    rw [Matrix.map_apply, mul_highPart, ZMod.val_intCast, Int.emod_eq_of_lt (ht ω i j).1 (ht ω i j).2]
    rfl
  simp only [e] at this
  simp only [sub_eq_add_neg]
  exact (measureReal_mono fun _ => mt fun listed κ hκ => (listed κ hκ).mono le_rfl
    fun _ ⟨l, answer, mem, _⟩ => ⟨l, answer, mem⟩).trans this

public theorem FamiliesFrom30.publicKeys (H : FamiliesFrom30 P C) : PublicKeysFrom30 P C :=
  ⟨H.dsa44.publicKeys, H.dsa65.publicKeys, H.dsa87.publicKeys⟩

theorem Family.exists_member (F : Family) (h : 1 ≤ F.ratio ∧ F.ratio ≤ 2 ^ 15 ∧ F.lo ≤ 0 ∧ 0 ≤ F.hi ∧ 0 ≤ F.moment)
    {a : ℕ} (ha : 8 ≤ a) : ∃ q, F.Member a (0 : ZMod q → ℤ) ∧ q.log2 ≤ 2 ^ a := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (F.ratio * 2 ^ a) (by positivity)
  refine ⟨q, ⟨ha, hq, hlt.le, fun _ => ⟨h₃, h₄⟩, by simp; positivity⟩, ?_⟩
  have h₆ : a + 16 ≤ 2 ^ a := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
    have := b.lt_two_pow_self
    rw [pow_add 2 8]
    omega
  refine Nat.le_of_lt_succ
    ((Nat.log2_lt hq.ne_zero).2 ((Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_of_le h₆)).trans_le' ?_))
  calc q ≤ 2 * (2 ^ 15 * 2 ^ a) := hle.trans (by gcongr)
    _ = _ := by ring

/-- Every family has members of every degree `n ≥ 256`, with `lg q ≤ n`. -/
public theorem exists_member : ∀ F ∈ families, ∀ a, 8 ≤ a → ∃ q, F.Member a (0 : ZMod q → ℤ) ∧ q.log2 ≤ 2 ^ a := by
  simp only [families, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine fun _ => Family.exists_member _ ?_ <;>
    (try rw [dsaKey_moment]) <;> norm_num [kemKey, kemCipher, dsaKey]

end QL.KEM
