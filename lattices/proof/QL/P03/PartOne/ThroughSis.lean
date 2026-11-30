/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.QKit
import QL.Analysis.Asymp.Tactic.Rules
public import QL.P02.PartThree.ThroughSis
import QL.P02.Iterate.Checker
import QL.P02.Quick
import QL.P03.Quick
import QL.Prob.Test.Solvers
public import QL.P03.PartOne.Written
import QL.Cited.MM11.Main
import QL.Cited.Reg09.Scheme
public import QLStatement.Cited.Reg09
import QL.Num.Logs.Basic

/-! # Paper 3, Remark 12.3, fifth and sixth sentence: CVP through search LWE and SIS, without Theorem A -/

public section

namespace QL.P03

open Alg QL.Common P02 Matrix Real Filter
open MM11 (successProb)

attribute [local instance] P02.Turns.machine

/-! ## Samples as keys -/

section
variable {n m m' q : ℕ} [NeZero q] (le : m ≤ m')

private theorem ringEquivCongr_eq (a : ZMod q) : ZMod.ringEquivCongr (one_mul q).symm a = a.val := by
  rw [← ZMod.ringEquivCongr_val (one_mul q).symm, ZMod.natCast_zmod_val]

private theorem firstKey_eq : firstKey (n := n) (q := q) le =
    (fun y => (y.1ᵀ, fun i => ZMod.ringEquivCongr (one_mul q).symm (y.2 i))) ∘ Samples.take (Fin.castLE le) := by
  simp only [ringEquivCongr_eq]
  rfl

theorem lweColumns_map_one (α : ℝ) : (lweColumns n m q (floorLaw (α * q) (1 / 2))).map
    (Prod.map id fun b i => ZMod.ringEquivCongr (one_mul q).symm (b i)) = keyLaw n m q 1 α := by
  rw [lweColumns_eq]
  same_draws [keyLaw, rounded, roundedAt, Nat.cast_one, one_mul] with A s e
  refine Prod.ext rfl (funext fun i => ?_)
  simp [liftT, vecMul, mulVec, dotProduct, mul_comm, ringEquivCongr_eq (A _ _), ringEquivCongr_eq (s _)]

/-- P03, after Corollary 5.2: for `g = 1` the error distribution is that of [Reg09, Theorem 1.1]. -/
theorem lweRounded_map_firstKey (α : ℝ) : (lweRounded n m' q α).map (firstKey le) = keyLaw n m q 1 α := by
  rw [firstKey_eq, ← PMF.map_comp, lweRounded_map_take (Fin.castLE_injective le), ← lweColumns_map_one, lweColumns,
    PMF.map_comp]
  rfl

theorem uniformLaw_map_firstKey :
    (uniformLaw (Samples (ZMod q) (ZMod q) m' n)).map (firstKey le) = uniformLaw _ := by
  rw [firstKey_eq, ← PMF.map_comp, uniformLaw_map_take (Fin.castLE_injective le)]
  exact PMF.map_uniform_equiv
    ((transposeAddEquiv ..).toEquiv.prodCongr (.piCongrRight fun _ => (ZMod.ringEquivCongr (one_mul q).symm).toEquiv))

end

/-- PAPER. P03 Section 12: the tuple in Corollary 12.1 (b) consists of a public key and an encryption of `μ` in the
cryptosystem of [Reg09, Section 5]; `firstKey` writes the samples as columns, and `ℤ_q` is `ℤ_(1 q)`. -/
theorem view_map_firstKey {n m q : ℕ} [NeZero q] (α : ℝ) (μ : Bool) :
    (Reg09.view ((Reg09.keyGen n m (Reg09.psiBar q α)).map Prod.fst) μ).map
      (fun v => (firstKey le_rfl v.1, v.2.1, (v.2.2.val : ZMod (1 * q)))) = (keyLaw n m q 1 α).bind (encrypt μ) := by
  have keys : (Reg09.keyGen n m (Reg09.psiBar q α)).map Prod.fst = lweRounded n m q α := Reg09.keyGen_map_fst
  rw [keys, ← lweRounded_map_firstKey le_rfl]
  same_draws [Reg09.view, Reg09.encrypt, encrypt] with pk r
  have indicator {M : Type} [AddCommMonoid M] (f : Fin m → M) : ∑ i with r i, f i = ∑ i, (r i).toNat • f i := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by cases r i <;> simp
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) ?_)
  · refine (Finset.sum_apply j {i | r i} pk.1).trans ?_
    simp [viewOf, firstKey, indicator, mulVec, dotProduct, mul_comm]
  · simp only [viewOf, firstKey, Reg09.encryptWith, indicator, ← ringEquivCongr_eq]
    cases μ <;> simp [dotProduct, Reg09.half, mul_comm, add_comm]

/-! ## The numbers -/

theorem le_padded (n m q : ℕ) : 2 * n * logb 2 q ≤ padded n m q :=
  le_trans (by logs) (Nat.cast_le.2 (le_max_right m (Nat.clog 2 (q ^ (2 * n)))))

/-- The hypotheses of the three theorems. -/
structure ThroughParams (n m q : ℕ) (α2 δ : ℚ) : Prop where
  q_le : q ≤ 2 * n ^ 2
  δ_pos : 0 < δ
  solver : SSTX09.Params n (padded n m q) q α2
  small : SSTX09.cLoss * (2⁻¹ : ℝ) ^ n ≤ throughProb (successProb (padded n m q) q δ)
  numbers : SisNumbers n (padded n m q) q (throughSq (padded n m q) α2) (throughProb (successProb (padded n m q) q δ))

/-- The approximation factor of Theorem 4.5 (b) for these numbers. -/
@[expose] noncomputable def throughFactor (n m q : ℕ) (α2 δ : ℚ) : ℝ :=
  P02.cA * √(throughSq (padded n m q) α2) *
    √(n * logb 2 (n * padded n m q * √(throughSq (padded n m q) α2) / throughProb (successProb (padded n m q) q δ)))

private theorem padded_regevM_le {n q : ℕ} {t : ℝ} (ht : 0 < t) :
    padded n (regevM t n q) q ≤ regevM (t + 1) n q := by
  refine max_le (Nat.ceil_le_ceil (by gcongr; linarith)) ?_
  rw [← natCeil_logb_natCast]
  refine Nat.ceil_le_ceil ?_
  push_cast
  rw [logb_pow]
  push_cast
  gcongr <;> linarith

/-- Regev's parameters satisfy the hypotheses, and the approximation factor is `O(n^(3/2) log⁴ n)`. In `samples`: the
bound of [SSTX09] on `α`, and the hypothesis of Theorem 4.5 on `q`. -/
theorem regev_throughParams (c : ℕ) {t : ℝ} (ht : 0 < t) : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q.Prime → n ^ 2 ≤ q →
    q ≤ 2 * n ^ 2 → ThroughParams n (regevM t n q) q (regevAlphaSq n) (1 / (4 * n ^ c)) ∧
      throughFactor n (regevM t n q) q (regevAlphaSq n) (1 / (4 * n ^ c)) ≤ C * n ^ (3 / 2 : ℝ) * log n ^ 4 := by
  let M n := regevM (t + 1) n (2 * n ^ 2)
  let β m n := √(throughSq m (regevAlphaSq n))
  have factor : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, P02.cA * β (M n) n *
      √(n * logb 2 (n * M n * β (M n) n / (1 / n ^ (15 * c + 79)))) ≤ C * (n ^ (3 / 2 : ℝ) * log n ^ 4) := by
    simp only [β, throughSq, ← Rat.natCeil_cast (K := ℝ)]
    asymp [M, regevM, regevAlphaSq]
  have samples : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ M n →
      √(regevAlphaSq n) < 1 / (16 * √m) ∧ m ≤ n ^ 2 ∧ P02.cA * β m n * √(n * logb 2 n) ≤ n ^ 2 := by
    simp only [β, throughSq, ← Rat.natCeil_cast (K := ℝ)]
    asymp [M, regevM, regevAlphaSq]
  have prob : ∀ᶠ n : ℕ in atTop, ∀ m q : ℕ, m ≤ n ^ 2 → n ^ 2 ≤ q → q ≤ 2 * n ^ 2 →
      throughProb (successProb m q (1 / (4 * n ^ c))) ∈ Set.Icc (1 / n ^ (15 * c + 79) : ℚ) 1 := by
    asymp [throughProb, successProb]
  have small : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 0 < regevAlphaSq n ∧
      SSTX09.cLoss * (2⁻¹ : ℝ) ^ n ≤ 1 / n ^ (15 * c + 79) := by asymp [regevAlphaSq]
  refine factor.imp fun C factor => ?_
  filter_upwards [factor, samples, prob, small] with n factor samples prob ⟨hn, α_pos, small⟩ q prime hq hq'
  let m' := padded n (regevM t n q) q
  have m_pos : 1 ≤ m' := (Nat.ceil_pos.2 (by logs [prime.two_le])).trans_le (le_max_left ..)
  have m_le : m' ≤ M n := (padded_regevM_le ht).trans (regevM_le prime.pos hq' (by linarith))
  obtain ⟨α_lt, le_sq, modulus⟩ := samples m' m_pos m_le
  obtain ⟨prob_ge, prob_le⟩ := prob m' q le_sq hq hq'
  have prob_ge' : (1 / n ^ (15 * c + 79) : ℝ) ≤ throughProb (successProb m' q (1 / (4 * n ^ c))) := by
    simpa using (Rat.cast_le (K := ℝ)).2 prob_ge
  have one_le_sq : 1 ≤ throughSq m' (regevAlphaSq n) := Nat.ceil_pos.2 (by positivity)
  have β_le : β m' n ≤ β (M n) n := sqrt_le_sqrt (mod_cast Nat.ceil_mono (by gcongr))
  refine ⟨⟨hq', by positivity, ⟨one_le_two.trans hn, prime, le_padded .., α_pos, α_lt⟩, small.trans prob_ge', hn, m_pos,
    one_le_sq, lt_of_lt_of_le (by positivity) prob_ge, prob_le, modulus.trans (mod_cast hq)⟩,
    le_trans ?_ (factor.trans_eq (mul_assoc ..).symm)⟩
  have prob_pos := lt_of_lt_of_le (by positivity) prob_ge'
  change _ * √(throughSq m' _) * √(_ * logb 2 (_ * m' * √(throughSq m' _) / throughProb (successProb m' ..))) ≤ _
  gcongr
  exact one_lt_two

/-! ## The three reductions -/

private theorem asks_onFirst {n m m' q : ℕ} (le : m ≤ m') (x : Samples (ZMod q) (ZMod q) m' n) {ans} :
    (onFirst le x).Asks ans (·.length = keyLen n m q 1) :=
  .bind (.ask (length_keyBits _)) fun _ _ => .pure

private theorem dist_onFirst {n m m' q : ℕ} (le : m ≤ m') (β : HBox (keyLen n m q 1) 1)
    (x : Samples (ZMod q) (ZMod q) m' n) :
    ((onFirst le x).subst (Hole.once 1)).Dist (holeLaws β) ((hbit β (keyBits (firstKey le x))).map some) := by
  have run := (Law.ask (S := runsSig) (L := runsLaws β) (q := keyBits (firstKey le x)) rfl).map
    fun l => some (l.headD false)
  refine (run.hole_once (asks_onFirst le x)).congr ?_
  same_draws [hbit]

private theorem hfast_onFirst [HMode] [Phase] {Γ : Ctx} {n m m' q : Γ.ι → ℕ} {le : ∀ i, m i ≤ m' i}
    {x : ∀ i, Samples (ZMod (q i)) (ZMod (q i)) (m' i) (n i)} (hn : PolyU Γ n) (hm : PolyU Γ m) (hq : Poly Γ q)
    (hx : Poly Γ x) : HFast Γ (fun i => keyLen (n i) (m i) (q i) 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
      fun i => (onFirst (le i) (x i)).subst (Hole.once 1) :=
  have key : Poly Γ fun i => firstKey (le i) (x i) := by poly [firstKey]
  (HFast.once (.const _) (by poly [keyBits]) fun _ => length_keyBits _).map (by poly)

private theorem TellsKeys.le_adv {n m m' q a o : ℕ} [NeZero q] {α2 δ : ℚ} {β : HBox a o}
    (h : TellsKeys n m q 1 α2 δ β) (le : m ≤ m') :
    δ ≤ |RandomFunction.signedAdvantage (fun x => (hbit β (keyBits (firstKey le x))).map some) (lweRounded n m' q √α2)
    (uniformLaw _)| := by
  rw [TellsKeys, ← lweRounded_map_firstKey le, ← uniformLaw_map_firstKey le, Cryptography.adv_map] at h
  simp only [RandomFunction.signedAdvantage, RandomFunction.accepts, ← PMF.map_bind, PMF.pr_map]
  simpa [Cryptography.testAdvantage, Cryptography.signedAdvantage, Cryptography.acceptProbability, Set.preimage] using h

/-- The numbers are read off the input. -/
structure RegevGiven (Γ : Ctx) (k m q : Γ.ι → ℕ) (α2 δ : Γ.ι → ℚ) : Prop where
  ok : (QCtx.of Γ).Ok
  rank : PolyU Γ k
  samples : PolyU Γ m
  modulus : Poly Γ q
  rate : Poly Γ α2
  advantage : Poly Γ δ
  inv_α2 : PBd Γ fun i => ⌈1 / α2 i⌉₊
  inv_δ : PBd Γ fun i => ⌈1 / δ i⌉₊
  params : ∀ i, ThroughParams (k i + 1) (m i) (q i) (α2 i) (δ i)

namespace RegevGiven

variable {Γ : Ctx} {k m q : Γ.ι → ℕ} {α2 δ : Γ.ι → ℚ} (h : RegevGiven Γ k m q α2 δ)
include h

private theorem unary_q : PolyU Γ q :=
  .of_bd h.modulus (((PBd.const 2).mul (h.rank.un_succ.bd.pow 2)).of_le fun i => (h.params i).q_le)

private theorem unary_padded : PolyU Γ fun i => padded (k i + 1) (m i) (q i) := by
  poly [padded, h.rank, h.samples, h.modulus]

private theorem sqrt_throughSq : PBd Γ fun i => (throughSq (padded (k i + 1) (m i) (q i)) (α2 i)).sqrt := by
  refine (h.unary_padded.bd.mul h.inv_α2).of_le fun i => (Nat.sqrt_le_self _).trans (Nat.ceil_le.2 ?_)
  have α_pos := (h.params i).solver.pos
  generalize padded (k i + 1) (m i) (q i) = m'
  logs

variable [∀ i, Fact (q i).Prime] [∀ i, NeZero (padded (k i + 1) (m i) (q i))]
  {z : ∀ i, RatMatrix (k i) (k i) × QVec (k i)} (hz : Poly Γ z) (basis : ∀ i, Common.HasIndependentColumns (z i).1)
  [HMode] [Phase] [Among] [Turns] [Turns.Built] [HSlot.Listed] [Fact HMode.allow]
include hz basis

/-- Theorem 4.5 (b), with the oracle for SIS that the two cited reductions make from the distinguisher. -/
private theorem exists_viaKeys [Alphabet] [Alphabet.Built] :
    ∃ (t : ∀ i, Alg holeSig (Option (QVec (k i)))) (c : Γ.ι → ℕ),
    HFast Γ (fun i => keyLen (k i + 1) (m i) (q i) 1) (fun _ => 1) (fun _ => 2) c t ∧
      (∀ i, let m' := padded (k i + 1) (m i) (q i)
        Follows (keyLen (k i + 1) (m i) (q i) 1) 1 (viaTest (δ i) (α2 i)
          (fun x => runsP (onFirst (le_max_left ..) x)) (thmA₂ (k i) m' (q i) (throughSq m' (α2 i))
            (throughProb (successProb m' (q i) (δ i))) (z i))) (t i)) ∧
      ∀ i (β : HBox (keyLen (k i + 1) (m i) (q i) 1) 1), Among.ok β.env →
        TellsKeys (k i + 1) (m i) (q i) 1 (α2 i) (δ i) β →
        ((t i).risk β (2⁻¹ ^ (k i + 3)) fun o => ¬∃ v ∈ o,
          (CVP (k i) (throughFactor (k i + 1) (m i) (q i) (α2 i) (δ i))).IsSolution (z i) v) ≤
            .ofReal (2⁻¹ ^ (k i + 1)) := by
  have hn := h.rank.un_succ
  have hm := h.samples
  have hq := h.modulus
  have hm' := h.unary_padded
  have hα := h.rate
  have hδ := h.advantage
  have δ_pos i := (h.params i).δ_pos
  have pos i : 0 < successProb (padded (k i + 1) (m i) (q i)) (q i) (δ i) := by
    have := δ_pos i
    unfold successProb
    positivity
  have thmA := fast_thmA₂ hm' hq (by poly [throughSq]) (by poly [throughProb, successProb])
    (by poly [pbd_inv_throughProb, pbd_inv_successProb, unary_q]) h.rank hz h.sqrt_throughSq
    (fun i => (h.params i).numbers) basis
  have given : ThroughGiven Γ _ _ q α2 _ :=
    ⟨h.ok, hn, hm', hq, hα, fun i => (h.params i).solver, pos, fun i => (h.params i).small⟩
  obtain ⟨c, t, does⟩ := given.does_viaTest (a := fun i => keyLen (k i + 1) (m i) (q i) 1) (o := fun _ => 1)
    (by poly) (.const _) h.unary_q hδ h.inv_δ δ_pos (test := fun _ x => runsP (onFirst (le_max_left ..) x))
    (D := fun _ β x => (hbit β (keyBits (firstKey (le_max_left ..) x))).map some)
    (.of_dist (hfast_onFirst hn.weaken hm.weaken hq.weaken .var) (fun _ => (follows_runsP (asks_onFirst _ _)).among)
      fun _ β _ _ law => law.unique (dist_onFirst _ β _)) thmA
  refine ⟨t, c, does.fast.mono (.const 1) (fun _ => one_le_two) fun _ => le_rfl, does.follows,
    fun i β env tells => ?_⟩
  obtain ⟨_, law, acts⟩ := does.exists_law i β env
  obtain ⟨𝒪, success, dist⟩ := acts (tells.le_adv _)
  refine (risk_le_add (does.fast.wf i)).trans ((add_le_add_left (((law.prob _).trans (dist.prob _).symm).trans_le
    (prob_thmA₂ (h.params i).numbers success (basis i))) _).trans ?_)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have pos : (0 : ℝ) ≤ 2⁻¹ ^ k i := by positivity
  push_cast
  simp only [pow_succ]
  linarith

/-- The same for the distinguisher in the proof of Corollary 12.1 (b). -/
private theorem exists_viaViews (H : Type) [Gates H] [Gates.Matrices H] [Enc H] [@Alphabet.Built _ _ _ (.of H)]
    {a o : Γ.ι → ℕ} (ha : PolyU Γ a) (ho : PolyU Γ o) :
    ∃ (t : ∀ i, Alg holeSig (Option (QVec (k i)))) (c : Γ.ι → ℕ), HFast Γ a o (fun _ => 2) c t ∧
      (∀ i, Follows (a i) (o i) (throughSis H (k i) (m i) (q i) (α2 i) (δ i) (z i)) (t i)) ∧
      ∀ i (β : HBox (a i) (o i)), β.Plain → Among.ok β.env → TellsViews (k i + 1) (m i) (q i) (α2 i) (δ i) β →
        ((t i).risk β (2⁻¹ ^ (k i + 3)) fun o => ¬∃ v ∈ o,
          (CVP (k i) (throughFactor (k i + 1) (m i) (q i) (α2 i) (δ i))).IsSolution (z i) v) ≤
            .ofReal (2⁻¹ ^ (k i + 1)) := by
  let _ := Alphabet.of H
  obtain ⟨t, c, fast, printed, finds⟩ := h.exists_viaKeys hz basis
  obtain ⟨_, fast', acts, follows⟩ := exists_guessing h.ok ha ho h.rank.un_succ h.samples h.modulus H fast
  refine ⟨_, _, fast', fun i => follows i _ (printed i), fun i β hβ env adv => ?_⟩
  obtain ⟨β', ⟨-, env'⟩, guess, le⟩ := acts i β hβ env
  exact (le ..).trans (finds i β' env' (guess _ _ adv))

end RegevGiven

variable {G : Type} [Gates G]

variable (G) in
/-- The parameters and the circuit; `n = k + 1`. -/
private structure ThroughIn : Type where
  (k m q : ℕ)
  [prime : Fact q.Prime]
  (α2 δ : ℚ)
  D : Common.QuantumCircuit G
  wf : D.WellFormed
  params : ThroughParams (k + 1) m q α2 δ

attribute [local instance] ThroughIn.prime

private instance (x : ThroughIn G) : NeZero (padded (x.k + 1) x.m x.q) := ⟨Nat.ne_zero_of_lt x.params.numbers.one_le⟩

private theorem ThroughIn.one_le_time (x : ThroughIn G) : 1 ≤ cvpTime x.m x.α2 x.δ :=
  (Nat.ceil_pos.2 (one_div_pos.2 x.params.δ_pos)).trans_le (le_add_self.trans le_self_add)

/-- The numbers are read off an input that begins with them. -/
private theorem regevGiven {β : ThroughIn G → Type} [∀ x, Enc (β x)] (b : ∀ x, β x) :
    RegevGiven (posed (fun x : ThroughIn G => cvpTime x.m x.α2 x.δ) (fun x => ((x.k + 1, x.m, x.q, x.α2, x.δ), b x))
      fun x => CVP x.k 0) (·.1.k) (·.1.m) (·.1.q) (·.1.α2) (·.1.δ) := by
  obtain ⟨hu, ha, hz⟩ := poly_posed (u := fun x : ThroughIn G => cvpTime x.m x.α2 x.δ)
    (a := fun x => ((x.k + 1, x.m, x.q, x.α2, x.δ), b x)) (A := fun x => CVP x.k 0)
  have rates := ha.fst.snd.snd.snd
  exact ⟨.of Poly.given.un_leafCount .sz, hz.fst.enum_of_matrix.un,
    .of_bd ha.fst.snd.fst (hu.bd.of_le fun _ => by unfold cvpTime; omega), ha.fst.snd.snd.fst, rates.fst, rates.snd,
    hu.bd.of_le fun _ => Nat.le_add_left .., hu.bd.of_le fun _ => by unfold cvpTime; omega, fun i => i.1.params⟩

variable [Gates.Matrices G] [Gates.Lawful G]

/-- The parameters of Remark 12.3 are in the range of the reductions, and the factor is the stated one. -/
private theorem eventually_through (c : ℕ) {t : ℝ} (ht : 0 < t) : ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
    1 ≤ n ∧ ∀ (q : ℕ) [NeZero q] (D : Common.QuantumCircuit G),
      let m := regevM t n q
      let α2 := regevAlphaSq n
      let δ : ℚ := 1 / (4 * n ^ c)
      q.Prime → n ^ 2 ≤ q → q ≤ 2 * n ^ 2 → BreaksRegev n m q √α2 (1 / n ^ c) D → cvpTime m α2 δ ≤ n ^ C ∧
        ThroughParams n m q α2 δ ∧ throughFactor n m q α2 δ ≤ C * n ^ (3 / 2 : ℝ) * log n ^ 4 ∧
        ∃ wf : D.WellFormed, ∀ E, TellsViews n m q α2 δ (D.box wf D.blank E) := by
  obtain ⟨factor, regev⟩ := regev_throughParams c ht
  obtain ⟨C, larger⟩ := exists_regevConst (c + 10) factor
  refine ⟨C, ?_⟩
  filter_upwards [regev, eventually_breaksRegev G c ht, eventually_ge_atTop 1]
    with n regev large hn
  refine ⟨hn, fun q _ D prime hq hq' hD => ?_⟩
  obtain ⟨params, factor_le⟩ := regev q prime hq hq'
  obtain ⟨time, breaks⟩ := large q hq hq'
  obtain ⟨test, acc, tests, adv⟩ := breaks _ D hD
  exact ⟨time.trans (larger n hn).1, params, factor_le.trans (larger n hn).2, test.wf,
    fun E => by rwa [tests.eq test E] at adv⟩

omit [Gates.Matrices G] [Gates.Lawful G] in
/-- From the risk of failure for the factor `γ` to the probability of success for a larger factor. -/
private theorem le_wins [HMode] [Phase] {k a o : ℕ} {z : RatMatrix k k × QVec k} (hz : Common.HasIndependentColumns z.1)
    {γ γ' : ℝ} (le : γ ≤ γ') {t : Alg holeSig (Option (QVec k))} {β : HBox a o} {μ}
    (hμ : t.DistWithin β (2⁻¹ ^ (k + 3)) μ)
    (finds : (t.risk β (2⁻¹ ^ (k + 3)) fun o => ¬∃ v ∈ o, (CVP k γ).IsSolution z v) ≤ .ofReal (2⁻¹ ^ (k + 1))) :
    1 - 2⁻¹ ^ (k + 1) ≤ (CVP k γ').wins z μ := by
  refine hμ.le_pr (sub_le_self _ (by positivity)) ?_
  rw [sub_sub_cancel]
  exact le_trans (risk_mono fun _ fails ⟨v, hv, sol⟩ => fails ⟨v, hv, (sub_CVP le z hz).2 v sol⟩) finds

/-- The factor that the reductions give. -/
private noncomputable abbrev ThroughIn.factor (x : ThroughIn G) : ℝ := throughFactor (x.k + 1) x.m x.q x.α2 x.δ

variable [Enc G]

/-- The program on the quantum machine. -/
private theorem exists_onMachine [Gates.Kitted G] : ∃ᵈ s : MadeU, ∀ x : ThroughIn G,
    let a := ((x.k + 1, x.m, x.q, x.α2, x.δ), x.D)
    (∀ γ ≥ x.factor, TellsViews (x.k + 1) x.m x.q x.α2 x.δ (x.D.box x.wf x.D.blank) →
      s.runner.Solves (cvpTime x.m x.α2 x.δ) a (CVP x.k γ) (1 - 2⁻¹ ^ (x.k + 1))) ∧
    ∀ z, Common.HasIndependentColumns z.1 → s.runner.FollowsOver (2⁻¹ ^ (x.k + 1)) x.D (cvpTime x.m x.α2 x.δ) (a, z)
      (throughSis Crypto.Gate x.k x.m x.q x.α2 x.δ z) := by
  have given := regevGiven (G := G) (·.D)
  obtain ⟨-, ha, hz⟩ := poly_posed (u := fun x : ThroughIn G => cvpTime x.m x.α2 x.δ)
    (a := fun x => ((x.k + 1, x.m, x.q, x.α2, x.δ), x.D)) (A := fun x => CVP x.k 0)
  have allow : Fact HMode.allow := ⟨trivial⟩
  obtain ⟨t, _, fast, follows, finds⟩ := given.exists_viaViews hz (·.2.2) Crypto.Gate ha.snd.circuit_a ha.snd.circuit_o
  obtain ⟨s, hs⟩ :=
    exists_finding fast.weaken (.const 2) (given.rank.un_add (.const (UnaryNumber.mk 3))) ha.snd (·.1.wf)
    (poly_cvpTime poly_numbers)
  refine ⟨s, fun x => ⟨fun γ le tells z hz => (hs ⟨x, z, hz⟩).1 _ _ fun _ within => ?_, fun z hz => ?_⟩⟩
  · exact le_wins hz le within (finds _ _ (Common.QuantumCircuit.plain_box _) trivial tells)
  · have accurate : (2⁻¹ : ℝ) ^ (x.k + 3) ≤ 2⁻¹ ^ (x.k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact (hs ⟨x, z, hz⟩).2 _ _ accurate (follows ⟨x, z, hz⟩)

/-- The programs that generate circuits over `G`, with the words `τ` for rotations and phase shifts. -/
private theorem exists_overGates [Letters G] [Gates.Equipped G] {τ : Turns} {W}
    (worded : @Turns.Worded (HMode.plain.gates G) .none τ (Letters.env G) W) :
    ∃ᵈ r : MadeRunners, ∀ x : ThroughIn G,
      let a := (x.k + 1, x.m, x.q, x.α2, x.δ)
      (∀ γ ≥ x.factor, TellsViews (x.k + 1) x.m x.q x.α2 x.δ (x.D.box x.wf x.D.blank (Letters.env G)) →
        (Runners.ofSource r).SolvesOver (cvpTime x.m x.α2 x.δ) a x.D (CVP x.k γ) (1 - 2⁻¹ ^ (x.k + 1))) ∧
      ∀ z, Common.HasIndependentColumns z.1 →
        (Runners.ofSource r).FollowsOver (cvpTime x.m x.α2 x.δ) a x.D (Expand.glue G) z
          (throughSis G x.k x.m x.q x.α2 x.δ z) := by
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  have turns := built_of_worded worded
  have gates := Alphabet.built_over G .all id
  have allow : Fact HMode.allow := ⟨trivial⟩
  have sized := regevGiven (G := G) fun x => (unary x.D.inputQubits, unary x.D.outputQubits)
  obtain ⟨-, ha, hz⟩ := poly_posed (u := fun x : ThroughIn G => cvpTime x.m x.α2 x.δ)
    (a := fun x => ((x.k + 1, x.m, x.q, x.α2, x.δ), unary x.D.inputQubits, unary x.D.outputQubits))
      (A := fun x => CVP x.k 0)
  obtain ⟨t, _, fast, follows, finds⟩ :=
    sized.exists_viaViews hz (·.2.2) G (.of_unary ha.snd.fst) (.of_unary ha.snd.snd)
  obtain ⟨r, hr⟩ := exists_runners fast (.const 2) (·.1.wf) (poly_cvpTime poly_numbers) (·.1.one_le_time)
  refine ⟨r, fun x => ⟨fun γ le tells z hz => (hr ⟨x, z, hz⟩).1 _ fun _ law => ?_, fun z hz => ?_⟩⟩
  · exact le_wins hz le law.within (finds ⟨x, z, hz⟩ _ (Common.QuantumCircuit.plain_box _ _) rfl tells)
  · exact (hr ⟨x, z, hz⟩).2 _ (follows ⟨x, z, hz⟩)

variable (G) in
/-- No assumption. P03 Remark 12.3, fifth and sixth sentence, on the quantum machine and over `G`: CVP from Theorem 4.5,
[MM11, Proposition 4.10 (ii)] and [SSTX09, Theorem 4.1], without Theorem A. The circuit is only run and called, so it
need not be classical. -/
theorem exists_cvpThroughSis [Gates.Turned G] :
    ∃ᵈ (s : MadeU) (r : MadeRunners), CvpThroughSis G s.runner (Runners.ofSource r) := by
  obtain ⟨_, _, τ, W, worded⟩ := Gates.Turned.exists_words (G := G)
  obtain ⟨s, machine⟩ := exists_onMachine (G := G)
  obtain ⟨r, gates⟩ := exists_overGates worded
  refine ⟨s, r, fun c t ht => ?_, fun c t ht => ?_, inferInstance, inferInstance, MM11.sft, MM11.kernels,
    inferInstance, Prep.series, τ, .machine, Expand.glue G,
    ⟨P02.Reals.quick, quickSvp, MM11.SFT.quick, MM11.Kernels.quick, quick_of_worded worded, quick_machine⟩,
    fun c t ht => ?_⟩
  · refine (eventually_through (G := G) c ht).imp fun _ large =>
      large.mono fun n ⟨hn, large⟩ q _ D prime hq hq' hD => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hn
    obtain ⟨time, params, factor, wf, tells⟩ := large q D prime hq hq' hD
    have : Fact q.Prime := ⟨prime⟩
    exact ⟨time, (machine ⟨k, _, q, _, _, D, wf, params⟩).1 _ factor (tells _)⟩
  · refine (eventually_through (G := G) c ht).imp fun _ large =>
      large.mono fun n ⟨hn, large⟩ q _ D prime hq hq' hD => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hn
    obtain ⟨time, params, factor, wf, tells⟩ := large q D prime hq hq' hD
    have : Fact q.Prime := ⟨prime⟩
    exact ⟨time, (gates ⟨k, _, q, _, _, D, wf, params⟩).1 _ factor (tells _)⟩
  · obtain ⟨C, regev⟩ := regev_throughParams c ht
    filter_upwards [(tendsto_add_atTop_nat 1).eventually regev] with k regev q _ D n m α2 δ hq hq' wf _ z hz
    let x : ThroughIn G := ⟨k, m, q, α2, δ, D, wf, (regev q Fact.out hq hq').1⟩
    exact ⟨(machine x).2 z hz, (gates x).2 z hz⟩

end QL.P03
