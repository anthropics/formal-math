/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Counts.Theorems.ExactTheoremA
import QL.P01.RankTwo.Base
import QL.P01.Descent.Rule
import QL.P01.Exact.FindPoly

/-! # The number of rounds of Find in terms of the number of calls (Lemma D.5) -/

public section

namespace QL

open Alg Shape

variable {k : ℕ}

/-- The calls that Lemma D.5 counts: those to the sampling oracle and the requests for at least one random bit. -/
@[expose] def Common.Proper : SamplingAndCoins.Query → Prop := Sum.elim ⊤ (0 < ·)

/-- If all calls are counted, the bound remains. -/
theorem Alg.Spaced.count_all {S : Interface} {α : Type} {ans : AllowedAnswers S} {cnt : S.Query → Prop} {R : ℕ}
    {t : Alg S α} (h : Spaced ans cnt R t) : Spaced ans ⊤ R t := by
  unfold Spaced at h ⊢
  exact fun ω E Φ τ u hτ rel => h ω E Φ τ u hτ ⟨rel.good, rel.cost, fun q _ => rel.gain q trivial⟩

/-! ## Step 2: the algorithm Approx with a rank-two oracle In Step 1, `𝗎(𝔄) ≤ T` is `Alg.Spaced _ _ T 𝔄`, which counts
rounds of loops and calls; a program takes at most `X^C` steps for each of them, by Proposition D.4 (a). The assertion
(i) is `Spaced.bind` (the bounds add), and for loops `Spaced.forEach`, `Spaced.loop_of_chains`; (ii) is `Spaced.loop`,
`Spaced.retry`; (iii) is `Spaced.answer`. In these rules a round and a call that is answered count as one event each,
besides the executions. -/

/-- Every iteration of a randomized rounding contains a call to the sampling oracle: (ii). -/
theorem NLat.rounding_spaced {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [Enumeration ι] [Enc ι] [DecidableEq κ] [Enumeration κ] [Enc κ]
    (S : NLat (EN k) ι) (a) (lift : (ι → EN k) →ₗ[EN k] Matrix κ κ (EN k)) (A ρ c) :
    Spaced ⊤ Common.Proper 3 (S.rounding a lift A ρ c) :=
  (Test.plain_instText ..).spaced_bind <| .retry (R := 1) (.bind (R' := 0) .ask fun _ _ =>
      (Test.plain_functionalOn ..).spaced_bind ((Test.plain_absLe₁ ..).spaced_bind .step))
    (by rintro ⟨_, o, -⟩; exact o.2 trivial)

section
variable {ι 𝒜 : Type} {κ : 𝒜 → Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι] [LinearOrder 𝒜]
  [∀ α, Fintype (κ α)] [∀ α, DecidableEq (κ α)] [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)] (C : Filtered (EN k) ι 𝒜 κ)
  (T a ρ)

/-- At most `#ℬ` iterations: (i). -/
theorem Filtered.orders_spaced (B F) : Spaced ⊤ Common.Proper ((B.card + 1) * 4) (C.orders T a ρ B F) :=
  .bind (R' := 0) (B.length_sort (· ≤ ·) ▸ .forEach fun _ _ _ =>
    .step_bind ((NLat.rounding_spaced ..).bind (R' := 0) fun _ _ => .step_bind .pure)) fun _ _ => .pure

variable [Fintype 𝒜]

theorem Filtered.sqrtStep_spaced (X) : Spaced ⊤ Common.Proper ((Fintype.card 𝒜 + 1) * 4) (C.sqrtStep T a ρ X) :=
  (C.orders_spaced ..).bind (R' := 0) fun _ _ => .step

end

/-- The rounds of the LLL algorithm and `lg N` square-root steps: (i). -/
theorem LatData.rankOne_spaced {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Unique ι] [Enc ι]
    (L : LatData (EN k) ι) :
    Spaced ⊤ Common.Proper (L.seedRounds + (k + 1) * 9) L.rankOne := by
  have step i p : Spaced ⊤ Common.Proper 8 (L.rankOneStep i p) :=
    .step_bind (.step_bind (((Filtered.sqrtStep_spaced ..).mono (by simp)).bind (R' := 0) fun _ _ => .step_bind .pure))
  have reduce : Spaced ⊤ Common.Proper L.seedRounds (lllText (S := SamplingAndCoins) (L.tpow (2 ^ k)).dualGram) :=
    .of_events ((meets_lllText (ok := ⊤) (posDef_dualGram _)).events.trans_eq (by rw [zero_add]; rfl))
  exact .step_bind (.step_bind (reduce.bind fun _ _ =>
    .step_bind (.step_bind (.step_bind ((Spaced.forEach fun i _ => step i).mono (by simp)).bind_pure))))

namespace Descent.Calculus

variable {ι ι' υ 𝒜 : Type} {κ : 𝒜 → Type} [Fintype ι] [Fintype ι'] [Fintype υ] [∀ α, Fintype (κ α)]
  [Fintype 𝒜] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [DecidableEq ι'] [∀ α, DecidableEq (κ α)] [Enumeration ι]
  [Enc ι] [Enumeration ι'] [Enc ι'] [Enumeration υ] [Enc υ] [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)]
  [Enumeration 𝒜] [Enc 𝒜] (C : Calculus (EN k) ι ι' υ 𝒜 κ)

omit [Enumeration υ] [Enc υ] [Fintype υ] in
/-- Every iteration in Lemma 22.18 contains a generation of random bits: (ii); the other loops have few iterations. -/
theorem quadric_spaced [Nonempty ι] (Θ μ c cs) :
    Spaced ⊤ Common.Proper (15 + 4 * numRounds Θ (Fintype.card ι) + 8 * Fintype.card 𝒜) (C.quadric Θ μ c cs) := by
  have dimension : 0 < (Enumeration.list : List ι).length := Fintype.card_pos.trans_eq (Enumeration.card_eq ι).symm
  have sketch n (signs : 0 < n) b B : Spaced ⊤ Common.Proper 3 (C.sketch n b B) :=
    .step_bind <| (plain_tauText _).spaced_bind <| .step_bind <| .step_bind <| .step_bind <| .step_bind <| .step_bind <|
    .retry (R := 1) (.bind (R' := 0) .ask fun _ _ => .step_bind <| .step_bind <| .step_bind <| .step_bind <|
      (Test.plain_absLe₁ ..).spaced_bind <| (Test.plain_absLe ..).spaced_bind .step)
      (by rintro ⟨_, o, -⟩; exact o.2 (Nat.mul_pos signs dimension))
  have orders T a ρ B F : Spaced ⊤ Common.Proper ((Fintype.card 𝒜 + 1) * 4) (C.fil.orders T a ρ B F) :=
    (C.fil.orders_spaced ..).mono (by gcongr; exact B.card_le_univ)
  have round n (signs : 0 < n) lam K₁ i s : Spaced ⊤ Common.Proper 3 (C.sumRound n lam K₁ i s) :=
    .step_bind ((sketch n signs ..).bind (R' := 0) fun _ _ => .step)
  have lowRank lam F Ψ K₀ ρ : Spaced ⊤ Common.Proper _ (C.lowRank Θ lam F Ψ K₀ cs ρ) :=
    .step_bind <| .step_bind <| (Spaced.forEach fun _ _ _ => round _ numSk_pos ..).bind
      fun _ _ => .step_bind <| .step_bind <| (orders ..).bind (R' := 0) fun _ _ => .step_bind .step
  refine .mono (.step_bind ((NLat.rounding_spaced ..).bind fun _ _ => .step_bind (.step_bind (.step_bind
    ((orders ..).bind fun _ _ => .step_bind (lowRank ..).bind_pure))))) ?_
  rw [List.length_range]
  omega

variable [under : Under k ι υ] [C.Lined] (P : Par)

omit [Fintype υ] [Enumeration υ] [Enc υ] in
/-- Every trial contains a call to the sampling oracle: (ii). -/
theorem descentStep_spaced [Nonempty ι] (ask cs c) : Spaced ⊤ (Sum.elim Common.Proper ⊥)
    (20 + 4 * numRounds P.Θ (Fintype.card ι) + 8 * Fintype.card 𝒜) (C.descentStep P ask cs c) := by
  have after μ d G H ξ η q a : Spaced ⊤ (Sum.elim Common.Proper ⊥) 0 (C.afterAnswer P μ c d G H ξ η q a) :=
    (exists_plain a).elim fun _ h => h.spaced
  have trial μ d G H : Spaced ⊤ (Sum.elim Common.Proper ⊥) 2 (C.trial P ask μ c d G H) := by
    refine Spaced.ask.bind (R' := 1) fun _ _ =>
      (Test.plain_functionalOn ..).spaced_bind <| .step_bind <| .step_bind <| .step_bind <|
        (Test.plain_absLe₁ ..).spaced_bind ?_
    split_ifs
    exacts [.step_bind (Spaced.ask.bind fun _ _ => after ..), Spaced.pure.mono zero_le_one]
  refine .mono (.step_bind <| (C.quadric_spaced ..).inl.bind fun _ _ => .step_bind <| .step_bind <|
    .step_bind <| (Test.plain_instText ..).spaced_bind <| .step_bind <| .step_bind <|
    .loop ⊤ trivial (fun H _ => trial _ _ _ H) (fun _ _ _ _ => trivial)
      (by rintro _ _ - ⟨_, o, -⟩; exact o.2 trivial)) ?_
  omega

variable {C P} {cs x c}

/-- The number of improvement steps is that of Theorem 22.4: (i). -/
theorem descent_spaced (h : C.Valid) (hΘ : C.Large P.a₀ P.Θ) (hc : C.L.IsMajorized c) (hx : C.Pieces cs x) (h0 : 0 < x)
    {N : ℕ} (hN : 2 + max 0 (c.logBound - Real.log x) ≤ N) : Spaced ⊤ (Sum.elim Common.Proper ⊥)
      ((N + 1) * (21 + 4 * numRounds P.Θ (Fintype.card ι) + 8 * Fintype.card 𝒜)) (C.descent P cs x c) := by
  have := h.nonempty
  have round s : Spaced ⊤ (Sum.elim Common.Proper ⊥) (20 + 4 * numRounds P.Θ (Fintype.card ι) + 8 * Fintype.card 𝒜)
      (C.descentRound P cs x s) := by
    refine .step_bind ?_
    split_ifs
    · exact (C.descentStep_spaced ..).bind (R' := 0) (by rintro (_ | _) - <;> exact .pure)
    · exact Spaced.pure.mono (Nat.zero_le _)
  refine (c.plain_normalizationText _).spaced_bind
    ((Spaced.loop_of_chains (N := N) round fun n s hs ho => ?_).mono (le_of_eq (by ring)))
  exact_mod_cast (le_add_of_nonneg_right zero_le_one).trans ((descent_steps h hΘ hc hx h0 hs ho).trans hN)

end Descent.Calculus

namespace Approx

private theorem approx_spaced_of {δ : ℕ} (U : LatData (EN k) (Fin δ)) {η : ℚ} (h : ParOk (2 ^ k, δ, η))
    {D r N T K R : ℕ} {A : ℚ} (hD : D = DOf (2 ^ k) δ η)
    (hr : r = (1 + D) ^ (δ * (δ - 1) / 2)) (hA : A = startOf U (U.lat.denScale U.T))
    (hR : ∀ l, 1 ≤ l → l ≤ D → (U.weyl (l • ω δ δ)).seedRounds ≤ R) (hN : 4 + A + (setting h).c 2 + (setting h).cQ ≤ N)
    (hT : T = (N + 1) * (21 + 4 * (Descent.numRounds (par k δ η).Θ r + 2) + 8 * (D + 1) ^ δ) + (r + 1) * 4)
    (hK : K = ((setting h).left A + 1) * ((δ + 2) * (2 + δ * (2 + D)) + 2 + D * (2 + (D + 1) ^ δ)) * 2) :
    Spaced ⊤ (Sum.elim Common.Proper ⊥) ((D + 1) * (R + (k + 1) * 9 + 1) + (K * (1 + T + 1) + (1 + T)))
    (approx U η) := by
  have A_nonneg : (0 : ℝ) ≤ A := hA ▸ (near_startOf U _).pos.le
  have one l (hl : l ∈ List.range' 1 D) : Spaced ⊤ Common.Proper (R + (k + 1) * 9) (U.weyl (l • ω δ δ)).rankOne := by
    obtain ⟨one_le, lt⟩ := List.mem_range'_1.1 hl
    exact (LatData.rankOne_spaced _).mono (Nat.add_le_add_right (hR l one_le (by omega)) _)
  have ones : Spaced ⊤ Common.Proper ((D + 1) * (R + (k + 1) * 9 + 1)) (ones U η D) :=
    (Spaced.forEach fun l hl _ => (Weyl.plain_latText U).spaced_bind (one l hl).bind_pure).mono (by simp)
  have calls : ∀ q, Sum.elim ((modelOf U h).DescIn A) (modelOf U h).RootOk q →
      Spaced ⊤ (Sum.elim Common.Proper ⊥) (1 + T) (calls U η q) := by
    rintro (⟨⟨g, j⟩, c, cs, x⟩ | ⟨ν, c⟩) hq <;> refine Spaced.tick.bind fun _ _ => ?_
    · obtain ⟨valid, -, card_le, rounds_le, steps_le⟩ := descIn_bounds U h hD hr A_nonneg hq
      rw [dimV_eq_card] at rounds_le
      refine Spaced.mono (valid.descentOn_eq ▸ (Square.plain_calculusText U valid.mem).spaced_bind
        (Descent.Calculus.descent_spaced (under := .of U) valid.valid ((hD ▸ valid).large (par_for h)) valid.maj
          valid.onEven valid.pos (steps_le.trans hN))) (hT ▸ le_add_right ?_)
      gcongr
    · have dim_le : dimV ν ≤ r := hr ▸ dimV_le_of_cols_le (le_trans (by omega) (hD ▸ hq.2.1 : 2 * ν.cols ≤ D))
      refine (Spaced.inl ((Square.plain_rootText U).spaced_bind (.step_bind (.step_bind (.step_bind
        ((Filtered.sqrtStep_spaced ..).bind (R' := 0) fun _ _ => .step)))))).mono (hT ▸ le_add_left ?_)
      exact Nat.mul_le_mul_right 4 (Nat.succ_le_succ ((Path.card_le ν ν).trans dim_le))
  subst hD hA
  refine .step_bind ((Test.plain_scale ..).spaced_bind ((plain_slackText ..).spaced_bind
    (ones.inl.bind fun O out => (plain_initText ..).spaced_bind ?_)))
  obtain ⟨start, -⟩ := inv_approx U h (Sure.inl (ones_sure U h) O out)
  refine (Spaced.subst (cnt := ⊥) (.of_events ((start.cycles_events Const.boot_good).trans ?_))
    (fun q _ => calls_sure U h q)
    (fun q o => calls q (start.cycles_asks Const.boot_good q o))
    fun _ _ => False.elim).bind (R' := 0) fun _ _ => .step
  rw [hK]
  push_cast
  gcongr
  exacts [le_rfl, le_rfl, mod_cast Shape.length_list_le δ _]

/-- Proof of Lemma D.5, Step 2: `𝗎(Approx) ≤ X^C`. -/
theorem approx_spaced {Γ : Ctx} {k δ : Γ.ι → ℕ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} {η : Γ.ι → ℚ}
    (hk : PolyU Γ fun i => 2 ^ k i) (hδ : PolyU Γ δ) (hU : Poly Γ U) (hη : Poly Γ η)
    (ok : ∀ i, ParOk (2 ^ k i, δ i, η i)) (hX : PBd Γ fun i => (2 * DOf (2 ^ k i) (δ i) (η i) + 1) ^ δ i ^ 2) :
    ∃ R, PBd Γ R ∧ ∀ i, Spaced ⊤ (Sum.elim Common.Proper ⊥) (R i) (approx (U i) (η i)) := by
  have hD := PolyU.num_DOf hk hδ hη ok hX
  have level : PBd Γ k := hk.bd.of_le fun _ => Nat.lt_two_pow_self.le
  have outer := PBd.left (P := fun i => setting (ok i)) hη (.startOf hk hδ hU (.data_denScale hk hδ hU)
    (.expDeg hk (.fin hδ) (LatData.poly_T hU) (Poly.data_mod hk (.fin hδ) hU) fun i => (U i).pos)) hδ.bd
  have shapes := hX.of_le fun i => length_list_le.2
  have rank : PBd Γ fun i => (1 + DOf (2 ^ k i) (δ i) (η i)) ^ (δ i * (δ i - 1) / 2) := hX.of_le fun i =>
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      ((Nat.div_le_self ..).trans (sq (δ i) ▸ Nat.mul_le_mul_left _ (Nat.sub_le ..))))
  have rounds := (PolyU.numRounds (Descent.Par.poly_Θ (Poly.num_par hk hδ hη ok))
    (n := fun i => (1 + DOf (2 ^ k i) (δ i) (η i)) ^ (δ i * (δ i - 1) / 2)) (by poly)).bd
  obtain ⟨gap, hgap, le⟩ := pbdR_gap hk hδ hU ok hX
  obtain ⟨R, hR, reductions⟩ := exists_seedRounds hk hδ hU hη ok hX
  exact ⟨_, by poly, fun i => approx_spaced_of (U i) (ok i) rfl rfl rfl (reductions i) (N := gap i + 2)
    (by push_cast; linarith [(abs_le.1 (le i)).2]) rfl rfl⟩

end Approx

/-! ## Step 3: the tower of rings -/

namespace RankTwo

/-- Proof of Lemma D.5, Step 3, by Step 2: RankTwo_N, `N ≥ 2`, with a rank-two oracle. -/
theorem exists_step_spaced : ∃ᵈ (c : ℕ) (e : ℕ), ∀ k (q : Query (EN (k + 1))),
    ∃ R, 2 * R + 1 ≤ (2 * 2 ^ (k + 1)) ^ c * q.bits ^ e ∧ Spaced ⊤ (Sum.elim Common.Proper ⊥) R (step k q) := by
  have hq : Poly upper fun p => p.2 := ⟨.inp, Query.pbd_leafCount .two_of_two⟩
  obtain ⟨R, hR, outer⟩ := Approx.approx_spaced hq.query_degree.un_two_pow_pred (.const (UnaryNumber.mk 4))
    (Poly.resValue hq.query_degree hq).fst (.const 1) (fun _ => parOk _)
    (((PBd.one_of_two.succ_pow Const.CPlane).add (.const 1)).of_le fun p =>
      (Nat.le_mul_of_pos_left _ (by positivity)).trans ((mul_pow_le_pow p.1).trans
        ((Nat.pow_le_pow_left (by omega) _).trans le_tsub_add)))
  obtain ⟨c, e, le⟩ := exists_pow_upper (((PBd.const 2).mul hR).add (.const 1))
  exact ⟨c, e, fun k q => ⟨_, le k q,
    (plain_resText q).spaced_bind ((outer ⟨k, q⟩).bind (R' := 0) fun o _ => (plain_readAnswer q _ _ o).spaced)⟩⟩

/-- The numbers that satisfy the first inequality of (23.2) with equality. -/
private def gaps (c e : ℕ) : ℕ → ℕ → ℕ
  | 0, β => β ^ e
  | k + 1, β => (2 * 2 ^ (k + 1)) ^ c * β ^ e * (1 + gaps c e k ((2 * 2 ^ (k + 1)) ^ Const.CBits))

/-- Proof of Lemma D.5, Step 3: by (iii), the first inequality of (23.2) holds for `𝗎`. -/
private theorem spaced_gaps {c e : ℕ} (step_spaced : ∀ k (q : Query (EN (k + 1))),
    ∃ R, 2 * R + 1 ≤ (2 * 2 ^ (k + 1)) ^ c * q.bits ^ e ∧ Spaced ⊤ (Sum.elim Common.Proper ⊥) R (step k q))
    (k β : ℕ) (q : Query (EN k)) (short : q.bits ≤ β) : Spaced ⊤ Common.Proper (gaps c (e + 3) k β) (rankTwo k q) := by
  have two_le := q.two_le_bits.trans short
  induction k generalizing β with
  | zero =>
    refine .of_events ((base_rounds q short _).trans (mod_cast ?_))
    calc 2 * β + 3 ≤ β ^ 3 := by nlinarith [Nat.mul_le_mul two_le two_le]
      _ ≤ β ^ (e + 3) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..)
  | succ k ih =>
    obtain ⟨R, few, outer⟩ := step_spaced k q
    have asks q' (o : (step k q).Asked (AllowedAnswers.add ⊤ ⊤) (.inr q')) :
        q'.bits ≤ (2 * 2 ^ (k + 1)) ^ Const.CBits :=
      ((step_asks q).of_top _ o).1.trans (Nat.pow_le_pow_left (by omega) _)
    refine (Spaced.answer outer.of_top (fun _ _ _ _ => trivial) fun q' o =>
      ih _ q' (asks q' o) (q'.two_le_bits.trans (asks q' o))).mono ?_
    rw [gaps]
    generalize gaps c (e + 3) k _ = T
    calc R * (T + 2) + (T + 1) ≤ (2 * R + 1) * (1 + T) := by nlinarith
      _ ≤ (2 * 2 ^ (k + 1)) ^ c * q.bits ^ e * (1 + T) := by gcongr
      _ ≤ _ := by gcongr <;> omega

/-- Proof of Lemma D.5, Step 3: the second inequality follows as in Step 2 of the proof of Lemma 23.6. -/
theorem exists_spaced : ∃ᵈ (c : ℕ) (e : ℕ), ∀ k (q : Query (EN k)),
    Spaced ⊤ Common.Proper ((2 ^ (k + 1) ^ 2) ^ c * q.bits ^ e) (rankTwo k q) := by
  obtain ⟨c, e, step_spaced⟩ := exists_step_spaced
  refine ⟨3 * (c + Const.CBits * (e + 3) + 1) / 2 + 1, e + 3, fun k q =>
    (spaced_gaps step_spaced k _ q le_rfl).mono ?_⟩
  have second := le_of_recurrence (t := fun k β => gaps c (e + 3) k β) (c := c) (e := e + 3) (b := Const.CBits)
    (fun β => by simp [gaps]) (fun k β => by simp [gaps]) k q.bits
  have factor := quasiR_two_pow_le (3 * (c + Const.CBits * (e + 3) + 1)) k
  rw [quasiR] at factor
  push_cast at factor second
  exact_mod_cast second.trans (mul_le_mul_left factor _)

end RankTwo

section
variable {Γ : Ctx} {k δ m : Γ.ι → ℕ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} (hk : PolyU Γ fun i => 2 ^ k i)
  (hU : Poly Γ U) (hm : PBd Γ m) (hn : ∀ a, PBd Γ fun i => quasi (2 ^ k i) ^ a)
include hk hU hm hn

/-- Proof of Lemma D.5, Step 3, last sentence: Approx with RankTwo_N as the rank-two oracle, by Step 2 and (iii). -/
theorem Approx.approxN_spaced {η : Γ.ι → ℚ} (hδ : PolyU Γ δ) (hη : Poly Γ η) (ok : ∀ i, ParOk (2 ^ k i, δ i, η i))
    (le : ∀ i, Part3.mStarOver Const.CR (k i) (δ i) (η i) ≤ m i) :
    ∃ R, PBd Γ R ∧ ∀ i, Spaced ⊤ Common.Proper (R i) (approxN (k i) (δ i) (U i) (η i)) := by
  obtain ⟨R, hR, outer⟩ := approx_spaced hk hδ hU hη ok (hm.of_le fun i =>
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans ((mul_pow_le_mStarOver (ok i)).trans (le i)))
  obtain ⟨c, e, inner⟩ := RankTwo.exists_spaced
  have digits : PBd Γ fun i => (DOf (2 ^ k i) (δ i) (η i)).log2 := (Poly.num_DOf hk.toPoly hδ hη ok).leafCount.of_le
    fun i => ((Nat.log2_lt (by have := four_le_DOf (ok i); omega)).2 (lt_two_pow_leafCount _)).le
  have tower := (hn c).mul ((((PBd.const (2 ^ 10)).mul hk.bd).mul (hk.bd.add digits)).pow e)
  refine ⟨_, (hR.mul (tower.add (.const 2))).add (tower.add (.const 1)), fun i => .answer (outer i).of_top
    (fun _ _ _ _ => trivial) fun q o => (inner _ q).mono (Nat.mul_le_mul ?_
      (Nat.pow_le_pow_left ((approx_asks_le (ok i) _).of_top _ o) e))⟩
  rw [quasi, Nat.size_pow]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.le_succ _) 2)) c

/-- Proof of Lemma D.5, Step 4: Verify accepts in its first execution, so Find consists of at most `m_*` executions of
Approx. -/
theorem LatData.find_spaced {β : Γ.ι → Type} [∀ i, Enc (β i)]
    {tr : ∀ i, Submodule (EN (k i)) (Fin (δ i) → EN (k i)) → β i} (hι : PolyEnum Γ fun i => Fin (δ i))
    (le : ∀ i, Part3.mStarOver Const.CR (k i) (δ i) (1 / 2 ^ k i) ≤ m i) :
    ∃ R, PBd Γ R ∧ ∀ i, Spaced ⊤ Common.Proper (R i) ((U i).find (tr i) (Approx.approxN (k i) (δ i))) := by
  obtain ⟨R, hR, parts⟩ := Approx.approxN_spaced
    (Γ := Γ.ext _ fun i V => ∃ A ∈ Echelon.proper (δ i), V = (U i).modif A) hk.weaken .var hm.weaken
    (fun a => (hn a).weaken) hι.un.weaken (poly_inv_pow hk).weaken Echelon.parOk_input fun p => le p.1
  obtain ⟨R', hR', le'⟩ := hR.of_ext (Small.modif hk hι hU)
  have count := (PBd.const 4).add ((hm.of_le fun i => (two_pow_le_mStarOver _).trans (le i)).mul (.const 3))
  refine ⟨_, (count.mul (hR'.add (.const 2))).add (hR'.add (.const 1)), fun i => .answer
    (ans' := fun V => (Approx.approxN _ _ V (1 / 2 ^ k i)).Out ⊤)
    (.of_events (LatData.findCalls_events (C := Const.CR) ?_)) (fun _ _ _ => id)
    fun V o => (parts ⟨i, V, LatData.findCalls_input o⟩).mono (le' ..)⟩
  rintro A hA o ⟨_, all, occurs⟩
  exact Approx.approxN_sure _ (Echelon.parOk_of_mem hA) o (all o occurs)

end

/-- Proof of Lemma D.5, for the text: for every sampling oracle, an initial segment of an execution of Find with `I`
calls and requests for at least one random bit has at most `(I + 1) 2^(C log² 2n) (m_* β)^C` rounds of loops, and a
program carries out Find with polynomially many steps for each round or call. Trusted form:
`ModuleLattices.StepsBetweenCalls`. -/
theorem findQuery_spaced {Γ : Ctx} {x : Γ.ι → FiltQuery} (hx : ∀ i, (x i).Valid) (hk : ∀ i, 1 ≤ (x i).k) (hp : Poly Γ x)
    (hm : PBd Γ fun i => ModuleLattices.samplingRank Const.CA (x i).n (x i).k)
    (hn : ∀ a, PBd Γ fun i => quasi (x i).n ^ a) (cs : ℕ) :
    (∃ R, PBd Γ R ∧ ∀ i, Spaced ⊤ Common.Proper (R i) ((x i).find Approx.approxN)) ∧
      Feas Γ (fun _ => baseAns cs) fun i => (x i).find Approx.approxN :=
  have ⟨R, hR, spaced⟩ := LatData.find_spaced (tr := fun i => (hx i).under) (un_overDegree hx hk hp) (poly_overO hk hp)
    hm (fun a => (hn a).of_le fun i => Nat.pow_le_pow_left (quasi_mono (hx i).bounds.1) a)
    (enum_overRank hx hk hp) fun i => (hx i).mStarOver_le
  have rounds i : Spaced ⊤ Common.Proper (R i) ((x i).find Approx.approxN) :=
    (hx i).plain_overText.spaced_bind (spaced i)
  ⟨⟨R, hR, rounds⟩, feas_findQuery hx hk hp hm fun i => (rounds i).count_all⟩

end QL
