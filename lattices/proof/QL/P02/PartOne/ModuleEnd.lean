/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Untold
import QL.Num.Logs.Basic
import QL.Poly.Tactic.Reuse.Keep
import QL.P02.PartOne.End
import QL.P02.ModuleTrial.Trial
import QL.P02.CoinsTime.ModuleText
public import QLStatement.P02.PartOne
public import QL.P02.CoinsTime.Solve

/-! # Paper 2, Theorem 10.2: success probability, running time, the trusted machine -/

public section

namespace QL.P02

open Real Common Alg End

section
variable {a d m q bsq : ℕ} {δ : ℚ} {𝒪 : MsisOrc (2 ^ a) d m q} {bd : MsisInst (2 ^ a) d m q → ℕ}

/-- The hypotheses of Theorem 10.2 on the numbers. -/
structure ModNumbers (a d m q bsq : ℕ) (δ : ℚ) : Prop extends RootNumbers cMod (2 ^ a * d) m q bsq δ where
  primePow : IsPrimePow q

namespace ModNumbers

variable (h : ModNumbers a d m q bsq δ)
include h

theorem numbers : MsisNumbers a d m (primeOf q) q √bsq δ (epsPow (2 ^ a * d) m δ cMod)
    (rootApx (bsq * (2 ^ a * d : ℕ))) (3 / 2) (etaApx (epsPow (2 ^ a * d) m δ cMod)) := by
  have hp := h.params (e := cMod) h.pos h.le_one (by decide)
  obtain ⟨p, e, prime, he, rfl⟩ := (isPrimePow_nat_iff q).1 h.primePow
  rw [primeOf_pow prime he]
  refine { hp with one_le := h.one_le, prime := prime, pow := ⟨e, he, rfl⟩, one_le_beta := hp.one_le_h, eps_le := ?_ }
  logs [epsPow, cM, cMod, h.two_le, h.one_le, h.pos, h.le_one]

theorem trialParams : TrialParams (2 ^ a * d) (epsPow (2 ^ a * d) m δ cMod) (rootApx (bsq * (2 ^ a * d : ℕ))) (3 / 2)
    (0.4 * δ : ℚ) (2 * trialK (2 ^ a) (2 ^ a * d) m δ (rootApx (bsq * (2 ^ a * d : ℕ)))
      (etaApx (epsPow (2 ^ a * d) m δ cMod)) 1 : ℚ) := h.numbers.params.trialParams_trialK Nat.one_le_two_pow

variable [NeZero q]

/-- P02 Theorem 10.2: the success probability. -/
theorem prob_thmM (h𝒪 : δ ≤ 𝒪.success (ModuleSIS (2 ^ a) d m q √bsq) (uniformLaw _))
    {B : RatMatrix (2 ^ a * d) (2 ^ a * d)}
    (hB : Common.HasIndependentColumns B) (hm : IsMod (xMatrix (2 ^ a) _) (latL (cols B))) :
    (thmM (2 ^ a) d m q bsq δ B).prob (askLaws (fun _ => msisBd (2 ^ a) m bsq) 𝒪.spec) (fun o => ¬∃ v ∈ o,
      (MinimaFiltration _ (cMod * √bsq * √((2 ^ a * d : ℕ) * logb 2 ((2 ^ a * d : ℕ) * m / δ)))).IsSolution B v ∧
        Covers B (cMod * √bsq * √(2 ^ a * d : ℕ)) ((δ / ((2 ^ a * d : ℕ) * m)) ^ cMod) v) ≤
          .ofReal (2⁻¹ ^ (2 ^ a * d + 2)) := by
  have hn := h.numbers
  refine le_trans (prob_mono fun o _ no ⟨v, hv, good⟩ => no ⟨v, hv, ?_⟩) (((fromTrialsO_spec (diff := False)
    h.trialParams hn.le_eta (indep_cols.2 hB) (isRoot_xMatrix (Nat.two_pow_pos a) (dvd_mul_right ..)) hm).toFn
      hB).prob_subst hn.eta_le fun x ⟨pair, mod⟩ =>
        (hn.coinTrial (h.klein (by decide)) h𝒪 pair mod).exists_law ((hn.numbers pair).le_trialK _))
  refine h.minima_covers le_rfl ?_
  convert good using 1
  push_cast
  ring

end ModNumbers

end

/-- P02 Theorem 10.2: the running time. -/
theorem fast_thmM {Γ : Ctx} {a d m q bsq : Γ.ι → ℕ} {δ : Γ.ι → ℚ} [∀ i, NeZero (q i)]
    {B : ∀ i, RatMatrix (2 ^ a i * d i) (2 ^ a i * d i)} (hd : PolyU Γ d) (hm : PolyU Γ m) (hq : Poly Γ q)
    (hN : PolyU Γ fun i => 2 ^ a i)
    (hs : Poly Γ bsq) (hδ : Poly Γ δ) (hδ' : PBd Γ fun i => ⌈1 / δ i⌉₊) (hB : Poly Γ B)
    (h : ∀ i, ModNumbers (a i) (d i) (m i) (q i) (bsq i) (δ i)) (basis : ∀ i, Common.HasIndependentColumns (B i))
    (hm' : ∀ i, IsMod (xMatrix (2 ^ a i) _) (latL (cols (B i)))) :
    Fast Γ (fun i _ => msisBd (2 ^ a i) (m i) (bsq i)) fun i =>
      thmM (2 ^ a i) (d i) (m i) (q i) (bsq i) (δ i) (B i) := by
  refine .of_brisk ?_ (readable_msis hN hm hs)
  unfold thmM withPrime
  keep prime := poly_primeOf hq
  have hn := hN.un_mul hd
  have hb := poly_rootApx (hs.rat_natCast.rat_mul hn.toPoly.rat_natCast)
  refine brisk_withNumbers (fun i => (h i).numbers.params) (fun _ => Nat.one_le_two_pow) hN hn hm
    (poly_epsPow hn.toPoly hm.toPoly hδ cMod) hδ hδ' hb (.const 1) fun {_ φ} hφ given => ?_
  have brisk := timed_mtrialCoins (hd.le hφ) (hm.le hφ) (hq.le hφ) (prime.le hφ) (hN.le hφ) (hs.le hφ) (hδ.le hφ)
    given.hb given.hη ((msisBd.polyU hN hm hs).bd.le hφ) (fun j => (h (φ j)).numbers)
    fun j => (h (φ j)).klein (by decide)
  exact given.brisk_minimaTextO (hB.le hφ) (fun _ => basis _) (hN.le hφ) ((poly_xMatrix hN.toPoly hn).le hφ)
    (fun _ => isRoot_xMatrix (Nat.two_pow_pos _) (dvd_mul_right ..)) (fun _ => hm' _)
    ⟨fun _ _ x => ((h _).numbers.sure_mtrialCoins x.1 x.2).mono fun _ => WellFormed.vector, fun _ _ => trivial, brisk⟩

theorem isMod_of_isModule {N n : ℕ} (hN : 0 < N) (hn : N ∣ n) {B : RatMatrix n n} (h : IsModuleLattice N B) :
    IsMod (xMatrix N n) (latL (cols B)) := by
  rw [← lat_eq_latL]
  refine (isRoot_xMatrix hN hn).isMod_of_le (isLat_latP B) (Submodule.map_span_le .. |>.2 ?_)
  rintro _ ⟨j, rfl⟩
  exact vecR_mulVec (xMatrix N n) (B.col j) ▸ h j

/-- GUARD. Reading of `IsModuleLattice`: it says `x M = M` (P02 Section 10) for the lattice `M` of `B`. -/
theorem isModule_iff {N n : ℕ} (hN : 0 < N) (hn : N ∣ n) {B : RatMatrix n n} :
    IsModuleLattice N B ↔ IsMod (xMatrix N n) (Common.latticeOf B) :=
  ⟨fun h => lat_eq_latL B ▸ isMod_of_isModule hN hn h, fun h j =>
    h.le ⟨_, Submodule.subset_span ⟨j, rfl⟩, (vecR_mulVec (xMatrix N n) (B.col j)).symm⟩⟩

/-- The numbers of Theorem 10.2. -/
structure ModIdx : Type where
  (a d m q bsq : ℕ)
  δ : ℚ
  [q_ne : NeZero q]
  holds : ModNumbers a d m q bsq δ

attribute [instance] ModIdx.q_ne

theorem ModIdx.degree_le (k : ModIdx) : 2 ^ k.a ≤ 2 ^ k.a * k.d :=
  Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left (two_pos.trans_le k.holds.two_le))

theorem ModIdx.rank_le (k : ModIdx) : k.d ≤ 2 ^ k.a * k.d := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

theorem isMod_two_pow {a d : ℕ} {B : RatMatrix (2 ^ a * d) (2 ^ a * d)} (h : IsModuleLattice (2 ^ a) B) :
    IsMod (xMatrix (2 ^ a) _) (latL (cols B)) := isMod_of_isModule (Nat.two_pow_pos _) (dvd_mul_right ..) h

/-- P02 Theorem 10.2, with the program as data. -/
theorem exists_modules : ∃ᵈ s : MadeAfter, Modules cMod s.oalg := by
  obtain ⟨s, carries, finds⟩ := exists_findsMinima (κ := ModIdx) (n := fun k => 2 ^ k.a * k.d)
    (u := fun k => k.m + ⌈1 / k.δ⌉₊) (a := fun k => (2 ^ k.a, k.d, k.m, k.q, k.bsq, k.δ))
    (inst := fun k => IsModuleLattice (2 ^ k.a)) (t := fun k => thmM (2 ^ k.a) k.d k.m k.q k.bsq k.δ)
    (bd := fun k _ => msisBd (2 ^ k.a) k.m k.bsq) fun ⟨hu, ha, hB⟩ =>
      fast_thmM (PolyU.of_le (by poly) hB.un_dim fun i => i.1.rank_le)
        (PolyU.of_le (by poly) hu fun _ => Nat.le_add_right ..) (by poly)
        (PolyU.of_le ha.fst hB.un_dim fun i => i.1.degree_le) (by poly) (by poly)
        (hu.bd.of_le fun _ => Nat.le_add_left ..) hB (fun i => i.1.holds) (fun i => i.2.2.1)
        fun i => isMod_two_pow i.2.2.2
  refine ⟨s, fun a d m q bsq _ δ 𝒪 hn hm hq hb pos le_one le h𝒪 => ?_,
    _, _, _, fun a d m q bsq _ δ hn hm hq hb pos le_one le B hB hM =>
      (carries ⟨a, d, m, q, bsq, δ, ⟨hn, hm, hb, pos, le_one, le⟩, hq⟩ B hB hM).executes⟩
  have numbers : ModNumbers a d m q bsq δ := ⟨⟨hn, hm, hb, pos, le_one, le⟩, hq⟩
  exact finds ⟨a, d, m, q, bsq, δ, numbers⟩ 𝒪 _ _ _ (by positivity) fun B hB hM =>
    (numbers.prob_thmM h𝒪 hB (isMod_two_pow hM)).trans (ofReal_half_pow_le (Nat.le_add_right ..))

end QL.P02
