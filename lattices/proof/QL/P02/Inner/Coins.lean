/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Untold
public import QLStatement.P02.Lemmas.Coins
public import QL.P02.Coins.Law
import QL.Algo.Lattice.Basis.Solve
import QL.P02.Sis.Comb
import QL.P02.CoinsTime.ModuleText
import QL.P02.CoinsTime.Sis
import QL.Algo.Draw.Gaussian.Cont
import QL.Algo.Draw.Klein.Rules
import QL.Witness.Inputs
import QL.Text.Alg.Law.Chance
import QL.Lattice.Smoothing.Bounds

/-! # Paper 2: Lemma A.2 and Proposition A.4 on the trusted machine -/

public section

namespace QL.P02

open Real Common Alg End

/-! ## The run of a combining procedure that is given by its parts -/

section
variable {n m l : ℕ} {q : Fin m → ℕ} {a : Input n q} {s : List Bool × ℕ}

private theorem asks_nextPart : (nextPart a s).Asks (idealAns n fun _ => l) UnifOnly := by
  refine .bind (.ask trivial) fun o _ => ?_
  cases o.getD (.inl none)
  exacts [.pure, .bind (.ask (Nat.le_add_left ..)) fun _ _ => .pure]

private theorem events_nextPart : (nextPart a s).events (.on (idealAns n fun _ => l)) ≤ 2 := by
  refine (wp_bind_le (r' := 1) (good_on ..) (events_ask ..) fun o _ => ?_).trans_eq one_add_one_eq_two
  cases o.getD (.inl none)
  exacts [zero_le, events_ask ..]

/-- The new state is at most twice as long as the answer. -/
private theorem leafCount_le_of_out {s'} (out : (nextPart a s).Out (idealAns n fun _ => l) (.inl s')) :
    leafCount s' ≤ 2 * l := by
  obtain ⟨_ | _ | x, short, out⟩ := out
  iterate 2 cases out
  obtain ⟨j, lt, same⟩ := out
  cases same
  have answer : 2 + (leafCount x.1 + leafCount x.2) ≤ l := short _ rfl
  have number : leafCount (show ℕ from j) ≤ 2 * leafCount x.1 :=
    leafCount_nat_mono (Nat.le_of_lt_succ (lt (Nat.le_add_left ..)))
  change leafCount x.2 + leafCount (show ℕ from j) ≤ _
  omega

/-- The procedure makes uniform choices only, and each part takes three steps. -/
theorem combSteps_givenText : CombSteps (fun _ => l) (3 * l + 1) (givenText (n := n) (q := q) l) where
  asks a := .bind (.forEachUntil (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial)
    fun _ _ _ _ _ _ => asks_nextPart) fun _ _ => .pure
  events a := (wp_forEachUntil_le (good_on ..) (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial)
    fun _ _ _ _ _ _ => events_nextPart).trans_eq (by rw [List.length_range]; push_cast; ring)

end

theorem idealLaw_iff {n : ℕ} {I α : Type} {O : I → Type} {𝒪 : RandomFunction I O} {t : Alg (Ideal n I O) α} {μ} :
    IdealLaw 𝒪 t μ ↔ t.Dist (idealLaws n 𝒪) μ := idealLaws_eq 𝒪 ▸ ⟨Distributed.dist, Law.distributed⟩

section
variable {Γ : Ctx} {n m l : Γ.ι → ℕ} {q : ∀ i, Fin (m i) → ℕ}

theorem brisk_givenText (hl : PolyU Γ l) {a : ∀ i, Input (n i) (q i)} (ha : Poly Γ a) :
    Brisk Γ (fun i => idealAns (n i) fun _ => l i) fun i => givenText (l i) (a i) := by
  refine .bind (.forEachUntil (fun i _ s => leafCount s ≤ 2 * l i + 2) (fun _ => Nat.le_add_left ..)
    (fun _ _ _ _ _ _ _ _ out => (leafCount_le_of_out out).trans le_self_add)
    (.of_le (by poly) fun _ _ ⟨_, _, _, le⟩ => le) (by poly) (.const _) ?_)
    (.pure (by poly))
  refine (timed_consult (ha.weaken.mk Poly.var.snd) hl.bd.weaken).bind (.sum_elim (by poly) (.pure (by poly)) ?_)
  poly

theorem readable_move (hm : PolyU Γ m) (hl : PolyU Γ l) :
    Readable Γ (I := fun i => Stage (n i) (q i)) (fun i _ => Move (m i)) (fun i _ => l i) fun _ _ => True :=
  ⟨hl.weaken, .sum (.option (.pi (.fin hm.weaken) .int)) (.prod .nat (.list .bool))⟩

end

/-! ## Lemma A.2 -/

section
open Draw

/-- One program for a family of texts with random bits. -/
private theorem exists_sampling {ι : Type} {u : ι → ℕ} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
    [∀ i, Enc.Injective (γ i)] {x : ∀ i, α i} {t : ∀ i, Alg coinSig (γ i)} (h : Brisk (told u x) (fun _ => ⊤) t) :
    ∃ᵈ s : Made, ∀ i ν Φ, (t i).Dist .fair ν → Φ ν → Samples s.oalg (u i) (x i) (t i) Φ := by
  obtain ⟨s, draws⟩ := exists_draws (h.bind (k := fun _ y => .pure (some y)) (.pure Poly.var.some))
  exact ⟨s, fun i ν _ law holds =>
    ⟨(draws i).1, (draws i).2.2 _ fun _ below => ⟨ν, below.eq_of_dist (law.map _), holds⟩⟩⟩

/-- Lemma A.2 (a), with the program as data. -/
theorem exists_samplesCoset : ∃ᵈ s : Made, SamplesCoset s.oalg := by
  obtain ⟨hp, hx⟩ := poly_told (ι := ℕ × Σ m, {x : List (QVec m) × QVec m × ℚ // KleinOk x.1 x.2.2 x.2.1})
    (u := (·.1)) (x := fun i => i.2.2.1)
  obtain ⟨s, samples⟩ := exists_sampling
    (swift_klein' (polyU_dim hx.snd.fst) hx.fst hx.snd.snd hx.snd.fst hp fun i => i.2.2.2)
  refine ⟨s, inferInstance, fun m p B c sq hp indep mem pos le => ?_⟩
  have ok : KleinOk B sq c := ⟨indep, mem_spanQ.2 mem, pos, le⟩
  have law := dist_klein B sq c p
  refine samples (p, ⟨m, (B, c, sq), ok⟩) _ _ law ⟨fun y hy => ?_, ?_⟩
  · exact map_sub toSpace y c ▸ mem_spanZ.1 (sure_klein.of_top y (law.out hy))
  · exact map_exact indep (sqrt_pos.2 (Rat.cast_pos.2 pos)) c ▸ (PMF.tv_map_le ..).trans (tv_kleinLaw ok hp)

/-- Lemma A.2 (b), with the program as data. -/
theorem exists_samplesNormal : ∃ᵈ s : Made, SamplesNormal s.oalg := by
  obtain ⟨s, samples⟩ := exists_sampling (swift_cont (poly_told (u := fun p : ℕ => p) (x := fun p => p)).1)
  refine ⟨s, inferInstance, fun p hp => ?_⟩
  obtain ⟨γ, prob, bits, normal, far⟩ := exists_coupling_contOf hp
  refine samples p _ _ (dist_cont p) ⟨fun y hy => ?_, _, _, γ, prob, Prod.snd, contOf p ∘ Prod.fst, ⟨measurable_snd,
    normal⟩, .comp ⟨.of_discrete, PMF.toMeasure_map _ _ .of_discrete⟩ ⟨measurable_fst, bits⟩, by simpa using far⟩
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  exact (contOf_spec p ω).imp_right fun ⟨a, e⟩ => ⟨a, _, e⟩

end

/-! ## From `β²` to `⌊β²⌋` -/

private theorem sqrt_le_iff_floor {x : ℤ} (hx : 0 ≤ x) {β : ℝ} (hβ : 0 ≤ β) : √x ≤ β ↔ √x ≤ √(⌊β ^ 2⌋₊ : ℕ) := by
  lift x to ℕ using hx
  rw [sqrt_le_left hβ, sqrt_le_sqrt_iff (Nat.cast_nonneg _), Int.cast_natCast, Nat.cast_le,
    Nat.le_floor_iff (sq_nonneg β)]

/-- The problems depend only on `⌊β²⌋`; so `β²` may be taken to be an integer in Proposition A.4. -/
theorem SIS_eq_floor {n m q : ℕ} {β : ℝ} (hβ : 0 ≤ β) : SIS n m q β = SIS n m q √(⌊β ^ 2⌋₊ : ℕ) :=
  congrArg (SISIn n m q) (Set.ext fun _ => sqrt_le_iff_floor (by positivity) hβ)

@[inherit_doc SIS_eq_floor]
theorem moduleSIS_eq_floor {N d m q : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    ModuleSIS N d m q β = ModuleSIS N d m q √(⌊β ^ 2⌋₊ : ℕ) := by
  unfold ModuleSIS
  congr with a z
  rw [sqrt_le_iff_floor (by positivity) hβ]

section
variable {x : ℚ} (h : 1 ≤ √x)
include h

private theorem floor_sq : ⌊√(x : ℝ) ^ 2⌋₊ = ⌊x⌋₊ := by
  rw [sq_sqrt (zero_le_one.trans (one_le_sqrt.1 h)), Rat.natFloor_cast]

private theorem one_le_floor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (mod_cast one_le_sqrt.1 h)

private theorem sqrt_floor_le : √(⌊x⌋₊ : ℕ) ≤ √x := by
  have one_le : 1 ≤ x := mod_cast one_le_sqrt.1 h
  exact sqrt_le_sqrt (mod_cast Nat.floor_le (zero_le_one.trans one_le))

end

private theorem delta_eq {m : ℕ} {x δ : ℚ} : δ / (2 * m * ⌊√x⌋) = unitDelta m ⌊x⌋₊ δ := by
  rw [← Int.natCast_floor_eq_floor (sqrt_nonneg _), natFloor_sqrt, Rat.natFloor_cast]
  rfl

private theorem comb_floor {n m q r ε δ b P η rs} {x : ℚ} (h : CombNumbers (m := m) n q r √x ε δ b P η rs) :
    CombNumbers n q r √(⌊x⌋₊ : ℕ) ε δ b P η rs :=
  { h with
    one_le_h := one_le_sqrt.2 (mod_cast one_le_floor h.one_le_h)
    le_b := (mul_le_mul_of_nonneg_right (sqrt_floor_le h.one_le_h) (sqrt_nonneg _)).trans h.le_b }

private theorem msis_floor {a d m p q ε δ b P η} {x : ℚ} (h : MsisNumbers a d m p q √x δ ε b P η) :
    MsisNumbers a d m (primeOf q) q √(⌊x⌋₊ : ℕ) δ ε b P η := by
  obtain ⟨e, he, power⟩ := h.pow
  rw [show primeOf q = p from power ▸ primeOf_pow h.prime he]
  exact { h with
    one_le_beta := one_le_sqrt.2 (mod_cast one_le_floor h.one_le_beta)
    le_b := (mul_le_mul_of_nonneg_right (sqrt_floor_le h.one_le_beta) (sqrt_nonneg _)).trans h.le_b }

/-! ## Proposition A.4 -/

section
variable {κ : Type} {β I : κ → Type} {O : ∀ k, I k → Type} [∀ k, Enc (β k)] [∀ k, Enc (I k)] [∀ k x, Enc (O k x)]
  [∀ k x, Dec (O k x)] {n u bd : κ → ℕ} {a : ∀ k, β k} {ok : ∀ k, List (QVec (n k)) × ℚ → Prop}

/-- One program for a family of trials. -/
private theorem exists_trial {t : ∀ k, (trialSig (n k)).Query → Alg (Ask (I k) (O k)) (QOut (n k))}
    (ne : ∀ k x, ok k x → x.1 ≠ [])
    (fast : ∀ {Γ : Ctx} {φ : Γ.ι → κ}, PolyU Γ (u <| φ ·) → Poly Γ (a <| φ ·) → PBd Γ (n <| φ ·) →
      (Readable Γ (O <| φ ·) (fun i _ => bd (φ i)) fun _ _ => True) ∧
      Brisk (Γ.query (fun i => trialSig (n (φ i))) (ok <| φ ·)) (fun x => askAns fun _ => bd (φ x.1))
        fun x => t (φ x.1) x.2.1)
    (found : Poly (.given a) a → Poly (.given a) u := by exact fun _ => by poly) :
    ∃ᵈ s : MadeAfter, ∀ k B s' good ε b P κ' K diff, ok k (B, s') →
      (∀ 𝒪, good 𝒪 → CoinTrial (fun _ => bd k) 𝒪 (t k (B, s')) ε b P κ' K B s' diff) →
      RunsTrial s.oalg (u k) (a k) (bd k) (t k) good ε b P κ' K B s' diff := by
  obtain ⟨hu, hx⟩ := poly_told (ι := Σ k, {x // ok k x}) (u := fun i => u i.1) (x := fun i => (a i.1, i.2.1))
  have dim := hx.snd.fst.leafCount.of_le fun i =>
    (dim_le_leafCount _).trans (leafCount_le_of_mem (List.head_mem (ne _ _ i.2.2)))
  obtain ⟨read, brisk⟩ := fast hu hx.fst dim
  have trial := brisk.le (Ctx.Le.refl.cut hx.snd fun i => i.2.2)
  have output :
      Fast (told ..) (fun i _ => bd i.1) fun i : Σ k, {x // ok k x} => (t i.1 i.2.1).bind fun o => .pure (some o) :=
    .of_brisk (by poly) read
  obtain ⟨s, carries⟩ := output.exists_untold (of_input fun h => (found .given).le h.fst.le_given)
  refine ⟨s, fun k B s' _ _ _ _ _ _ _ pair law => ?_⟩
  have carried := carries ⟨k, (B, s'), pair⟩
  refine ⟨s.untold, carried.executes, carried.halts, fun 𝒪 h𝒪 => carried.law fun μ below => ?_⟩
  obtain ⟨ν, dist, isTrial⟩ := law 𝒪 h𝒪
  exact ⟨ν, below.eq_of_dist (dist.map _), isTrial⟩

end

/-- The numbers `n, m, q, β², δ, b, P, η̂, ε` of a trial for SIS, with a property. -/
private structure SisIdx (Q : ℕ → ℕ → ℕ → ℚ → ℚ → ℚ → ℚ → ℚ → ℝ → Prop) : Type where
  (n m q : ℕ)
  (βsq δ b P η : ℚ)
  ε : ℝ
  [m_ne : NeZero m]
  [q_ne : NeZero q]
  holds : Q n m q βsq δ b P η ε

attribute [instance] SisIdx.m_ne SisIdx.q_ne

private theorem Params.comb {n m q : ℕ} {h ε : ℝ} {δ b P η : ℚ} (hp : Params n m h ε δ b P η) (hq : Drawable n b q) :
    CombNumbers n (fun _ : Fin m => q) 1 h ε δ b P η 1 :=
  ⟨hp, one_pos, fun _ => le_rfl, fun _ => le_rfl, fun _ => by simpa using hq⟩

/-- P02 Proposition A.4 for Proposition 7.2, with the program as data. -/
theorem exists_sisCoins : ∃ᵈ s : MadeAfter, SisCoins s.oalg := by
  obtain ⟨s, runs⟩ := exists_trial
    (κ := SisIdx fun n m q βsq δ b P η ε => CombNumbers n (fun _ : Fin m => q) 1 √βsq ε δ b P η 1) (n := (·.n))
    (u := (·.m)) (a := fun k => (k.n, k.m, k.q, k.βsq, k.b, k.η, k.δ)) (ok := fun k x => TrialPair k.b x.1 x.2)
    (bd := fun k => sisBd k.m ⌊k.βsq⌋₊)
    (t := fun k => combTrial (q := fun _ : Fin k.m => k.q) 1 (sisText ⌊k.βsq⌋₊) k.δ k.b k.η 1 0) (fun _ _ => (·.ne))
    fun {Γ φ} hm ha hn =>
      have hn : PolyU Γ fun i => (φ i).n := .of_bd ha.fst hn
      have hβ : Poly Γ fun i => ⌊(φ i).βsq⌋₊ := ha.snd.snd.snd.fst.rat_natFloor
      have brisk := timed_combTrial (bd := fun i _ => sisBd (φ i).m ⌊(φ i).βsq⌋₊) (fun i => (φ i).holds)
        (fun i => (combText_sisText (bsq := ⌊(φ i).βsq⌋₊) _).runs) hn hm (.const 0) (by poly) (by poly) (by poly)
        (.const 1) (by poly) (by poly) (by poly) (timed_sisText hn.weaken (by poly) hβ.weaken .var (by poly))
      ⟨readable_sis hm hβ, brisk⟩
  refine ⟨s, inferInstance, inferInstance, fun n m q _ βsq δ b P η ε hp hq B s' pair => ?_⟩
  have : NeZero m := ⟨Nat.ne_zero_of_lt hp.one_le⟩
  exact runs ⟨n, m, q, βsq, δ, b, P, η, ε, hp.comb hq⟩ _ _ _ _ _ _ _ _ _ pair fun _ h𝒪 =>
    coinTrial_sisText (comb_floor (hp.comb hq)) (by rwa [SIS_eq_floor (sqrt_nonneg _), floor_sq hp.one_le_h] at h𝒪) pair

/-- P02 Proposition A.4 for Lemma 8.5, with the program as data. -/
theorem exists_unitCoins : ∃ᵈ s : MadeAfter, UnitCoins s.oalg := by
  obtain ⟨s, runs⟩ := exists_trial (κ := SisIdx fun n m q βsq δ b P η ε =>
      CombNumbers n (fun _ : Fin m => q) 1 √βsq ε (δ / (2 * m * ⌊√βsq⌋)) b P η 1) (n := (·.n))
    (u := (·.m)) (a := fun k => (k.n, k.m, k.q, k.βsq, k.b, k.η, k.δ)) (ok := fun k x => TrialPair k.b x.1 x.2)
    (bd := fun k => sisBd k.m ⌊k.βsq⌋₊) (t := fun k => combTrial (q := fun _ : Fin k.m => k.q) 1 (unitText ⌊k.βsq⌋₊)
      (k.δ / (2 * k.m * ⌊√k.βsq⌋)) k.b k.η 1 (k.n + 2)) (fun _ _ => (·.ne))
    fun {Γ φ} hm ha hn =>
      have hn : PolyU Γ fun i => (φ i).n := .of_bd ha.fst hn
      have hβ : Poly Γ fun i => ⌊(φ i).βsq⌋₊ := ha.snd.snd.snd.fst.rat_natFloor
      have one_le i := one_le_floor (φ i).holds.one_le_h
      ⟨readable_sis hm hβ, timed_combTrial (bd := fun i _ => sisBd (φ i).m ⌊(φ i).βsq⌋₊) (fun i => (φ i).holds)
        (fun i => (combText_unitText (one_le i) _).runs) hn hm (by poly)
        (.congr (a := fun i => unitDelta (φ i).m ⌊(φ i).βsq⌋₊ (φ i).δ) (by poly [unitDelta])
          fun _ => delta_eq.symm) (by poly) (by poly) (.const 1) (by poly) (by poly) (by poly)
        (timed_unitText hn.weaken hm.weaken (by poly) hβ.weaken .var (by poly) fun x => one_le x.1)⟩
  exact ⟨s, _, _, fun n m q _ _ βsq δ b P η ε hp hq B s' pair =>
    runs ⟨n, m, q, βsq, δ, b, P, η, ε, hp.comb hq⟩ _ _ _ _ _ _ _ _ _ pair fun _ h𝒪 =>
      coinTrial_unitText delta_eq (comb_floor (hp.comb hq))
        (by rwa [SIS_eq_floor (sqrt_nonneg _), floor_sq hp.one_le_h] at h𝒪) pair⟩

derive_inputs MsisIdx at RunsTrial named q_ne numbers drawable omitting B s in
/-- P02 Proposition A.4 for Proposition 10.10, with the program as data. -/
theorem exists_moduleCoins : ∃ᵈ s : MadeAfter, ModuleCoins s.oalg := by
  have pos (k : MsisIdx) : 0 < k.d := Nat.pos_of_mul_pos_left (two_pos.trans_le k.numbers.two_le)
  obtain ⟨s, runs⟩ := exists_trial (κ := MsisIdx) (n := fun k => 2 ^ k.a * k.d) (u := (·.m))
    (a := fun k => (2 ^ k.a, k.d, k.m, k.q, k.βsq, k.b, k.η, k.δ))
    (ok := fun k x => TrialPair k.b x.1 x.2 ∧ IsMod (xMatrix (2 ^ k.a) _) (latL x.1))
    (bd := fun k => msisBd (2 ^ k.a) k.m ⌊k.βsq⌋₊)
    (t := fun k x => withPrime k.q fun p => mtrialCoins (2 ^ k.a) k.d k.m p k.q ⌊k.βsq⌋₊ k.δ k.b k.η x)
    (fun _ _ => (·.1.ne))
    fun {Γ φ} hm ha hn =>
      have hN : PolyU Γ fun i => 2 ^ (φ i).a := .of_bd ha.fst (hn.of_le fun _ => Nat.le_mul_of_pos_right _ (pos _))
      have hd : PolyU Γ fun i => (φ i).d :=
        .of_bd ha.snd.fst (hn.of_le fun _ => Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
      have hβ : Poly Γ fun i => ⌊(φ i).βsq⌋₊ := by exact ha.snd.snd.snd.snd.fst.rat_natFloor
      ⟨readable_msis hN hm hβ, timed_withPrime hd hm (by poly) hN hβ (by poly) (by poly) (by poly)
        (msisBd.polyU hN hm hβ).bd (fun i => msis_floor (φ i).numbers) fun i => (φ i).drawable⟩
  refine ⟨s, inferInstance, inferInstance, fun a d m p q _ βsq δ b P η ε => ?_⟩
  intro n hn hq B s' pair mod
  refine runs input% B s' _ _ _ _ _ _ _ ⟨pair, mod⟩ fun _ h𝒪 => ?_
  rw [moduleSIS_eq_floor (sqrt_nonneg _), floor_sq hn.one_le_beta] at h𝒪
  exact ((msis_floor hn).coinTrial hq h𝒪 pair mod).imp fun _ trial => ⟨.step_bind trial.1, trial.2⟩

/-- The numbers of a trial from a combining procedure with at most `l` parts. -/
private structure CombIdx : Type where
  (n m l : ℕ)
  q : Fin m → ℕ
  r : Fin m → ℚ
  (h ε : ℝ)
  (δ b P η rs : ℚ)
  [q_ne : ∀ j, NeZero (q j)]
  numbers : CombNumbers n q r h ε δ b P η rs

attribute [instance] CombIdx.q_ne

/-- P02 Proposition A.4 for Proposition 11.5, with the program as data. -/
theorem exists_combiningCoins : ∃ᵈ s : MadeAfter, CombiningCoins s.oalg := by
  obtain ⟨s, runs⟩ := exists_trial (κ := CombIdx) (n := (·.n)) (u := fun k => k.m + k.l)
    (a := fun k => (k.n, k.m, k.l, k.q, k.r, k.b, k.η, k.δ, k.rs)) (ok := fun k x => TrialPair k.b x.1 x.2)
    (bd := (·.l)) (t := fun k => givenTrial (q := k.q) k.r k.δ k.b k.η k.rs k.l)
    (fun _ _ => (·.ne)) fun {Γ φ} hu ha hn =>
      have hm : PolyU Γ fun i => (φ i).m := .of_le ha.snd.fst hu fun _ => le_self_add
      have hl : PolyU Γ fun i => (φ i).l := .of_le ha.snd.snd.fst hu fun _ => le_add_self
      ⟨readable_move hm hl, timed_combTrial (bd := fun i _ => (φ i).l) (fun i => (φ i).numbers)
        (fun _ => combSteps_givenText.runs) (.of_bd ha.fst hn) hm (by poly) (by poly) (by poly) (by poly) (by poly)
          (by poly) (by poly) hl.bd.weaken
        (brisk_givenText hl.weaken .var)⟩
  refine ⟨s, inferInstance, inferInstance, fun n m l q _ r h ϱ ε δ b P η rs hp hϱ pos widths B s' pair => ?_⟩
  have numbers : CombNumbers n q r h ε δ b P η rs :=
    ⟨hp, pos, fun j => (widths j).2.1, fun j => (widths j).2.2, fun j => hϱ.trans (widths j).1⟩
  refine runs ⟨n, m, l, q, r, h, ε, δ, b, P, η, rs, numbers⟩ _ _ _ _ _ _ _ _ _ pair ?_
  rintro 𝒪 ⟨_, law, Tr, _, 𝒦, res, per, combining, rfl⟩
  exact combining.coinTrial combSteps_givenText numbers (fun a => idealLaw_iff.1 (law a)) pair

/-- Every combining procedure is given by parts: one part may be the whole run. -/
theorem CombiningLaw.exists_gives {n m : ℕ} {q : Fin m → ℕ} [∀ j, NeZero (q j)] {r : Fin m → ℚ} {h ϱ : ℝ} {rs δ : ℚ}
    {K : Input n q → PMF (Option (Fin m → ℤ))} (law : CombiningLaw r h ϱ rs δ K) :
    ∃ l 𝒪, GivesCombining (n := n) (q := q) r h ϱ rs δ l 𝒪 := by
  have ⟨_, _, 𝒦, res, _, combining, e⟩ := law
  have pos : (0 : ℝ) < rs := mod_cast combining.rs_pos
  have bounded (a) (o) (ho : o ∈ (K a).support) :
      ∀ c ∈ o, c ∈ Fintype.piFinset fun _ => Finset.Icc (-⌈h / rs⌉) ⌈h / rs⌉ := by
    intro c hc
    obtain ⟨τ, hτ, rfl⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ ho :)
    refine Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 (abs_le.1 (Int.cast_le (R := ℝ).1 ?_))
    have entry : |(c j * r j : ℝ)| ≤ h := by
      simpa only [hat, castPoint_apply, eq_ratCast, Rat.cast_mul, Rat.cast_intCast, norm_eq_abs] using
        (PiLp.norm_apply_le (hat r c) j).trans (combining.sound a τ hτ c hc).2.1
    have le : (rs : ℝ) ≤ r j := mod_cast combining.rs_le j
    rw [abs_mul, abs_of_pos (pos.trans_le le)] at entry
    refine le_trans ?_ (Int.le_ceil _)
    rw [le_div_iff₀ pos, Int.cast_abs]
    exact le_trans (by gcongr) entry
  let l := (Fintype.piFinset fun _ : Fin m => Finset.Icc (-⌈h / rs⌉) ⌈h / rs⌉).sup leafCount + 3
  let 𝒪 : RandomFunction (Stage n q) fun _ => Move m := fun x => (K x.1).map fun o => some (.inl o)
  have read : 𝒪.clip (fun _ => l) = 𝒪 := funext fun x => by
    rw [RandomFunction.clip, PMF.map_comp]
    refine PMF.map_congr_support fun o ho => clip_eq_some.2 ⟨rfl, ?_⟩
    rcases o with _ | c
    · exact Nat.le_add_left ..
    · have := Finset.le_sup (f := leafCount) (bounded _ _ ho c rfl)
      change 1 + (2 + leafCount c) ≤ _
      omega
  refine ⟨l, 𝒪, K, fun a => (idealLaw_iff (𝒪 := 𝒪.clip fun _ => l)).2 fun f => ?_, law⟩
  rw [read, givenText, wp_bind, List.range_succ_eq_map, wp_forEachUntil_cons (Laws.good ..), zero_add, nextPart,
    wp_bind, dist_consult, PMF.tsum_map_mul]
  rfl

/-! ## After Proposition 11.5 -/

/-- A value that suffices for the constant of the claim after Proposition 11.5. -/
@[expose] def cComb : ℕ := 80

/-- A combining procedure that is given by its parts, in dimension `k + 1`, and the numbers. -/
private structure Procedure : Type where
  (k m l : ℕ)
  q : Fin m → ℕ
  r : Fin m → ℚ
  (h ε : ℝ)
  (δ b P η rs : ℚ)
  [q_ne : ∀ j, NeZero (q j)]
  𝒪 : RandomFunction (Stage (k + 1) q) fun _ => Move m
  numbers : CombNumbers (k + 1) q r h ε δ b P η rs
  solved : ∀ a, (givenText l a).Sure (orcAns (k + 1) (𝒪.clip fun _ => l)) (a.Solved r)

attribute [instance] Procedure.q_ne

namespace Procedure

/-- Any bits; the answers that the oracle gives. -/
private def ans (p : Procedure) : AllowedAnswers (Ask (Stage (p.k + 1) p.q) fun _ => Move p.m) :=
  AllowedAnswers.add (S := coinSig) (S' := askSig ..) ⊤ fun x o => p.𝒪.clip (fun _ => p.l) x o ≠ 0

private theorem lawful (p : Procedure) {γ : Type} (t : Alg _ γ) : Lawful (fun _ => p.l) p.ans t p.𝒪.spec
  | .inl _, _, _, _ => trivial
  | .inr _, _, _, ⟨_, ⟨_, rfl, rfl⟩, possible⟩ => possible

/-- The numbers that are given. -/
private abbrev data (p : Procedure) := (p.k + 1, p.m, p.l, p.q, p.r, p.b, p.P, p.η, p.δ, p.rs)

/-- The parameter `2 K` of the trials. -/
private abbrev bound (p : Procedure) : ℚ := 2 * trialK 1 (p.k + 1) p.m p.δ p.b p.η p.rs

/-- The trials. -/
private noncomputable abbrev trial (p : Procedure) := givenTrial (n := p.k + 1) (q := p.q) p.r p.δ p.b p.η p.rs p.l

/-- The numbers in the bounds for the time are computed from the data. -/
private theorem poly_bounds {Γ : Ctx} {p : Γ.ι → Procedure} (ha : Poly Γ fun i => (p i).data) :
    Poly Γ (fun i => (p i).m + (p i).l + ⌈1 / (p i).δ⌉₊) ∧ Poly Γ fun i => ⌈(p i).b * (p i).P * (p i).η⌉₊ := by
  dsimp only [data] at ha
  have last : Poly Γ fun i => ((p i).b, (p i).P, (p i).η, (p i).δ, (p i).rs) := ha.snd.snd.snd.snd.snd
  exact ⟨by poly, by poly⟩

/-- The parameters of the trials are recorded, and `t` is run with them and the trials. -/
private theorem fastOn {Γ : Ctx} {p : Γ.ι → Procedure} {u : Γ.ι → ℕ} {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {line}
    {t : ∀ i, ℚ → ℚ → Alg (Ask (Stage ((p i).k + 1) (p i).q) fun _ => Move (p i).m) (γ i)} (hu : PolyU Γ u)
    (le : ∀ i, (p i).m + (p i).l + ⌈1 / (p i).δ⌉₊ ≤ u i) (ha : Poly Γ fun i => (p i).data)
    (hn : PolyU Γ fun i => (p i).k + 1)
    (ht : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι}, Δ.Le Γ φ →
      TrialsGiven Δ (fun j => (p (φ j)).k + 1) (fun j => (p (φ j)).ε) (fun j => (p (φ j)).b) (fun j => (p (φ j)).P)
        (fun j => 0.4 * (p (φ j)).δ) (fun j => (p (φ j)).bound) (fun j => (p (φ j)).η) →
      TimedTrial Δ (fun j => (p (φ j)).ans) (fun j => (p (φ j)).b) (fun j x => TrialPair (p (φ j)).b x.1 x.2)
        (fun j => (p (φ j)).trial) →
      Brisk Δ (fun j => (p (φ j)).ans) fun j => t (φ j) (0.4 * (p (φ j)).δ) (p (φ j)).bound) :
    FastOn Γ (fun i _ => (p i).l) (fun i => (p i).ans) fun i =>
      (Alg.step line (0.4 * (p i).δ, (p i).bound)).bind fun y => t i y.1 y.2 := by
  dsimp only [data] at ha
  have last : Poly Γ fun i => ((p i).η, (p i).δ, (p i).rs) := by poly
  have hm : PolyU Γ fun i => (p i).m := .of_le (by poly) hu fun i => le_trans (by omega) (le i)
  have hl : PolyU Γ fun i => (p i).l := .of_le (by poly) hu fun i => le_trans (by omega) (le i)
  have hK : PolyU Γ fun i => trialK 1 ((p i).k + 1) (p i).m (p i).δ (p i).b (p i).η (p i).rs := by poly
  have bd_K : PBd Γ fun i => ⌈(p i).bound⌉₊ :=
    ((PBd.const 2).mul hK.bd).of_le fun _ => Nat.ceil_le.2 (by simp [bound])
  have trial := timed_combTrial (bd := fun i _ => (p i).l) (fun i => (p i).numbers)
    (fun _ => combSteps_givenText.runs) hn hm (by poly) (by poly)
    (by poly) (by poly) (by poly) (by poly) (by poly) hl.bd.weaken (brisk_givenText hl.weaken .var)
  have short i : ∀ x o, (p i).ans x o → askAns (fun _ => (p i).l) x o
    | .inl _, _, _ => trivial
    | .inr x, o, possible => idealAns_of_orcAns (n := 0) (.inr x) o possible
  refine ⟨.step_share (by poly [bound]) fun record => ht Ctx.Le.refl.ext ?_ ?_,
    (readable_move hm hl).mono fun _ _ _ => trivial,
    fun _ _ _ _ => trivial⟩
  · exact ⟨⟨hn.weaken, by poly, by poly, by poly, fun _ => (p _).numbers.le_eta,
      fun _ => (p _).numbers.trialParams_trialK le_rfl⟩, record.fst, record.snd, bd_K.weaken,
      (bd_inv_kappa (fun i => mod_cast (p i).numbers.delta_pos) (hu.bd.of_le fun i => le_add_self.trans (le i))).weaken⟩
  · exact ⟨fun _ _ => (p _).numbers.sure_combTrial (p _).solved, fun _ _ => Scheme.event_text,
      (trial.mono fun x => short x.1).le Ctx.Le.refl.ext.under⟩

end Procedure

/-- The claim after Proposition 11.5: Theorems 6.6 and 8.3 with the trials of Proposition A.4. -/
theorem exists_fromCombining : ∃ᵈ (s₁ : MadeAfter) (s₂ : MadeAfter), FromCombining cComb s₁.oalg s₂.oalg := by
  obtain ⟨hu, hx⟩ :=
    poly_told (ι := Σ p : Procedure, {B : RatMatrix (p.k + 1) (p.k + 1) // Common.HasIndependentColumns B})
    (u := fun i => i.1.m + i.1.l + ⌈1 / i.1.δ⌉₊) (x := fun i => (i.1.data, i.2.1))
  obtain ⟨s₁, carries₁⟩ := (Procedure.fastOn (Γ := told ..) (p := (·.1))
    (t := fun i κ K => minimaText i.1.b i.1.P κ K i.1.η i.1.trial i.2.1) hu (fun _ => le_rfl) hx.fst
      hx.snd.enum_of_matrix.un fun φ given trial =>
      given.brisk_minimaText (hx.snd.le φ) (fun _ => Subtype.prop _) trial).exists_untold true (fun _ _ _ _ => rfl)
      (of_input fun h => (Procedure.poly_bounds h.fst).1)
  obtain ⟨hu, hx⟩ :=
    poly_told (ι := Σ p : Procedure, {x : RatMatrix p.k p.k × QVec p.k // Common.HasIndependentColumns x.1})
    (u := fun i => i.1.m + i.1.l + ⌈1 / i.1.δ⌉₊ + ⌈i.1.b * i.1.P * i.1.η⌉₊) (x := fun i => (i.1.data, i.2.1))
  obtain ⟨s₂, carries₂⟩ := (Procedure.fastOn (Γ := told ..) (p := (·.1))
    (t := fun i κ K => closestText i.1.b i.1.P κ K i.1.η i.1.trial i.2.1) hu (fun _ => le_self_add) hx.fst
      hx.snd.fst.enum_of_matrix.un.un_succ fun {_ ψ} φ given trial => by
      exact given.brisk_closestText (hx.snd.le φ) (fun j => (ψ j).2.2) ((hu.bd.of_le fun _ => le_add_self).le φ :)
        trial).exists_untold true (fun _ _ _ _ => rfl)
      (of_input fun h => (Procedure.poly_bounds h.fst).elim .nat_add)
  refine ⟨s₁, s₂, s₁.untold, inferInstance, inferInstance, fun k m l q _ r h ϱ ε δ b P η rs 𝒪 => ?_⟩
  rintro n u a ⟨_, law, Tr, _, 𝒦, res, per, combining, rfl⟩ le_ϱ hp b_le P_le
  have one_le := combining.one_le_h
  have dist a := idealLaw_iff.1 (law a)
  have numbers : CombNumbers n q r h ε δ b P η rs := by
    refine ⟨hp, combining.rs_pos, combining.rs_le, combining.r_le, fun j => ?_⟩
    calc _ ≤ 2 * (2 * h) * √(n * logb 2 n) := two_mul_mul_sqrt_le hp.two_le (by positivity) b_le
      _ ≤ cComb * h * √(n * logb 2 n) := by
        gcongr ?_ * _
        norm_num [cComb]
        linarith
      _ ≤ _ := le_ϱ.trans (combining.le_mul j)
  let p : Procedure := ⟨k, m, l, q, r, h, ε, δ, b, P, η, rs, 𝒪, numbers, combining.sure_solved combSteps_givenText dist⟩
  have trials (x : (trialSig n).Query) (pair : TrialPair b x.1 x.2) :=
    (combining.coinTrial combSteps_givenText numbers dist pair).exists_law (numbers.le_trialK pair)
  have factor : 20 * b * P ≤ cComb * h * √n :=
    calc (20 * b * P : ℝ) ≤ 20 * (2 * h * √n) * 2 := by gcongr; exact_mod_cast P_le
      _ = _ := by norm_num [cComb]; ring
  have all {γ : Type} {t : Alg _ γ} : t.Asks p.ans (Sum.elim ⊤ ⊤) := by rintro (_ | _) _ <;> trivial
  refine ⟨fun B hB => ⟨(carries₁ ⟨p, B, hB⟩).executes (p.lawful _), ?_⟩,
    fun x hx => (carries₂ ⟨p, x, hx⟩).executes (p.lawful _), s₂.untold, fun x hx => ?_⟩
  · refine (carries₁ ⟨p, B, hB⟩).runs _ _ _ _ (p.lawful _) all (by simp) fun _ below => below.le_pr (by simp) ?_
    rw [sub_sub_cancel]
    have spec := (fromTrials_spec numbers.trialParams hp.le_eta (indep_cols.2 hB)).toFn (diff := True) hB
    refine le_trans (prob_mono fun _ _ => mt (.imp fun v => .imp_right fun hv => (hv.mono ?_).filtered))
      (spec.prob_subst hp.eta_le trials)
    have nonneg : (0 : ℝ) ≤ b * P := mul_nonneg (zero_le_one.trans hp.one_le_b) (zero_le_one.trans hp.one_le_P)
    linarith
  · refine (carries₂ ⟨p, x, hx⟩).runs _ _ _ _ (p.lawful _) all (by simp) fun _ below => below.le_pr (by simp) ?_
    rw [sub_sub_cancel]
    exact le_trans (prob_mono fun _ _ => mt (.imp fun v => .imp_right
      ((sub_CVP (mul_le_mul_of_nonneg_right factor (etaZ_pos hp.eps_pos).le) x hx).2 v)))
      ((cvp_spec hp.le_eta numbers.trialParams hx).prob_subst hp.eta_le trials)

end QL.P02
