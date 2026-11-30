/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.PartThree.Main
public import QL.P02.PartThree.Prime
import QL.Text.Alg.Runs.History
import QL.P02.QKit
import QL.P02.LweGap
import QL.Num.Logs.Basic

/-! # Paper 2, Corollary 18.2

The hypothesis `kit.Fits 𝒢` says that the kit describes the set of gates `𝒢`.
`Rounding.Fast` says that the choices of Appendix B.2 are allowed and are computed in polynomial time. -/

public section

namespace QL.P02

open Alg Common End Real
open scoped ENNReal

/-- The number of binary digits that the distinguisher reads. -/
@[expose] def gapDigits (m : ℕ) (γ : ℚ) : ℕ := Nat.clog 2 ⌈200 * m / gapAlpha m γ⌉₊

/-- The hypotheses on the numbers. -/
structure GapOk (n m : ℕ) (γ : ℚ) : Prop where
  two_le : 2 ≤ n
  le_m : max n 50 ≤ m
  γ_mem : 1 ≤ γ ∧ γ ≤ 1.1 ^ m
  small : (7 * γ * m ^ (3 / 2 : ℝ)) ^ (n / m : ℝ) ≤ 0.2 * √m

/-- The numbers of the distinguisher of Lemma 23.3. -/
abbrev gapLwe (n m q : ℕ) [NeZero q] (γ : ℚ) : Lwe := ⟨false, n, m, q, gapDigits m γ, gapAlpha m γ, 1 / 4⟩

theorem gapFailure_mem {n : ℕ} (hn : 2 ≤ n) : 0 < gapFailure n ∧ gapFailure n < 1 := by logs [gapFailure]

/-! ## The numbers -/

section
variable {n m q : ℕ} {γ : ℚ}

namespace GapOk

variable (h : GapOk n m γ)
include h

@[sign] theorem m_ge : 50 ≤ m := (le_max_right ..).trans h.le_m

private theorem γ_le : (γ : ℝ) ≤ 1.1 ^ m := ((Rat.cast_le (K := ℝ)).2 h.γ_mem.2).trans_eq (by norm_num)

theorem n_le : n ≤ m := (le_max_left ..).trans h.le_m

section
variable {α : ℚ} (window : 0.99 / (1.5 * γ * √m) ≤ α ∧ α ≤ 1 / (1.5 * γ * √m))
include window

theorem mem_of_window : 0 < α ∧ α < 1 := by logs [h.γ_mem.1]

/-- `α q ≥ 2 √n`, by way of `2.3 m`. -/
theorem rate_of_window (hq : GapPrime m γ q) : 2 * √n ≤ α * q :=
  calc 2 * √n ≤ 2.3 * m := by logs [h.n_le]
    _ ≤ α * q := by logs [h.γ_mem.1, hq.lower]

theorem numbers_of_window (hq : GapPrime m γ q) [NeZero q] (p : ℕ) : Lwe.Numbers ⟨false, n, m, q, p, α, 1 / 4⟩ n :=
  ⟨h.two_le, le_rfl, h.m_ge.trans' (by norm_num), hq.prime.two_le, h.mem_of_window window, by norm_num,
    h.rate_of_window window hq⟩

end

theorem α_mem : 0 < gapAlpha m γ ∧ gapAlpha m γ < 1 := h.mem_of_window (gapAlpha_mem h.m_ge h.γ_mem.1)

theorem numbers (hq : GapPrime m γ q) [NeZero q] : (gapLwe n m q γ).Numbers n :=
  h.numbers_of_window (gapAlpha_mem h.m_ge h.γ_mem.1) hq _

/-- The hypotheses of Lemma 23.3 hold. -/
theorem gapNumbers (hq : GapPrime m γ q) : GapNumbers n m q γ (gapAlpha m γ) where
  prime := hq.prime
  n_pos := one_le_two.trans h.two_le
  le_m := h.le_m
  small := (rpow_le_rpow q.cast_nonneg hq.upper (by positivity)).trans h.small
  big := by logs [h.γ_mem.1, hq.lower]
  γ_mem := h.γ_mem
  α_pos := mod_cast h.α_mem.1
  α_le := (gapAlpha_mem h.m_ge h.γ_mem.1).2

private theorem inv_α_le : 1 / gapAlpha m γ ≤ 2 * γ * √m := by
  logs [h.γ_mem.1, (gapAlpha_mem h.m_ge h.γ_mem.1).1]

/-- `lg q = O(m)`, as `γ ≤ 1.1^m`. -/
private theorem le_two_pow (hq : GapPrime m γ q) : q ≤ 2 ^ m :=
  have real : (q : ℝ) ≤ 2 ^ m :=
    calc (q : ℝ) ≤ 7 * γ * m ^ (3 / 2 : ℝ) := hq.upper
      _ ≤ 7 * 1.1 ^ m * m ^ (3 / 2 : ℝ) := by grw [h.γ_le]
      _ ≤ 2 ^ m := by logs [log m ≤ m / 10]
  mod_cast real

/-- `lg (m/α) = O(m)`: the distinguisher reads `O(m)` binary digits. -/
private theorem gapDigits_le : gapDigits m γ ≤ m :=
  have real : 200 * m / gapAlpha m γ ≤ (2 : ℝ) ^ m :=
    calc (200 * m / gapAlpha m γ : ℝ) = 200 * m * (1 / gapAlpha m γ) := by ring
      _ ≤ 200 * m * (2 * γ * √m) := by gcongr; exact h.inv_α_le
      _ ≤ 200 * m * (2 * 1.1 ^ m * √m) := by grw [h.γ_le]
      _ ≤ 2 ^ m := by logs [log m ≤ m / 10]
  Nat.clog_le_of_le_pow (Nat.ceil_le.2 (mod_cast real))

/-- `ln (2/α) = O(m)`. -/
private theorem log_div_α_le : log (2 / gapAlpha m γ) ≤ 2 * m := by logs [h.γ_mem, h.α_mem.1, h.inv_α_le]

/-- `ln (1/ε) = O(log m)`. -/
private theorem logb_base_le (hq : GapPrime m γ q) [NeZero q] : logb 2 ((gapLwe n m q γ).base n) ≤ 3 ^ 2 * log m := by
  have base_le : (gapLwe n m q γ).base n ≤ m ^ 4 := by
    logs [Lwe.base, h.n_le, h.log_div_α_le, (h.numbers hq).le_log_div]
  logs [(h.numbers hq).base_bounds.1]

/-- The approximation factor. -/
theorem factor (hq : GapPrime m γ q) [NeZero q] :
    constC * n * √(logb 2 ((gapLwe n m q γ).base n)) / gapAlpha m γ ≤ (10 ^ 6 : ℕ) * n * √(m * log m) * γ := by
  calc _ = constC * n * √(logb 2 ((gapLwe n m q γ).base n)) * (1 / gapAlpha m γ) := by ring
    _ ≤ constC * n * √(3 ^ 2 * log m) * (2 * γ * √m) := by
        have α_pos := h.α_mem.1
        grw [h.logb_base_le hq, h.inv_α_le]
    _ ≤ _ := by logs [constC, h.γ_mem.1, 1 ≤ log m]

end GapOk

end

/-! ## Sizes -/

variable {Γ : Ctx} {n m q a o : Γ.ι → ℕ} {γ : Γ.ι → ℚ}

derive_poly gapAlpha given unary m

private theorem polyU_gapDigits (hm : PolyU Γ m) (hγ : Poly Γ γ) (ok : ∀ i, GapOk (n i) (m i) (γ i)) :
    PolyU Γ fun i => gapDigits (m i) (γ i) :=
  .of_le (PolyU.toPoly ((Poly.const 2).un_clog (by poly))) hm fun i => (ok i).gapDigits_le

/-- For given `n` and `q`, the instances of Lemma 23.3 have polynomial size. -/
private theorem pbd_instances [∀ i, NeZero (q i)] (hn : PolyU Γ n) (hm : PolyU Γ m) (hq : Poly Γ q) (hγ : Poly Γ γ)
    (ok : ∀ i, GapOk (n i) (m i) (γ i)) : ∃ b, PBd Γ b ∧ ∀ i (y : Query (n i) (m i) (q i) (gapDigits (m i) (γ i))),
      leafCount (gapBasis (γ i) y, 0.98 / γ i) ≤ b i := by
  have hp := polyU_gapDigits hm hγ ok
  have inst : Poly (Γ.all fun i => Query (n i) (m i) (q i) (gapDigits (m i) (γ i))) fun x =>
      (gapBasis (γ x.1) x.2.1, 0.98 / γ x.1) := by poly [poly_gapBasis]
  have queries : Small Γ (fun i => Query (n i) (m i) (q i) (gapDigits (m i) (γ i))) fun _ _ => True :=
    (Small.prod (.matrix (.fin hm) (.fin hn) (.zmod hq)) (.pi (.fin hm) (.zmod (by poly)))).mono
      fun _ _ _ => ⟨fun _ _ => trivial, fun _ => trivial⟩
  obtain ⟨b, hb, le⟩ := inst.leafCount.of_ext queries
  exact ⟨b, hb, fun i y => le i y trivial⟩

/-- The instances that occur have size at most `φ(m + b₀)`, for the polynomial `φ` of degree `f`. -/
@[expose] def GapSize (f : ℕ) : Prop := ∀ n m q : ℕ, ∀ γ : ℚ, GapOk n m γ → GapPrime m γ q →
  ∀ y : Query n m q (gapDigits m γ), (bitsOf (gapBasis γ y, 0.98 / γ)).length ≤ (m + (bitsOf γ).length + 2) ^ f

theorem exists_gap_size : ∃ᵈ f : ℕ, GapSize f := by
  let Δ : Ctx := .of (UnaryNumber × ℚ)
  let withRank := Δ.ext (fun _ => UnaryNumber) fun i n => GapOk n.n i.1.n i.2
  let withPrime := withRank.ext (fun _ => ℕ) fun x => GapPrime x.1.1.n x.1.2
  have hm : PolyU Δ fun i => i.1.n := Poly.self.fst
  have hγ : Poly Δ fun i => i.2 := Poly.self.snd
  have ranks : Small Δ (fun _ => UnaryNumber) fun i n => GapOk n.n i.1.n i.2 :=
    .of_le (hm.bd.add (.const 1)) fun _ _ ok => (BinaryTree.size_ofUnary _).trans_le (Nat.succ_le_succ ok.n_le)
  have primes : Small withRank (fun _ => ℕ) fun x => GapPrime x.1.1.n x.1.2 :=
    (Small.nat_le_two_pow hm.bd.weaken).mono fun x _ prime => x.2.2.le_two_pow prime
  have (x : withPrime.ι) : NeZero x.2.1 := ⟨x.2.2.prime.ne_zero⟩
  obtain ⟨_, forPrime, le_forPrime⟩ :=
    pbd_instances (Γ := withPrime) Poly.var.weaken hm.weaken⁺ .var hγ.weaken⁺ (·.1.2.2)
  obtain ⟨_, forRank, le_forRank⟩ := forPrime.of_ext primes
  obtain ⟨b, forAll, le_forAll⟩ := forRank.of_ext ranks
  obtain ⟨d, -, hd⟩ := ((PBd.const 2).mul forAll).exists_le_base 0
  refine ⟨d, fun n m q γ ok hq y => ?_⟩
  have leafCount_le : leafCount (gapBasis γ y, 0.98 / γ) ≤ b (⟨m⟩, γ) :=
    ((le_forPrime ⟨⟨(⟨m⟩, γ), ⟨n⟩, ok⟩, q, hq⟩ y).trans (le_forRank ..)).trans (le_forAll ..)
  have γ_le : (enc γ).size ≤ (bitsOf γ).length := leafCount_le_length_bitsOf γ
  have γ_pos := (enc γ).size_pos
  have input_lt : (BinaryTree.ofUnary m ⫶ enc γ).size < 2 ^ 0 * (m + (bitsOf γ).length + 2) := by
    rw [BinaryTree.size_cons, BinaryTree.size_ofUnary]
    omega
  calc (bitsOf (gapBasis γ y, 0.98 / γ)).length ≤ 2 * b (⟨m⟩, γ) := by
        have := length_bitsOf (gapBasis γ y, 0.98 / γ)
        omega
    _ ≤ _ := hd (⟨m⟩, γ) _ (by omega) input_lt

/-! ## The algorithm -/

/-- The distinguisher of Lemma 23.3 with the bases `gapBasis`; `n`, `m`, `q`, `γ` and the number of digits are formed
once, outside the circuit. -/
private theorem exists_gapBasis_unit [HMode] [Phase] [∀ i, NeZero (q i)] {p : Γ.ι → ℕ} (hΓ : (QCtx.of Γ).Ok)
    (ha : PolyU Γ a) (ho : PolyU Γ o) (hn : PolyU Γ n) (hm : PolyU Γ m) (hq : Poly Γ q) (hp : PolyU Γ p)
    (hγ : Poly Γ γ) : ∃ (a' : Γ.ι → ℕ) (T : ∀ i, HUnit (a' i) 1), Once.Classical Γ a o T ∧
      (∀ i, Builds (a i) (o i) (testOf fun a (y : Query (n i) (m i) (q i) (p i)) =>
        runTest a (gapBasis (γ i) y, 0.98 / γ i)) (T i)) ∧
      ∀ i wf (β : HBox (a i) (o i)) (α : ℝ), GapNumbers (n i) (m i) (q i) (γ i) α → 200 * m i / α ≤ 2 ^ p i →
        GapBases (γ i) (fun y : Query (n i) (m i) (q i) (p i) => gapBasis (γ i) y) →
        SolvesGap (γ i) (fun y : Query (n i) (m i) (q i) (p i) => gapBasis (γ i) y) (β.test _) →
        IsDist (((T i).box wf β).test (Query (n i) (m i) (q i) (p i))) α (1 / 4) := by
  let v i := (UnaryNumber.mk (n i), UnaryNumber.mk (m i), UnaryNumber.mk (p i), q i, γ i)
  have numbers : Poly Γ v := hn.mk (hm.mk (hp.mk (hq.mk hγ)))
  let Δ := Γ.ext _ fun i x => x = v i
  have known : Poly Δ fun x => v x.1 := Poly.var.congr fun x => x.2.2
  have rest := known.snd.snd
  obtain ⟨a', T, once, builds, spec⟩ := exists_gap_unit (Γ := Δ) (hΓ.extPar ..) ha.weaken ho.weaken known.fst
    known.snd.fst rest.snd.fst rest.fst rest.snd.snd (b := fun x => gapBasis (γ x.1))
    (poly_gapBasis known.fst.weaken known.snd.fst.weaken rest.snd.fst.weaken rest.fst.weaken rest.snd.snd.weaken .var)
  have first : Γ.Le Δ fun i => ⟨i, v i, rfl⟩ := Ctx.Le.refl.cut (P := fun i x => x = v i) numbers fun _ => rfl
  exact ⟨_, _, once.le first, fun i => builds ⟨i, _, rfl⟩, fun i => spec ⟨i, _, rfl⟩⟩

/-- The output is not as Corollary 18.2 says. -/
abbrev GapWrong {n : ℕ} (m : ℕ) (γ : ℚ) (B : RatMatrix n n) (o : Option (Fin n → QVec n)) : Prop :=
  ¬∃ y ∈ o, (MinimaFiltration n ((10 ^ 6 : ℕ) * n * √(m * log m) * γ)).IsSolution B y

section
variable [HMode] [Phase] [Among] [Turns] [Turns.Built] {B : ∀ i, RatMatrix (n i) (n i)}
  (hΓ : (QCtx.of Γ).Ok) (hm : PolyU Γ m)
  (hγ : Poly Γ γ) (hB : Poly Γ B) (ha : PolyU Γ a) (ho : PolyU Γ o) (ok : ∀ i, GapOk (n i) (m i) (γ i))
  (basis : ∀ i, Common.HasIndependentColumns (B i))
include hΓ hm hγ hB ha ho ok basis

/-- Theorem C is applied, with `k = n` and `ε₁ = 4^(-n) / (9 n⁴)`, to the distinguisher of Lemma 23.3. -/
private theorem realized_gapPrime [Rounding] [Rounding.Fast] (hq : Poly Γ q) (prime : ∀ i, GapPrime (m i) (γ i) (q i)) :
    Realized Γ a o (fun i _ _ 𝓢 s => ∃ _ : NeZero (q i), (((gapInput (n i) (m i) (q i) (γ i)).forTest (n i)
      (gapFailure (n i))).subP (scalesOn (B i))).afterChain [23, 3, 0] 1 (testOf fun a (y : Query (n i) (m i) (q i)
        (gapInput (n i) (m i) (q i) (γ i)).p) => runTest a (gapBasis (γ i) y, 0.98 / γ i)) 𝓢 s)
      fun i β μ => SolvesGap (γ i) (fun y : Query (n i) (m i) (q i) (gapDigits (m i) (γ i)) => gapBasis (γ i) y)
        (β.test _) → μ.prob {o | GapWrong (m i) (γ i) (B i) o} ≤ 4⁻¹ ^ n i := by
  have (i : Γ.ι) : NeZero (q i) := ⟨(prime i).prime.ne_zero⟩
  have hn := hB.un_dim
  have hp := polyU_gapDigits hm hγ ok
  have ratio : PBd Γ fun i => (gapLwe (n i) (m i) (q i) (γ i)).ratio :=
    ((PBd.const 4).mul hm.bd).of_le fun i => Nat.ceil_le.2 (by push_cast; linarith)
  have hI : LweCtx Γ n fun i => gapLwe (n i) (m i) (q i) (γ i) :=
    ⟨hn, by poly, hn.bd, hp.bd, ratio, fun i => (ok i).numbers (prime i)⟩
  obtain ⟨a', T, hT, builds, law⟩ := exists_gapBasis_unit hΓ ha ho hn hm hq hp hγ
  have error : Poly Γ fun i => gapFailure (n i) := by poly [gapFailure]
  refine (Realized.viaTest hT builds [23, 3, 0]
    (A := fun i => (gapLwe (n i) (m i) (q i) (γ i)).subP (gapFailure (n i)) (scalesOn (B i)))
    (I := fun i => (gapLwe (n i) (m i) (q i) (γ i)).In) (G := fun i T μ =>
    (gapLwe (n i) (m i) (q i) (γ i)).Distinguishes T → ∀ good : _ → Prop,
      (∀ v, SpansAll (gapLwe (n i) (m i) (q i) (γ i)) constC (B i) v → good v) →
        μ.prob {o | ¬∃ v ∈ o, good v} ≤ 9 * n i ^ 4 * (3 / 4 * gapFailure (n i))) fun _ ins => by
      exact .share hI.hI.weaken fun numbers => LweCtx.realized_spans { hI.weaken.weaken with hI := numbers }
        error.weaken.weaken (fun i => gapFailure_mem (ok i.1.1).two_le) ((hΓ.extPar ..).extPar ..) ins.weaken
        (.const (UnaryNumber.mk 1)) (.const false) hB.weaken.weaken (basis ·.1.1)).imp fun _ does =>
    (does.text fun i _ _ _ printed => ⟨this i, printed⟩).imp fun i β μ spans solves => ?_
  have digits : 200 * m i / gapAlpha (m i) (γ i) ≤ 2 ^ gapDigits (m i) (γ i) :=
    ceilLog_le_iff.1 (ceilLog_eq _).le
  have dist := law i (hT.wf i) β _ ((ok i).gapNumbers (prime i)) (mod_cast digits)
    (gapBases_gapBasis (one_pos.trans_le (ok i).γ_mem.1)) solves
  refine (spans (le_trans (by simp) dist) _ fun v all => minima_mono all.2.2.2 ((ok i).factor (prime i))).trans ?_
  logs [gapFailure, (ok i).two_le]

/-- The algorithm of Corollary 18.2. -/
theorem realized_gap [Rounding] [Rounding.Fast] :
    Realized Γ a o (fun i => gapP (m i) (γ i) (B i)) fun i β μ =>
      (∀ q, GapPrime (m i) (γ i) q →
        SolvesGap (γ i) (fun y : Query (n i) (m i) q (gapDigits (m i) (γ i)) => gapBasis (γ i) y) (β.test _)) →
        μ.prob {o | GapWrong (m i) (γ i) (B i) o} ≤ 3 / 4 * 2⁻¹ ^ n i := by
  have sure i ans : (pickPrime (n i) (m i) (γ i)).Sure ans fun v => ∀ q ∈ v, GapPrime (m i) (γ i) q :=
    sure_pickPrime ((ok i).m_ge.trans' (by norm_num)) (ok i).γ_mem.1
  have forPrime := realized_gapPrime (Γ := Γ.ext (fun _ => ℕ) fun i => GapPrime (m i) (γ i)) (hΓ.extPar _ _)
    hm.weaken hγ.weaken hB.weaken ha.weaken ho.weaken (fun _ => ok _) (fun _ => basis _) .var fun x => x.2.2
  let S i : Interface := ⟨ℕ, fun _ => Option (Fin (n i) → QVec (n i))⟩
  let L i (β : HBox (a i) (o i)) : ∀ x, PMF ((coinSig ⊞ S i).Answer x) → Prop :=
    Sum.rec (fun j (ν : PMF (Fin j → Bool)) => ν = .uniformOfFintype _) fun q ν => SolvesGap (γ i)
      (fun y : Query (n i) (m i) q (gapDigits (m i) (γ i)) => gapBasis (γ i) y) (β.test _) →
        ν.prob {o | GapWrong (m i) (γ i) (B i) o} ≤ 4⁻¹ ^ n i
  let u i : Alg (coinSig ⊞ S i) _ :=
    (pickPrime (n i) (m i) (γ i)).inl.bind (·.elim (.pure none) fun q => (ask (S := S i) q).inr)
  have asks i : (u i).Asks ⊤ (Sum.elim ⊤ (GapPrime (m i) (γ i))) := .bind (.inl fun _ _ => trivial) fun
    | none, _ => .pure
    | some q, out => .ask (S := coinSig ⊞ S i) (sure i _ _ (out_inl.1 out) q rfl)
  have timed {ans} (short : ShortAns Γ ans) : Brisk Γ ans u :=
    .bind ((brisk_pickPrime hB.un_dim hm hγ).mono fun _ _ _ _ => trivial).inl
      (.option_elim .var (.pure .none) ((short.le Ctx.Le.refl.ext⁺).askRight (by exact Poly.var)))
  refine (HDoes.AnswerUncounted.calling (L := L) (.add ⟨_, .coins fun _ => HJob.once_ofJob _⟩ forPrime) asks
    (fun _ => timed) fun _ => Sum.rec (fun _ _ => false) fun _ => none).imp fun _ served => served.imp ?_
  rintro i β μ ⟨O, good, dist⟩ solves
  have fair : Laws.one O = Laws.fair.add (.one fun q => O (.inr q)) := funext fun
    | .inl j => congrArg singleton (good (.inl j) trivial)
    | .inr _ => rfl
  have sum_le : (4⁻¹ : ℝ) ^ n i + 4⁻¹ ^ n i ≤ 3 / 4 * 2⁻¹ ^ n i := by logs [(ok i).two_le]
  refine (fair ▸ dist).below.pr_le (by positivity) (le_trans (wp_inl _).le (le_trans (wp_le_prob
    (hE := upper_laws .fair) (P := (· = none)) (x := 1) (y := .ofReal (4⁻¹ ^ n i)) ?_ fun v out drawn => ?_) ?_))
  · rintro _ - rfl
    simp
  · obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 drawn
    have prime := sure i _ _ out q rfl
    exact ((Law.ask (L := .one fun q => O (.inr q)) rfl).inr.prob _).trans_le
      (ENNReal.ofReal_le_ofReal (good (.inr q) prime (solves q prime)))
  · grw [mul_one, ← Alg.prob, prob_pickPrime (ok i).m_ge (ok i).γ_mem.1 (ok i).γ_mem.2,
      ← ENNReal.ofReal_add (by positivity) (by positivity), sum_le]

end

/-- An instance of Corollary 18.2, with the circuit. -/
structure InstGap (G : Type) [Gates G] : Type where
  (n m : ℕ)
  γ : ℚ
  B : RatMatrix n n
  C : Common.QuantumCircuit G
  ok : GapOk n m γ
  basis : Common.HasIndependentColumns B
  wf : C.WellFormed

/-- Corollary 18.2, for every polynomial `φ` that bounds the sizes of the instances. -/
theorem exists_searchToDecision_of_size [Rounding] [Rounding.Fast] (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ᵈ s : MadeBoxAfter, ∀ f, GapSize f → SearchToDecision 𝒢.Gate s.prog f constC (10 ^ 6) := by
  obtain ⟨letters, equipped, τ, W, worded⟩ := fits.turned
  let G := 𝒢.Gate
  let Γ := boxCtx (InstGap.m (G := G)) (fun z => ((z.m, z.γ), z.B)) (·.C)
  obtain ⟨hΓ, hm, hx, ha, ho⟩ : BoxGiven Γ _ _ _ := boxCtx_given
  have hγ : Poly Γ InstGap.γ := hx.fst.snd
  have hB : Poly Γ InstGap.B := hx.snd
  have real [HMode] [Phase] [Among] [Turns] [Turns.Built] := realized_gap hΓ hm hγ hB ha ho (·.ok) (·.basis)
  obtain ⟨s, closed⟩ := Realized.exists_prog worded (A := fun _ (z : InstGap G) => gapP z.m z.γ z.B) real (·.wf)
    (hB.un_dim.un_add (.const (UnaryNumber.mk 2)))
  refine ⟨s, fun f size => ⟨⟨_, inferInstance, inferInstance, ⟨τ, .machine⟩, inferInstance, inferInstance,
    Picks.allowed_bits, fun n m γ B C F h hB => ?_⟩, fun a => ?_⟩⟩
  · have ok : GapOk n m γ := ⟨h.two_le, h.le_m, h.γ_mem, h.small⟩
    obtain ⟨obeys, runs⟩ := closed ⟨n, m, γ, B, C, ok, hB, h.wf⟩
    refine ⟨obeys, runs F _ fun _ _ near => near.likely (half_pow_add_two n) fun _ rarely => ?_⟩
    rw [F.test_box] at rarely
    exact rarely fun q hq y => h.solves _ (size n m q γ ok hq y)
  · obtain ⟨n₀, M, linear⟩ := gap_linear a
    refine ⟨n₀, M, 10 ^ 6 * (2 * M), fun n hn => ?_⟩
    obtain ⟨le_m, m_le, conditions⟩ := linear n hn
    exact ⟨le_m, m_le, gap_factor_le _ hn (by omega) m_le, conditions⟩

/-- P02 Corollary 18.2. -/
theorem exists_searchToDecision [Rounding] [Rounding.Fast] (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ᵈ (s : MadeBoxAfter) (f : ℕ), SearchToDecision 𝒢.Gate s.prog f constC (10 ^ 6) :=
  have ⟨s, h⟩ := exists_searchToDecision_of_size kit 𝒢 fits
  have ⟨f, size⟩ := exists_gap_size
  ⟨s, f, h f size⟩

end QL.P02
