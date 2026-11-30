/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Built.Party.Untold
public import QL.P02.PartOne.Time
public import QL.P02.Cited.SSTX09.Main
public import QLStatement.P02.Side.Through
import QL.P02.AverageCvp
import QL.Cited.MM11.Main
import QL.Quantum.Texts.Close.Gates
import QL.P02.Iterate.Checker
import QL.Quantum.Built.Universal.Unitary
import QL.Text.Alg.Runs.History
import QL.Quantum.Built.Universal.Basic
import QL.Prob.Test.Solvers
import QL.P02.CoinsTime.Sis
import QL.P02.QKit
import QL.P02.QFinite.Lift
import QL.Quantum.Texts.Close.Bounds
public import QL.P02.QWords
public import QL.Cited.MM11.Fourier
public import QL.Cited.MM11.Dual
import QL.Num.Logs.Basic

/-! # Paper 2, Section 18.3: reductions to search and decision LWE through SIS -/

public section

namespace QL.P02

open Alg Common End Real
open MM11 (successProb)

theorem successProb_le {m q : ℕ} {δ : ℚ} (hq : 0 < q) (pos : 0 < δ) (le : δ ≤ 1) : successProb m q δ ≤ δ := by
  logs [successProb]

/-- The norm bound `√m / (2α)`, rounded up. -/
theorem le_sqrt_throughSq (m : ℕ) (α2 : ℚ) : √m / (2 * √α2) ≤ √(throughSq m α2) :=
  calc √m / (2 * √α2) = √((m / (4 * α2) : ℚ) : ℝ) := by
        push_cast
        rw [sqrt_div m.cast_nonneg, sqrt_mul zero_le_four, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
    _ ≤ _ := sqrt_le_sqrt (Rat.cast_le_natCeil _)

/-! ## An oracle for SIS from a box -/

/-- `μ` is the law of the output of `t` with an oracle for `SIS_(n,m,q,β)` of success probability `ε³/32`. -/
@[expose] def ActsThrough {n m q : ℕ} [NeZero q] {γ : Type} (α2 ε : ℚ) (t : Alg (SisAsk n m q) γ) (μ : PMF γ) : Prop :=
  ∃ 𝒪 : RandomFunction _ _, throughProb ε ≤ 𝒪.success (SIS n m q √(throughSq m α2)) (uniformLaw _) ∧
    t.Dist (askLaws (fun _ => sisBd m (throughSq m α2)) 𝒪.spec) μ

/-- The numbers are read off the input and satisfy the hypotheses of [SSTX09, Theorem 4.1]; its loss is at most
`ε³/32`. -/
structure ThroughGiven (Γ : Ctx) (n m q : Γ.ι → ℕ) (α2 ε : Γ.ι → ℚ) : Prop where
  ok : (QCtx.of Γ).Ok
  rank : PolyU Γ n
  samples : PolyU Γ m
  modulus : Poly Γ q
  rate : Poly Γ α2
  params : ∀ i, SSTX09.Params (n i) (m i) (q i) (α2 i)
  pos : ∀ i, 0 < ε i
  small : ∀ i, SSTX09.cLoss * (2⁻¹ : ℝ) ^ n i ≤ throughProb (ε i)

section
variable [HMode] [Phase] [Among] [Turns] [Turns.Built] [Alphabet] [Alphabet.Built] [HSlot.Listed]
  [tests : Fact HMode.allow]
  {Γ : Ctx} {n m q a o : Γ.ι → ℕ} [∀ i, NeZero (q i)] {α2 ε δ : Γ.ι → ℚ} {γ : Γ.ι → Type} [∀ i, Enc (γ i)]
  {t : ∀ i, Alg (SisAsk (n i) (m i) (q i)) (γ i)}

/-- [SSTX09, Theorem 4.1]: the box solves search LWE; it reads `⌊N b + c⌋`. -/
theorem ThroughGiven.does_viaSolver (h : ThroughGiven Γ n m q α2 ε) (ha : PolyU Γ a) (ho : PolyU Γ o) {N : Γ.ι → ℕ}
    {c : Γ.ι → ℚ} (hN : Poly Γ N) (hc : Poly Γ c) (reads : ∀ i, SSTX09.Reads (q i) (N i) (c i))
    (ht : Fast Γ (fun i _ => sisBd (m i) (throughSq (m i) (α2 i))) t) :
    ∃ calls, HDoes Γ a o (fun _ => 1) calls (fun i _ => viaSolver (N i) (c i) (α2 i) (t i)) fun i β μ =>
      ε i ≤ (β.orc _ fun _ => Fin (n i) → ZMod (q i)).finds (uniformLaw _)
        (SSTX09.readAt (m i) (q i) (N i) (c i) √(α2 i)) → ActsThrough (α2 i) (ε i) (t i) μ := by
  refine (SSTX09.does_via_solve h.ok h.rank h.samples ha ho h.modulus hN hc h.rate reads h.params ht).imp
    fun _ does => does.imp fun i β μ ⟨𝒪, success, dist⟩ finds => ⟨𝒪, ?_, dist⟩
  have twice : (2 * throughProb (ε i) : ℝ) = ε i ^ 3 / 16 := by simp [throughProb]; ring
  have cube := pow_le_pow_left₀ (mod_cast (h.pos i).le) finds 3
  refine le_trans (by linarith [h.small i]) (success.trans (PMF.pr_mono _ ?_))
  exact fun _ ⟨z, hz, short, kernel⟩ => ⟨z, hz, le_trans short (le_sqrt_throughSq ..), kernel⟩

omit [HMode] [Phase] [Among] [Turns] [Turns.Built] [Alphabet] [Alphabet.Built] [HSlot.Listed] tests
  [∀ i, NeZero (q i)] in
/-- The hypotheses of [MM11, Proposition 4.10 (ii)]. -/
theorem ThroughGiven.inverts (h : ThroughGiven Γ n m q α2 fun i => successProb (m i) (q i) (δ i)) (i) (pos : 0 < δ i)
    (le : δ i ≤ 1) : MM11.Params (n i) (m i) (q i) (δ i) := by
  have two_le := (h.params i).prime.two_le
  have twice : 2 * n i ≤ m i := by logs [(h.params i).samples]
  have prob_le := successProb_le (m := m i) (h.params i).prime.pos pos le
  have small : (10 * 2⁻¹ ^ n i : ℚ) ≤ successProb (m i) (q i) (δ i) ^ 3 / 32 :=
    (Rat.cast_le (K := ℝ)).1 (by simpa [SSTX09.cLoss, throughProb] using h.small i)
  have cube : successProb (m i) (q i) (δ i) ^ 3 ≤ δ i := by logs [h.pos i]
  have large {j : ℕ} (hj : n i ≤ j) : 32 ≤ δ i * q i ^ j := by logs [small.trans (by linarith : _ ≤ δ i / 32)]
  exact ⟨by omega, large le_rfl, large (by omega)⟩

variable [∀ i, Fact (q i).Prime]
  (h : ThroughGiven Γ n m q α2 fun i => successProb (m i) (q i) (δ i)) (ha : PolyU Γ a) (ho : PolyU Γ o)
  (hq : PolyU Γ q) (hδ : Poly Γ δ) (inv : PBd Γ fun i => ⌈1 / δ i⌉₊) (pos : ∀ i, 0 < δ i)
  {test : ∀ i, Samples (ZMod (q i)) (ZMod (q i)) (m i) (n i) → Printed (Option Bool)}
  {D : ∀ i, HBox (a i) (o i) → RandomFunction (Samples (ZMod (q i)) (ZMod (q i)) (m i) (n i)) fun _ => Bool}
  (hs : HDoes (Γ.all fun i => Samples (ZMod (q i)) (ZMod (q i)) (m i) (n i)) (a ·.1) (o ·.1) (fun _ => 1) (fun _ => 1)
    (fun p _ => test p.1 p.2.1) fun p β μ => μ = D p.1 β p.2.1)
include h ha ho hq hδ inv pos hs

omit [Turns] [Turns.Built] [Alphabet] [Alphabet.Built] in
/-- [MM11, Proposition 4.10 (ii)]: the solver for search LWE, as a circuit with copies of the box. -/
private theorem ThroughGiven.exists_solver :
    ∃ a' o', PolyU Γ a' ∧ PolyU Γ o' ∧ ∃ T : ∀ i, HUnit (a' i) (o' i), Poly Γ T ∧
    (PBd Γ fun i => (T i).cost) ∧ ∃ wf : ∀ i, (T i).WF (a i) (o i),
      (∀ i, Builds (a i) (o i) (implementation (fun x => .via (fun _ => 2) (MM11.invert (δ i) x) (test i)) ⊤) (T i)) ∧
      ∀ i β, Among.ok β.env → δ i ≤ |(D i β).signedAdvantage (lweRounded (n i) (m i) (q i) √(α2 i)) (uniformLaw _)| →
        successProb (m i) (q i) (δ i) ≤ (((T i).box (wf i) β).orc _ fun _ => Fin (n i) → ZMod (q i)).finds
          (uniformLaw _)
          (lweSamplesAt (errors (q i) (m i) (floorLaw (√(α2 i) * q i) (1 / 2)))) := by
  let I i := Samples (ZMod (q i)) (ZMod (q i)) (m i) (n i)
  have hn := h.rank
  have hm := h.samples
  have small : Small Γ I fun _ _ => True := by size
  have fast := MM11.fast_invert (Γ := Γ.all I) hn.weaken hm.weaken hq.weaken hδ.weaken (fun _ => pos _) inv.weaken .var
  obtain ⟨a', ha', fit⟩ : ∃ a', PolyU Γ a' ∧ ∀ i (x : I i), True → (bitsOf x).length ≤ a' i := by
    obtain ⟨K, hK, size_le⟩ := small
    obtain ⟨a', ha', le⟩ := h.ok.exists_le ((PBd.const 2).mul hK)
    exact ⟨a', ha', fun i x _ => by linarith [length_bitsOf x, size_le i x trivial, le i]⟩
  obtain ⟨c, hc, calls⟩ : ∃ c, PolyU Γ c ∧ ∀ p : (Γ.all I).ι,
      (MM11.invert (δ p.1) p.2.1).total (askAns fun _ => 2) (Sum.elim 0 1) ≤ c p.1 := by
    obtain ⟨E, hE, events⟩ := fast.events
    obtain ⟨_, hE', E_le⟩ := hE.of_ext small
    obtain ⟨c, hc, le_c⟩ := h.ok.exists_le hE'
    refine ⟨c, hc, fun p => (count_le_events fun q => by cases q <;> simp).trans ?_⟩
    grw [events p, E_le, le_c]
  obtain ⟨u, solver⟩ := (HDoes.via (Γ := Γ.all I) (a := (a ·.1)) (o := (o ·.1)) (c := fun _ => 1) (ok := ⊤) (K := ⊤)
    (Q := fun p _ => test p.1) (L := fun p β y μ => μ = D p.1 β y)
    (hs.le (Δ := (Γ.all I).ext (I ·.1) ⊤) (φ := fun x => ⟨x.1.1, x.2.1, trivial⟩)
      (Ctx.Le.refl.ext.ext.cut .var fun _ => trivial)) fast (fun _ q _ => by cases q <;> trivial) calls).calls
    (c' := fun p : (Γ.all I).ι => c p.1) fun _ => (mul_one _).le
  obtain ⟨o', ho', unit⟩ := solver.fast.exists_universal (O := fun i _ => Fin (n i) → ZMod (q i)) h.ok ha ho
    (.list_replicate hc (.const false)) solver.fast.flags_sublist_replicate ha' fit tests.out
  obtain ⟨T, hT, cost, spec⟩ := unit o' ho' fun _ => le_rfl
  refine ⟨a', o', ha', ho', T, hT, cost, fun i => (spec i).1,
    fun i => (spec i).2.2.2 _ fun x _ => solver.follows ⟨i, x, trivial⟩, fun i β env adv => ?_⟩
  refine MM11.le_finds _ (h.inverts i (pos i) (mod_cast adv.trans (RandomFunction.abs_adv_le_one ..))) adv fun x => ?_
  obtain ⟨𝒪, same, dist⟩ := solver.goal ⟨i, x, trivial⟩ β env _ ((spec i).2.2.1 _ β x trivial).within
    fun _ no => (no trivial).elim
  exact funext same ▸ dist

/-- A distinguisher in place of the algorithm for search LWE. -/
theorem ThroughGiven.does_viaTest (ht : Fast Γ (fun i _ => sisBd (m i) (throughSq (m i) (α2 i))) t) :
    ∃ calls, HDoes Γ a o (fun _ => 1) calls (fun i _ => viaTest (δ i) (α2 i) (test i) (t i)) fun i β μ =>
      δ i ≤ |(D i β).signedAdvantage (lweRounded (n i) (m i) (q i) √(α2 i)) (uniformLaw _)| →
        ActsThrough (α2 i) (successProb (m i) (q i) (δ i)) (t i) μ := by
  obtain ⟨a', o', ha', ho', T, hT, cost, wf, builds, finds⟩ := h.exists_solver ha ho hq hδ inv pos hs
  obtain ⟨_, viaSolver⟩ :=
    h.does_viaSolver ha' ho' h.modulus (.const _) (fun i => SSTX09.reads_round (h.params i).prime.two_le) ht
  have units : HUnits Γ a o (fun i => (T i).calls) _
      (fun i β β' => β'.orc (Samples (ZMod (q i)) (ZMod (q i)) (m i) (n i)) (fun _ => Fin (n i) → ZMod (q i)) =
        ((T i).box (wf i) β).orc _ _) T := ⟨hT, cost, wf, fun _ => le_rfl, builds, fun _ _ _ => rfl⟩
  exact ⟨_, (viaSolver.afterWriting [18, 3, 2] units fun _ _ _ _ _ same emb => emb.orc.trans same).imp'
    fun i β μ env _ ⟨_, _, same, acts⟩ adv => acts (by rw [SSTX09.readAt_round, same]; exact finds i β env adv)⟩

end

theorem pbd_inv_throughProb {Γ : Ctx} {ε : Γ.ι → ℚ} (pos : ∀ i, 0 < ε i) (inv : PBd Γ fun i => ⌈1 / ε i⌉₊) :
    PBd Γ fun i => ⌈1 / throughProb (ε i)⌉₊ := by
  refine ((PBd.const 32).mul (inv.pow 3)).of_le fun i => Nat.ceil_le.2 ?_
  logs [throughProb, pos i, Nat.le_ceil (1 / ε i)]

theorem pbd_inv_successProb {Γ : Ctx} {m q : Γ.ι → ℕ} {δ : Γ.ι → ℚ} (hm : PBd Γ m) (hq : PBd Γ q) (pos : ∀ i, 0 < δ i)
    (inv : PBd Γ fun i => ⌈1 / δ i⌉₊) : PBd Γ fun i => ⌈1 / successProb (m i) (q i) (δ i)⌉₊ := by
  refine .of_le (n := fun i => 10 ^ 5 * (m i + 1) * q i ^ 12 * ⌈1 / δ i⌉₊ ^ 5) (by poly) fun i => Nat.ceil_le.2 ?_
  logs [successProb, pos i, Nat.le_ceil (1 / δ i)]

/-! ## Search SVP -/

/-- PAPER. P02, in Section 18.3: if `m`, `q` and `1/δ` are polynomially bounded, then the success probability of [MM11]
in place of `δ` changes the factor in `End.ThroughSis` by a constant only, and the condition on it holds for large
`n`. -/
theorem successProb_polynomial (C c : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, ∀ (m q : ℕ) (δ : ℚ), 1 ≤ m → m ≤ n ^ c → 1 ≤ q →
    q ≤ n ^ c → 0 < δ → δ ≤ 1 → 1 / δ ≤ n ^ c → (C : ℝ) ≤ successProb m q δ ^ 3 * 2 ^ n ∧
      √(n * m * logb 2 (n * m / successProb m q δ)) ≤ √(17 * c + 19) * √(n * m * logb 2 (n * m / δ)) := by
  have room : ∀ᶠ n : ℕ in Filter.atTop, C * (2 * 10 ^ 5 * n ^ (18 * c) : ℝ) ^ 3 ≤ 2 ^ n := by asymp
  filter_upwards [room, Filter.eventually_ge_atTop 2] with n room hn m q δ m_pos m_le q_pos q_le pos le inv_le
  have loss : δ / successProb m q δ ≤ (2 * 10 ^ 5 * n ^ (17 * c) : ℝ) := by logs [successProb, m + 1 ≤ 2 * m]
  have prob_pos : (0 : ℝ) < successProb m q δ := by logs [successProb]
  have prob_ge : (2 * 10 ^ 5 * n ^ (18 * c) : ℝ)⁻¹ ≤ successProb m q δ := by logs
  have lg_le : logb 2 (n * m / successProb m q δ : ℝ) ≤ (17 * c + 19) * logb 2 (n * m / δ) :=
    calc logb 2 (n * m / successProb m q δ : ℝ) ≤ logb 2 (n * m / δ) + (18 + 17 * c * logb 2 n) := by logs
      _ ≤ logb 2 (n * m / δ) + (18 * logb 2 (n * m / δ) + 17 * c * logb 2 (n * m / δ)) := by
          gcongr <;> logs
      _ = _ := by ring
  refine ⟨by logs, ?_⟩
  rw [← sqrt_mul (by positivity), mul_left_comm]
  gcongr

/-- The constant of the paragraph. -/
@[expose] def cThrough : ℕ := 820

namespace End.ThroughNumbers

variable {n m q : ℕ} {α2 ε : ℚ} (h : ThroughNumbers cThrough n m q α2)
include h

theorem params : SSTX09.Params n m q α2 := ⟨one_le_two.trans h.two_le, h.prime, h.many, h.pos, h.narrow⟩

private theorem four_le : 4 ≤ m := by logs [h.prime.two_le, h.two_le, h.many]

/-- `β ≤ √m / α` -/
private theorem sqrt_throughSq_le : √(throughSq m α2) ≤ √m / √α2 := by
  have α_le : α2 ≤ 1 := by logs [h.narrow, h.four_le, h.pos]
  rw [← sqrt_div m.cast_nonneg]
  refine sqrt_le_sqrt ((Rat.natCeil_le_cast_add_one (by positivity [h.pos])).trans ?_)
  logs [h.four_le, h.pos]

private theorem mul_sqrt_le (x : ℝ) : √(throughSq m α2) * √(n * x) ≤ √(n * m * x) / √α2 :=
  calc _ ≤ √m / √α2 * √(n * x) := by gcongr; exact h.sqrt_throughSq_le
    _ = _ := by rw [div_mul_eq_mul_div, ← sqrt_mul m.cast_nonneg, mul_left_comm, mul_assoc]

variable (pos : 0 < ε) (le : ε ≤ 1)
include pos le

/-- The hypotheses of Theorem A hold for the norm bound `⌈m / (4 α²)⌉^(1/2)`. -/
private theorem sisNumbers : SisNumbers n m q (throughSq m α2) (throughProb ε) := by
  have α_pos := h.pos
  have m_pos : 0 < m := four_pos.trans_le h.four_le
  refine ⟨h.two_le, m_pos, Nat.ceil_pos.2 (by positivity), by logs [throughProb], by logs [throughProb], ?_⟩
  calc _ ≤ cThrough * (√(n * m * logb 2 n) / √α2) := by
        rw [mul_assoc]
        gcongr
        exacts [by decide, h.mul_sqrt_le _]
    _ ≤ _ := by rw [← mul_div_assoc, div_le_iff₀' (by positivity)]; exact h.wide

/-- The approximation factor of Theorem A is `O(√(n m log (n m / ε)) / α)`. -/
private theorem factor_le : cA * √(throughSq m α2) * √(n * logb 2 (n * m / throughProb ε)) ≤
    cThrough * √(n * m * logb 2 (n * m / ε)) / √α2 := by
  have one_le : 1 ≤ logb 2 (n * m / ε : ℝ) := by logs [h.two_le, h.four_le]
  have lg_le : logb 2 (n * m / throughProb ε : ℝ) ≤ 3 * logb 2 (n * m / ε) := by
    logs [throughProb, h.two_le, h.four_le]
  calc _ ≤ cA * (√m / √α2) * √(n * (3 * logb 2 (n * m / ε))) := by grw [lg_le, h.sqrt_throughSq_le]
    _ ≤ _ := by logs [cA, cThrough, h.pos, h.two_le, h.four_le]

/-- The success probability; half of the error bound pays for the distance of `μ` from the exact law `ν`. -/
private theorem prob_le [NeZero q] {B : RatMatrix n n} (hB : Common.HasIndependentColumns B) {μ ν}
    (acts : ActsThrough α2 ε (svpThrough n m q α2 ε B) ν) (near : μ.totalVariation ν ≤ 2⁻¹ ^ (n + 1)) :
    1 - 2⁻¹ ^ n ≤ (SVP n (cThrough * √(n * m * logb 2 (n * m / ε)) / √α2)).wins B μ := by
  obtain ⟨𝒪, success, dist⟩ := acts
  suffices exact : 1 - 2⁻¹ ^ (n + 1) ≤ (SVP n (cThrough * √(n * m * logb 2 (n * m / ε)) / √α2)).wins B ν by
    refine sub_le_iff_le_add.2 ?_
    calc 1 ≤ _ + PMF.totalVariation ν μ + 2⁻¹ ^ (n + 1) := sub_le_iff_le_add.1 (exact.trans (PMF.pr_le_add_tv ..))
      _ ≤ _ + 2⁻¹ ^ (n + 1) + 2⁻¹ ^ (n + 1) := by gcongr; exact (PMF.tv_comm ..).trans_le near
      _ = _ := by rw [Search.wins]; ring
  refine dist.below.le_pr (sub_le_self _ (by positivity)) ?_
  rw [sub_sub_cancel, svpThrough, prob_bind_step]
  refine le_trans (prob_mono ?_) ((prob_thmA₁ (h.sisNumbers pos le) success hB).trans
    (ENNReal.ofReal_le_ofReal (half_pow_le (n + 1).le_succ)))
  rintro _ - fails ⟨v, rfl, minima, -⟩
  exact fails (sol_shortest (one_le_two.trans h.two_le) hB (minima_mono minima (h.factor_le pos le)))

end End.ThroughNumbers

variable (G : Type) [Gates G]

/-- The parameters and the circuit; `e m q δ` is the success probability for search LWE. -/
private structure ThroughIn (e : ℕ → ℕ → ℚ → ℚ) : Type where
  (n m q p : ℕ)
  [prime : Fact q.Prime]
  (α2 δ : ℚ)
  coded : Bool
  V : Common.QuantumCircuit G
  wf : V.WellFormed
  numbers : ThroughNumbers cThrough n m q α2
  δ_pos : 0 < δ
  pos : 0 < e m q δ
  le : e m q δ ≤ 1
  large : cThrough ≤ (e m q δ : ℝ) ^ 3 * 2 ^ n

attribute [local instance] ThroughIn.prime

variable {G}

private theorem ThroughIn.given {e} {Γ : Ctx} {x : Γ.ι → ThroughIn G e} {B : ∀ i, RatMatrix (x i).n (x i).n}
    (hΓ : (QCtx.of Γ).Ok) (hm : PolyU Γ fun i => (x i).m) (hq : Poly Γ fun i => (x i).q) (hα : Poly Γ fun i => (x i).α2)
    (hε : Poly Γ fun i => e (x i).m (x i).q (x i).δ) (inv : PBd Γ fun i => ⌈1 / e (x i).m (x i).q (x i).δ⌉₊)
    (hB : Poly Γ B) (basis : ∀ i, Common.HasIndependentColumns (B i)) :
    ThroughGiven Γ (x · |>.n) (x · |>.m) (x · |>.q) (x · |>.α2) (fun i => e (x i).m (x i).q (x i).δ) ∧
      Fast Γ (fun i _ => sisBd (x i).m (throughSq (x i).m (x i).α2)) fun i =>
        svpThrough (x i).n (x i).m (x i).q (x i).α2 (e (x i).m (x i).q (x i).δ) (B i) := by
  have hn := hB.enum_of_matrix.un
  refine ⟨⟨hΓ, hn, hm, hq, hα, fun i => (x i).numbers.params, fun i => (x i).pos, fun i => ?_⟩, ?_⟩
  · have large := (x i).large
    logs [SSTX09.cLoss, throughProb, cThrough, (x i).pos]
  · have thmA :=
      fast_thmA₁ hm hq (by poly [throughSq]) (by poly [throughProb]) (pbd_inv_throughProb (fun i => (x i).pos) inv)
      hn hB (fun i => (x i).numbers.sisNumbers (x i).pos (x i).le) basis
    exact .of_brisk (thmA.brisk.bind (.step _ (by poly))) (readable_sis hm (by poly [throughSq]))

private theorem poly_answer {Γ : Ctx} {coded : Γ.ι → Bool} {l : Γ.ι → List Bool} (hc : Poly Γ coded) (hl : Poly Γ l) :
    Poly Γ fun i => ((bif coded i then reading else List.head?) (l i) : Option Bool) :=
  have first : Poly Γ fun i => (l i).head? := by poly
  (hc.cond_bool (.reading .bool (hl.le Ctx.Le.refl.sub)) (first.le Ctx.Le.refl.sub)).congr
    fun i => by cases coded i <;> rfl

section
variable [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Letters G] [Gates.Equipped G]

/-- The data of the two programs, and of the program to which a host hands the number in unary. -/
abbrev MadeTwo : Type := (MadeQAfter × MadeAfter × ℕ) × MadeQ

/-- The two programs. -/
@[expose] def MadeTwo.forms (s : MadeTwo) : TwoForms := (s.1.1.qalg, ⟨s.1.2.1.oalg, s.1.2.2⟩)

omit [Gates.Lawful G] [Letters G] [Gates.Equipped G] in
/-- The three programs solve SVP. -/
@[expose] def MadeTwo.Solve [TurnsOver] {β : Type} [Enc β] (s : MadeTwo) (u : ℕ) (a : β) (V : Common.QuantumCircuit G)
    (n m : ℕ) (α ε : ℝ) (A : Turns → Alphabet → RatMatrix n n → Printed (Option (QVec n))) : Prop :=
  SvpThrough s.forms u a V cThrough n m α ε A ∧ SvpPadded s.2.qalg u a V cThrough n m α ε A

/-- The numbers of input and output qubits of the circuit are given, and a basis. -/
private abbrev throughCtx {e} {β : Type} [Enc β] (u : ThroughIn G e → ℕ) (a : ThroughIn G e → β) : Ctx :=
  posed u (fun x => (a x, unary x.V.inputQubits, unary x.V.outputQubits)) fun x => SVP x.n 0

variable {τ : Turns} {W} (worded : @Turns.Worded (HMode.plain.gates G) .none τ (Letters.env G) W)
include worded

/-- CLOSING in both forms, for an algorithm that is built from any circuits for the rotations and phase shifts; only
the programs on the machine make an error. -/
private theorem exists_svpThrough {e} {β : Type} [Enc β] {u : ThroughIn G e → ℕ} {a : ThroughIn G e → β}
    {A : Turns → Alphabet → ∀ x : ThroughIn G e, RatMatrix x.n x.n → Printed (Option (QVec x.n))}
    {good : ThroughIn G e → Prop}
    (h : ∀ [HMode] [Phase] [Among] [τ : Turns] [Turns.Built] [𝒜 : Alphabet] [Alphabet.Built] [HSlot.Listed]
      [Fact HMode.allow],
      ∃ c, HDoes (throughCtx u a) (·.1.V.inputQubits) (·.1.V.outputQubits) (fun _ => 1) c (fun i _ => A τ 𝒜 i.1 i.2.1)
        fun i β μ =>
        (∃ E, β = i.1.V.box i.1.wf i.1.V.blank E) → good i.1 → ActsThrough i.1.α2 (e i.1.m i.1.q i.1.δ)
          (svpThrough i.1.n i.1.m i.1.q i.1.α2 (e i.1.m i.1.q i.1.δ) i.2.1) μ)
    (found : Poly (.given a) u) :
    ∃ᵈ s : MadeTwo, ∀ x, good x → letI : TurnsOver := ⟨τ, .machine⟩
      s.Solve (u x) (a x) x.V x.n x.m √x.α2 (e x.m x.q x.δ) (A · · x) := by
  obtain ⟨-, ha, hB⟩ := poly_posed (u := fun _ => 0) (a := fun x => (unary (u x), a x, x.V)) (A := fun x => SVP x.n 0)
  have known : (posed (fun _ => 0) (fun x => (unary (u x), a x, x.V)) fun x => SVP x.n 0).Le (throughCtx u a) id :=
    Poly.le_given ((PolyU.of_unary ha.fst).mk
      ((ha.snd.fst.mk ((Poly.unary ha.snd.snd.circuit_a).mk (.unary ha.snd.snd.circuit_o))).mk hB))
  obtain ⟨c₀, t₀, does₀⟩ := @h .all .all .any .machine _ (.of Crypto.Gate) _ _ ⟨trivial⟩
  obtain ⟨s₀, given⟩ := HFast.exists_runner_over (.gates .all G) .none (p := True) (c := c₀) (t := t₀)
    (C := (·.1.V)) (x := fun i => ((unary (u i.1), a i.1, i.1.V), i.2.1)) HMode.le_over (does₀.fast.le known).weaken
    hB.enum_of_matrix.un.un_succ (.const 1) ha.snd.snd fun i => i.1.wf
  obtain ⟨hu, ha, hB⟩ := poly_posed (u := u) (a := fun x => (a x, x.V)) (A := fun x => SVP x.n 0)
  have known : (posed u (fun x => (a x, x.V)) fun x => SVP x.n 0).Le (throughCtx u a) id :=
    Poly.le_given (hu.mk ((ha.fst.mk ((Poly.unary ha.snd.circuit_a).mk (.unary ha.snd.circuit_o))).mk hB))
  obtain ⟨s₁, bounded⟩ := HFast.exists_runner_over (.gates .all G) .none (p := True) (c := c₀) (t := t₀)
    (C := (·.1.V)) (x := fun i => ((a i.1, i.1.V), i.2.1)) HMode.le_over (does₀.fast.le known).weaken
    hB.enum_of_matrix.un.un_succ (.const 1) ha.snd fun i => i.1.wf
  obtain ⟨g, finds⟩ := exists_ticker_given (u := fun p : ThroughIn G e × BinaryTree × BinaryTree => u p.1)
    (x := fun p => ((a p.1, p.2.1), p.2.2)) (of_input fun h => found.le h.fst.fst.le_given)
  have machine x B hB (hx : good x) {μ}
      (within : (t₀ ⟨x, B, hB⟩).DistWithin (x.V.box x.wf x.V.blank) (2⁻¹ ^ (x.n + 1)) μ) :=
    have ⟨_, hν, acts⟩ := does₀.exists_law ⟨x, B, hB⟩ (x.V.box x.wf x.V.blank) trivial
    x.numbers.prob_le x.pos x.le hB (acts ⟨_, rfl⟩ hx) (mod_cast within.tv_le (does₀.fast.wf _) hν)
  have printed₀ := does₀.follows
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let E := Letters.env G
  let among := Among.only E
  have words := worded.mono (mode := .gates .plain G) (mode' := withGates) ⟨nofun, fun _ => id, nofun⟩
  obtain ⟨_, t, does⟩ :=
    @h withGates withoutT among τ words.built (.of G) (Alphabet.built_over G .all id) _ ⟨trivial⟩
  obtain ⟨size, hs, fast⟩ := does.fast.bounded
  obtain ⟨s, k, calling⟩ := fast.exists_generates G (E := E)
  obtain ⟨d, bound⟩ := ((PBd.const 1).mul hs).exists_le_told_pow k
  refine ⟨(((g, s₁), (g, s), d), s₀), fun x hx => ⟨fun _ B hB => ?_, fun _ B hB => ?_⟩⟩
  swap
  · obtain ⟨⟨μ, within, returns⟩, follows⟩ := given ⟨x, B, hB⟩
    exact ⟨returns _ (machine x B hB hx within), follows _ (printed₀ ⟨x, B, hB⟩)⟩
  obtain ⟨⟨μ, within, returns⟩, follows₀⟩ := bounded ⟨x, B, hB⟩
  have onMachine : g.Finds (u x) ((a x, x.V), B) := finds (x, enc x.V, enc B)
  have overGates : g.Finds (u x) ((a x, unary x.V.inputQubits, unary x.V.outputQubits), B) :=
    finds (x, enc (unary x.V.inputQubits, unary x.V.outputQubits), enc B)
  have solved := returns (fun μ => _ ≤ Search.wins _ B μ) (machine x B hB hx within)
  obtain ⟨ν, hν, acts⟩ := does.exists_law ⟨x, B, hB⟩ (x.V.box x.wf x.V.blank E) rfl
  obtain ⟨executes, coherent⟩ := calling ⟨x, B, hB⟩
  refine ⟨⟨MadeQAfter.untold _, solved.after onMachine, (follows₀ _ (printed₀ ⟨x, B, hB⟩)).after onMachine solved⟩,
    MadeAfter.untold _, .after overGates ((coherent x.V x.wf rfl rfl _ fun _ below => ?_).mono (bound _).1
      ((Nat.mul_le_mul_right _ one_le_two).trans (bound _).2) fun _ => id), fun D hD ha ho =>
    .after overGates ?_ (coherent x.V x.wf rfl rfl ⊤ fun _ _ => trivial).runs.halts⟩
  · exact x.numbers.prob_le x.pos x.le hB (acts ⟨_, rfl⟩ hx) (by simp [below.eq fun f => (hν f).le])
  · obtain ⟨script, out, printed, shown⟩ := QL.Follows.templates G (E := E) hD (ha ▸ ho ▸ does.follows ⟨x, B, hB⟩) rfl
    exact ⟨script, printed, out, fun κ input told => (executes κ input told).mono
      fun l y _ run result => ⟨y, Behavior.to_loose (shown _ _ _ run), result⟩⟩

private theorem exists_svpFromSolver : ∃ᵈ s : MadeTwo, ∀ x : ThroughIn G fun _ _ δ => δ,
    x.δ ≤ (x.V.solver : RandomFunction _ fun _ => Fin x.n → ZMod x.q).finds (uniformLaw _)
      (lweTorusAt x.m x.q x.p √x.α2) → letI : TurnsOver := ⟨τ, .machine⟩
      s.Solve (x.m + x.p + ⌈1 / x.δ⌉₊) (x.n, x.m, x.q, x.p, x.α2, x.δ) x.V
        x.n x.m √x.α2 x.δ fun _ _ B => viaSolver (2 ^ x.p) 0 x.α2 (svpThrough x.n x.m x.q x.α2 x.δ B) := by
  obtain ⟨hu, ha, hB⟩ := poly_posed (u := fun x : ThroughIn G fun _ _ δ => δ => x.m + x.p + ⌈1 / x.δ⌉₊)
    (a := fun x => ((x.n, x.m, x.q, x.p, x.α2, x.δ), unary x.V.inputQubits, unary x.V.outputQubits))
      (A := fun x => SVP x.n 0)
  obtain ⟨given, fast⟩ := ThroughIn.given (Γ := posed _ _ _) (x := (·.1)) (.of Poly.given.un_leafCount .sz)
    (.of_le ha.fst.snd.fst hu fun _ => by omega) ha.fst.snd.snd.fst ha.fst.snd.snd.snd.snd.fst
    ha.fst.snd.snd.snd.snd.snd (hu.bd.of_le fun _ => Nat.le_add_left ..) hB fun i => i.2.2
  have digits := PolyU.of_le ha.fst.snd.snd.snd.fst hu fun _ => by dsimp only; omega
  refine exists_svpThrough worded ?_ (of_input fun _ => by poly)
  intros
  refine (given.does_viaSolver (.of_unary ha.snd.fst) (.of_unary ha.snd.snd) ((Poly.const 2).nat_pow digits)
    (.const _) (fun i => SSTX09.reads_two_pow (given.params i).prime.two_le) fast).imp fun _ does => does.imp ?_
  rintro x _ μ acts ⟨E, rfl⟩ finds
  refine acts ?_
  rwa [QuantumCircuit.orc_box, SSTX09.readAt_two_pow]

private theorem exists_svpFromTest : ∃ᵈ s : MadeTwo, ∀ x : ThroughIn G successProb,
    x.δ ≤ |RandomFunction.signedAdvantage (bif x.coded then x.V.solver else x.V.decider)
    (lweRounded x.n x.m x.q √x.α2)
      (uniformLaw _)| →
      letI : TurnsOver := ⟨τ, .machine⟩
      s.Solve (x.m + x.q + ⌈1 / x.δ⌉₊) (x.n, x.m, x.q, x.coded, x.α2, x.δ) x.V
        x.n x.m √x.α2 (successProb x.m x.q x.δ) fun _ _ B => viaTest x.δ x.α2
          (fun y => runsP (runCircuit x.V.inputQubits (bif x.coded then reading else List.head?) y))
          (svpThrough x.n x.m x.q x.α2 (successProb x.m x.q x.δ) B) := by
  obtain ⟨hu, ha, hB⟩ := poly_posed (u := fun x : ThroughIn G successProb => x.m + x.q + ⌈1 / x.δ⌉₊)
    (a := fun x => ((x.n, x.m, x.q, x.coded, x.α2, x.δ), unary x.V.inputQubits, unary x.V.outputQubits))
      (A := fun x => SVP x.n 0)
  have hq := PolyU.of_le ha.fst.snd.snd.fst hu fun _ => by dsimp only; omega
  have hm := PolyU.of_le ha.fst.snd.fst hu fun _ => by dsimp only; omega
  have inv := hu.bd.of_le fun _ => Nat.le_add_left ..
  obtain ⟨given, fast⟩ := ThroughIn.given (Γ := posed _ _ _) (x := (·.1)) (.of Poly.given.un_leafCount .sz)
    hm (by poly) (by poly) (by poly [successProb]) (pbd_inv_successProb hm.bd hq.bd (·.1.δ_pos) inv) hB fun i => i.2.2
  have ins := PolyU.of_unary ha.snd.fst
  have outs := PolyU.of_unary ha.snd.snd
  let read (x : ThroughIn G successProb) : List Bool → Option Bool := bif x.coded then reading else List.head?
  refine exists_svpThrough worded ?_ (of_input fun _ => by poly)
  intros
  let Γ := throughCtx (fun x : ThroughIn G successProb => x.m + x.q + ⌈1 / x.δ⌉₊)
    fun x => (x.n, x.m, x.q, x.coded, x.α2, x.δ)
  let Δ := Γ.all fun i => Samples (ZMod i.1.q) (ZMod i.1.q) i.1.m i.1.n
  have test := does_runsP (Γ := Δ)
    (t := fun y => runOn y.1.1.V.inputQubits (read y.1.1) y.2.1) outs.weaken (by poly [poly_answer, brisk_runOn])
    (fun _ => asks_runOn _ _) fun _ => (total_runOn _ _).trans_eq Nat.cast_one.symm
  simp only [← runCircuit_eq] at test
  let D (i : Γ.ι) (β : HBox i.1.V.inputQubits i.1.V.outputQubits) :
      RandomFunction (Samples (ZMod i.1.q) (ZMod i.1.q) i.1.m i.1.n) fun _ => Bool :=
    bif i.1.coded then β.orc _ _ else β.test _
  obtain ⟨s, runs⟩ := test.imp (Γ := Δ) (G' := fun y β μ => μ = D y.1 β y.2.1) fun ⟨⟨x, _⟩, y, _⟩ β _ law =>
    law _ ((runCircuit_eq (read x) y ▸ dist_runOn β _ y).congr (by unfold D read; cases x.coded <;> rfl))
  refine (given.does_viaTest ins outs hq (by poly) inv (·.1.δ_pos) (D := D) ⟨s, { runs with kind _ _ _ := trivial }⟩
    fast).imp fun _ does => does.imp ?_
  rintro ⟨x, B, hB⟩ _ μ acts ⟨E, rfl⟩ adv
  rw [← x.V.orc_box x.wf (E := E), ← x.V.test_box x.wf (E := E)] at adv
  exact acts adv

end

/-- The claims of `ThroughSis`, for all programs of `s` and `s'`. -/
@[expose] def ThroughBoth (G : Type) [Gates G] [Gates.Matrices G] [Enc G] (s s' : MadeTwo) : Prop :=
  ∃ (_ : Reals) (_ : Draw.Reals) (_ : MM11.SFT) (_ : ∀ (q : ℕ) [Fact q.Prime], MM11.Kernels q) (_ : Means)
    (_ : Prep.Series) (_ : TurnsOver),
  ∀ (n m q : ℕ) [Fact q.Prime] (α2 δ : ℚ) (V : Common.QuantumCircuit G), ThroughNumbers cThrough n m q α2 → 0 < δ →
    V.WellFormed →
    (∀ p, δ ≤ (V.solver : RandomFunction _ fun _ => Fin n → ZMod q).finds (uniformLaw _)
      (lweTorusAt m q p √α2) → s.Solve (m + p + ⌈1 / δ⌉₊) (n, m, q, p, α2, δ) V n m √α2 δ fun _ _ B =>
        viaSolver (2 ^ p) 0 α2 (svpThrough n m q α2 δ B)) ∧
    ∀ coded : Bool,
      δ ≤ |RandomFunction.signedAdvantage (bif coded then V.solver else V.decider) (lweRounded n m q √α2)
        (uniformLaw _)| → s'.Solve (m + q + ⌈1 / δ⌉₊) (n, m, q, coded, α2, δ) V n m √α2 (successProb m q δ) fun _ _ B =>
        viaTest δ α2 (fun x => runsP (runCircuit V.inputQubits (bif coded then reading else List.head?) x))
          (svpThrough n m q α2 (successProb m q δ) B)

theorem ThroughBoth.throughSis {G : Type} [Gates G] [Gates.Matrices G] [Enc G] {s s'} (h : ThroughBoth G s s') :
    ThroughSis G s.forms s'.forms cThrough :=
  have ⟨_, _, _, _, _, _, _, h⟩ := h
  ⟨_, _, _, _, _, _, _, fun n m q _ α2 δ V numbers pos wf => (h n m q α2 δ V numbers pos wf).imp
    (fun solver p finds => (solver p finds).1) fun test coded adv => (test coded adv).1⟩

theorem exists_throughBoth (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ᵈ (s : MadeTwo) (s' : MadeTwo), ThroughBoth 𝒢.Gate s s' := by
  obtain ⟨letters, equipped, τ, W, worded⟩ := fits.turned
  obtain ⟨s, solver⟩ := exists_svpFromSolver (G := 𝒢.Gate) worded
  obtain ⟨s', test⟩ := exists_svpFromTest (G := 𝒢.Gate) worded
  refine ⟨s, s', inferInstance, inferInstance, MM11.sft, MM11.kernels, inferInstance, inferInstance,
    ⟨τ, .machine⟩, fun n m q _ α2 δ V h pos wf => ⟨fun p finds => ?_, fun coded adv => ?_⟩⟩
  · have solves large :=
      solver ⟨n, m, q, p, α2, δ, false, V, wf, h, pos, pos, mod_cast finds.trans (PMF.pr_le_one ..), large⟩ finds
    exact ⟨fun large => (solves large).1 large, fun large => (solves large).2 large⟩
  · have q_pos : 0 < q := NeZero.pos q
    have δ_le : δ ≤ 1 := mod_cast adv.trans (RandomFunction.abs_adv_le_one ..)
    have le : successProb m q δ ≤ 1 := (successProb_le q_pos pos δ_le).trans δ_le
    have solves large :=
      test ⟨n, m, q, 0, α2, δ, coded, V, wf, h, pos, by unfold successProb; positivity, le, large⟩ adv
    exact ⟨fun large => (solves large).1 large, fun large => (solves large).2 large⟩

/-- Section 18.3, «Reductions through SIS»: Theorem A with [SSTX09, Theorem 4.1] and [MM11, Proposition 4.10 (ii)],
which are proved; over every set of gates `𝒢` that a kit describes. -/
theorem exists_throughSis (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ᵈ (s : MadeTwo) (s' : MadeTwo), ThroughSis 𝒢.Gate s.forms s'.forms cThrough :=
  have ⟨s, s', both⟩ := exists_throughBoth kit 𝒢 fits
  ⟨s, s', both.throughSis⟩

end QL.P02
