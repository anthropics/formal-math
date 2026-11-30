/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Iterate.Written
import QL.P02.Decoder.Ideal
import QL.Quantum.Built.Chain
public import QLStatement.P02.Lemmas.Three.Tests
import QL.P02.LweGap
import QL.Num.Logs.Basic

/-! # Paper 2, Lemmas 20.3 and 23.3: the distinguishers as circuits -/

public section

namespace QL.P02

open Common Real

theorem isDist_congr {k m q p : ℕ} [NeZero q] {T U : Test k m q p} (h : ∀ y, T.law y = U.law y) {α δ : ℝ} :
    IsDist T α δ ↔ IsDist U α δ := by
  have accepts (T : Test k m q p) (ν) : T.accepts ν = (ν.bind T.law).prob {true} := by
    rw [show ν.bind T.law = (ν.bind T).map (· == some true) from (PMF.map_bind ..).symm, PMF.pr_map]
    exact congrArg (PMF.prob _) (Set.ext fun o => by simp)
  simp only [IsDist, aT, aTop, accepts, funext h]

/-! ## The numbers of digits and of samples -/

theorem le_two_pow_digitsOf (c m : ℕ) (α : ℚ) (p : ℕ) : c * m / α ≤ 2 ^ digitsOf c m α p :=
  (le_two_pow_ceilLog _).trans (pow_le_pow_right₀ one_le_two ((ceilLog_eq _).trans_le (le_max_right ..)))

/-- The digits `digitsOf (10 ^ 6) (m + N) α p` suffice. -/
theorem le_digitsOf {m N p : ℕ} {α : ℚ} {δ : ℝ} (α₀ : 0 < α) (δ₀ : 0 < δ) (δ₁ : δ ≤ 1)
    (le : solverC * log (2 / δ) ≤ N) : 10 ^ 6 / α ≤ 2 ^ digitsOf (10 ^ 6) (m + N) α p := by
  have N_pos : (0 : ℝ) < N := lt_of_lt_of_le (by logs [solverC]) le
  exact le_trans (by logs) (le_two_pow_digitsOf ..)

/-- The number `⌈C ln (2/δ)⌉` of Lemma 20.3, up to the rounding of Appendix B.2, (iii). -/
@[expose] noncomputable def solverCount (δ : ℚ) : ℕ := ⌈solverC * (QL.app (log (2 / δ)) 4 + 2⁻¹ ^ 4)⌉₊

theorem solverCount_mem {δ : ℚ} (h : 0 < δ) (h' : δ ≤ 1) :
    (solverCount δ : ℝ) ∈ Set.Icc (solverC * log (2 / δ)) (2 * (solverC * log (2 / δ))) := by
  have approx := abs_le.1 (app_spec (log (2 / δ)) 4)
  have log_two_le : log 2 ≤ log (2 / δ) := by logs
  constructor <;> logs [solverCount, solverC]

theorem solverCount_le {δ : ℚ} (h : 0 < δ) (h' : δ ≤ 1) : solverCount δ ≤ 2 * solverC * Nat.size ⌈2 / δ⌉₊ := by
  have log_le : log (2 / δ) ≤ Nat.size ⌈2 / δ⌉₊ := by logs
  logs [(solverCount_mem h h').2]

variable {Γ : Ctx} {n k m q p N a o : Γ.ι → ℕ} {α δ γ : Γ.ι → ℚ}

theorem polyU_digitsOf (c : ℕ) (hm : PolyU Γ m) (hα : Poly Γ α) (hp : PolyU Γ p) :
    PolyU Γ fun i => digitsOf c (m i) (α i) (p i) := by poly [digitsOf]

theorem polyU_solverCount (hδ : Poly Γ δ) (mem : ∀ i, 0 < δ i ∧ δ i ≤ 1) : PolyU Γ fun i => solverCount (δ i) := by
  have quotient : Poly Γ fun i => 2 / δ i := by poly
  have approx : PolyA Γ fun i => QL.app (log (2 / δ i : ℝ)) :=
    ((PolyA.ofNat 2).div (.invRat hδ)).log (fun i => by have := (mem i).1; positivity)
      (by poly)
  have value := Poly.approx approx (.const (UnaryNumber.mk 4))
  exact .of_bd ((Poly.const (solverC : ℚ)).rat_mul (value.rat_add (.const _))).rat_natCeil
    (((PBd.const (2 * solverC)).mul quotient.rat_natCeil.un_size.bd).of_le fun i => solverCount_le (mem i).1 (mem i).2)

/-! ## Tests that run a circuit once -/

/-- The units `T i` call a circuit with `a` input and `o` output bits at most once, need one copy of its advice, and
are computed in polynomial time. -/
structure Once [HMode] [Phase] (Γ : Ctx) (a o : Γ.ι → ℕ) {a' : Γ.ι → ℕ} (T : ∀ i, HUnit (a' i) 1) : Prop where
  len : PolyU Γ a'
  poly : Poly Γ T
  cost : PBd Γ fun i => (T i).cost
  wf : ∀ i, (T i).WF (a i) (o i)
  calls : ∀ i, (T i).calls ≤ 1
  regs : ∀ i, (T i).r = 1

/-- Moreover, the circuit is not inverted, and the other gates are classical. -/
structure Once.Classical [HMode] [Phase] (Γ : Ctx) (a o : Γ.ι → ℕ) {a' : Γ.ι → ℕ} (T : ∀ i, HUnit (a' i) 1) : Prop
    extends Once Γ a o T where
  chain : ∀ i, (T i).Chain 1

theorem Once.Classical.le [HMode] [Phase] {Δ : Ctx} {a' : Γ.ι → ℕ} {T : ∀ i, HUnit (a' i) 1}
    (h : Once.Classical Γ a o T) {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) :
    Once.Classical Δ (fun j => a (φ j)) (fun j => o (φ j)) fun j => T (φ j) :=
  ⟨⟨h.len.le hφ, h.poly.le hφ, h.cost.le hφ, fun _ => h.wf _, fun _ => h.calls _, fun _ => h.regs _⟩,
    fun _ => h.chain _⟩

/-- The circuits `T i` are written down in the line `line`, and an algorithm is applied to them as tests. -/
theorem Realized.viaTest [HMode] [Phase] {a' : Γ.ι → ℕ} {T : ∀ i, HUnit (a' i) 1} (hT : Once.Classical Γ a o T)
    {B : Γ.ι → Construction} (builds : ∀ i, Builds (a i) (o i) (B i) (T i)) [Among] {I Y : Γ.ι → Type}
    [∀ i, Enc (I i)] [∀ i, Enc (Y i)] {A : ∀ i, Printed (Y i)}
    {G : ∀ i, (RandomFunction (I i) fun _ => Bool) → PMF (Y i) → Prop} (line : List ℕ)
    (h : ∀ {v : Γ.ι → BinaryTree}, Poly Γ v → let Δ := Γ.ext _ fun i x => x = v i
      PolyU Δ (a' ·.1) → Realized Δ (a' ·.1) (fun _ => 1) (A ·.1) fun p β => G p.1 (β.test (I p.1))) :
    Realized Γ a o (fun i => (A i).afterChain line 1 (B i)) fun i β =>
      G i (((T i).box (hT.wf i) β).test (I i)) :=
  (Realized.afterChain_reading builds hT.poly hT.cost hT.wf hT.chain line (G := fun i β => G i (β.test (I i)))
    fun record ins _ => h record ins).imp fun _ does =>
    does.imp fun i _ _ ⟨_, _, emb, good⟩ => emb.test (I := I i) ▸ good

private theorem parse_padTo {k m q p a : ℕ} {y : Query k m q p} (fit : (bitsOf y).length ≤ a) :
    BinaryTree.parse (.ofFn (padTo a (bitsOf y))) = enc y := by
  rw [ofFn_padTo fit, bitsOf_eq, BinaryTree.parse_prefixCode_append]

/-- A test that runs a circuit once is a circuit without measurements that contains one copy of it, on one register of
`a'` bits that holds all inputs. -/
private theorem Tester.exists_test [HMode] [Phase] {τ} (hΓ : (QCtx.of Γ).Ok) (hτ : Tester Γ k m q p a o τ)
    {a' : Γ.ι → ℕ} (ha' : PolyU Γ a') (fit : ∀ i (y : Query (k i) (m i) (q i) (p i)), (bitsOf y).length ≤ a' i) :
    ∃ T : ∀ i, HUnit (a' i) 1, Once.Classical Γ a o T ∧
      (∀ i τ', τ' (a i) = τ i → Builds (a i) (o i) (testOf τ') (T i)) ∧
      ∀ i wf (β : HBox (a i) (o i)) (U : Test (k i) (m i) (q i) (p i)),
        (∀ y, (τ i y).Dist (runsLaws β) (U.law y)) → ∀ y, Test.law (((T i).box wf β).test _) y = U.law y := by
  have small : Small Γ (fun i => Query (k i) (m i) (q i) (p i)) fun _ _ => True :=
    .of_le ha'.bd fun i y _ => (leafCount_le_length_bitsOf y).trans (fit i y)
  obtain ⟨T, hT, cost, spec⟩ := hτ.swift.exists_chainUnit (code := fun i y => padTo (a' i) (bitsOf y))
    (post := fun _ b _ => b) hΓ small hτ.ha hτ.ho (.un_const 1) ha' (.un_const 1)
    (fun _ _ bits => bits.ofFn_fun.val_parse.of_enc fun _ => parse_padTo (fit ..)) (.fun_const (.fin (.const _)) .var)
  have runs i y : (τ i y).total (runsAns (o i)) 1 ≤ (1 : ℕ) := mod_cast hτ.runs i y
  have once : Once Γ a o T := ⟨ha', hT, cost, (spec · |>.wf),
    fun i => (congrArg List.length (spec i).chain.flags).le, (spec · |>.chain.regs)⟩
  refine ⟨T, ⟨once, (spec · |>.chain)⟩, fun i τ' e 𝓑 ready => ?_, fun i wf β U hU y => ?_⟩
  · obtain ⟨_, _, ν, _, _, same, row, replays⟩ := (spec i).replays
    exact same ▸ ⟨_, _, Chain.carries ready.good row, rfl, _, .rfl, fit i, _, _, rfl, fun y =>
      e ▸ replays y (· 0) (runs i y) fun _ _ => rfl⟩
  rw [Test.law, HBox.test, ite_eq_left (fit i y), (spec i).law wf β y _ (runs i y) (hU y), PMF.map_comp, PMF.map_comp]
  exact (congrArg (PMF.map · _) (funext fun b => by cases b <;> rfl : _ = id)).trans (PMF.map_id _)

variable [∀ i, NeZero (q i)] (hΓ : (QCtx.of Γ).Ok)
include hΓ

/-- An input register that holds all inputs. -/
private theorem exists_fit (hk : PolyU Γ k) (hm : PolyU Γ m) (hq : Poly Γ q) (hp : PolyU Γ p) :
    ∃ a', PolyU Γ a' ∧ ∀ i (y : Query (k i) (m i) (q i) (p i)), (bitsOf y).length ≤ a' i := by
  have vectors := Small.pi (.fin hm) (Small.pi (.fin hk) (.zmod hq))
  have numbers := Small.pi (.fin hm) (.zmod ((Poly.const 2).nat_pow hp))
  obtain ⟨b, hb, le⟩ : Small Γ (fun i => Query (k i) (m i) (q i) (p i)) fun _ _ => True :=
    (vectors.prod numbers).mono fun _ _ _ => ⟨fun _ _ => trivial, fun _ => trivial⟩
  obtain ⟨a', ha, le'⟩ := hΓ.unary _ ((PBd.const 2).mul hb)
  refine ⟨a', ha, fun i y => le_trans ?_ (le' i)⟩
  have := length_bitsOf y
  have := le i y trivial
  omega

/-! ## Lemma 20.3 -/

/-- P02 Lemma 20.3; P03 Lemma 3.3, as a circuit: for real `α` and every comparison that Appendix B.2, (v), allows and
that is computed in polynomial time, the distinguisher runs the solver once. -/
theorem exists_solverWith_unit [HMode] [Phase] (ha : PolyU Γ a) (ho : PolyU Γ o) (hk : PolyU Γ k) (hm : PolyU Γ m)
    (hN : PolyU Γ N) (hq : Poly Γ q) (hp : PolyU Γ p) {p' : Γ.ι → ℕ} (hp' : PolyU Γ p') {α : Γ.ι → ℝ}
    {test : ∀ i, Query (k i) (N i) (q i) (p' i) → (Fin (k i) → ZMod (q i)) → Bool}
    (near : ∀ i, ChangeCos (α i) (test i))
    (htest : Poly (Γ.all fun i => Query (k i) (N i) (q i) (p' i) × (Fin (k i) → ZMod (q i))) fun x =>
      test x.1 x.2.1.1 x.2.1.2) :
    ∃ (a' : Γ.ι → ℕ) (T : ∀ i, HUnit (a' i) 1), Once.Classical Γ a o T ∧
      (∀ i, Builds (a i) (o i) (testOf fun a => runSolver (m := m i) a (p i) (test i)) (T i)) ∧
      ∀ i wf (β : HBox (a i) (o i)), (∀ y, Test.law (((T i).box wf β).test _) y =
        (solverWith (β.orc (Query (k i) (m i) (q i) (p i)) _) (test i)).law y) ∧
      ∀ δ : ℝ, 0 < α i → α i < 1 → 0 < δ → δ ≤ 1 → solverC * log (2 / δ) ≤ N i → p i ≤ p' i → 10 ^ 6 / α i ≤ 2 ^ p' i →
        IsSolver (β.orc (Query (k i) (m i) (q i) (p i)) fun _ => Fin (k i) → ZMod (q i)) (α i) δ →
        IsDist (((T i).box wf β).test (Query (k i) (m i + N i) (q i) (p' i))) (α i) (0.8 * δ) := by
  obtain ⟨a', ha', fit⟩ := exists_fit hΓ hk (hm.un_add hN) hq hp'
  obtain ⟨T, once, builds, spec⟩ := (tester_runSolver ha ho hk hm hN hq hp hp' htest).exists_test hΓ ha' fit
  refine ⟨a', T, once, fun i => builds i _ rfl, fun i wf β => ?_⟩
  have law := spec i wf β _ (dist_runSolver β _)
  exact ⟨law, fun δ α₀ α₁ δ₀ δ₁ le l₁ l₂ hW =>
    (isDist_congr law).2 (isDist_solverWith α₀ α₁ δ₀ δ₁ hW le l₁ l₂ (near i))⟩

/-- The case of a rational `α`, from which `l` and the threshold are computed. These and the other numbers are
computed once, before the circuit is written. -/
theorem exists_solver_unit [HMode] [Phase] (ha : PolyU Γ a) (ho : PolyU Γ o) (hk : PolyU Γ k) (hm : PolyU Γ m)
    (hN : PolyU Γ N) (hq : Poly Γ q) (hp : PolyU Γ p) {p' : Γ.ι → ℕ} (hp' : PolyU Γ p') (hα : Poly Γ α) :
    ∃ (a' : Γ.ι → ℕ) (T : ∀ i, HUnit (a' i) 1), Once.Classical Γ a o T ∧
      (∀ i, Builds (a i) (o i) (testOf fun a (y : Query (k i) (m i + N i) (q i) (p' i)) =>
        runSolver a (p i) (cosLast (α i)) y) (T i)) ∧ ∀ i wf (β : HBox (a i) (o i)),
      ∀ δ : ℝ, 0 < α i → α i < 1 → 0 < δ → δ ≤ 1 → solverC * log (2 / δ) ≤ N i → p i ≤ p' i → 10 ^ 6 / α i ≤ 2 ^ p' i →
        IsSolver (β.orc (Query (k i) (m i) (q i) (p i)) fun _ => Fin (k i) → ZMod (q i)) (α i) δ →
        IsDist (((T i).box wf β).test (Query (k i) (m i + N i) (q i) (p' i))) (α i) (0.8 * δ) := by
  let v i := ((UnaryNumber.mk (k i), UnaryNumber.mk (m i), UnaryNumber.mk (N i)),
    (q i, UnaryNumber.mk (p i), UnaryNumber.mk (p' i)), cosNumbers (α i))
  have numbers : Poly Γ v := (hk.mk (hm.mk hN)).mk ((hq.mk (hp.mk hp')).mk (poly_cosNumbers hα))
  let Δ := Γ.ext _ fun i x => x = v i
  have known : Poly Δ fun x => v x.1 := Poly.var.congr fun x => x.2.2
  have sizes := known.fst
  have digits := known.snd.fst
  obtain ⟨a', T, once, builds, spec⟩ := exists_solverWith_unit (Γ := Δ) (hΓ.extPar ..) ha.weaken ho.weaken sizes.fst
    sizes.snd.fst sizes.snd.snd digits.fst digits.snd.fst digits.snd.snd (fun x => changeCos_cosLast (α x.1))
    (poly_cosWith sizes.snd.snd.weaken digits.fst.weaken digits.snd.snd.weaken known.snd.snd.fst.weaken
      known.snd.snd.snd.weaken Poly.var.fst Poly.var.snd)
  have first : Γ.Le Δ fun i => ⟨i, v i, rfl⟩ := Ctx.Le.refl.cut (P := fun i x => x = v i) numbers fun _ => rfl
  exact ⟨_, _, once.le first, fun i => builds ⟨i, _, rfl⟩, fun i wf β δ α₀ α₁ δ₀ δ₁ le l₁ l₂ =>
    (spec ⟨i, _, rfl⟩ wf β).2 δ (mod_cast α₀) (mod_cast α₁) δ₀ δ₁ le l₁ (mod_cast l₂)⟩

/-! ## Lemma 23.3 -/

/-- Lemma 23.3 as a circuit, for a solver with advice, any number `p ≥ lg (200 m / α)` of digits and bases `b` that are
computed in polynomial time. -/
theorem exists_gap_unit [HMode] [Phase] (ha : PolyU Γ a) (ho : PolyU Γ o) (hn : PolyU Γ n) (hm : PolyU Γ m)
    (hq : Poly Γ q) (hp : PolyU Γ p) (hγ : Poly Γ γ)
    {b : ∀ i, Query (n i) (m i) (q i) (p i) → RatMatrix (m i + 1) (m i + 1)}
    (hb : Poly (Γ.all fun i => Query (n i) (m i) (q i) (p i)) fun x => b x.1 x.2.1) :
    ∃ (a' : Γ.ι → ℕ) (T : ∀ i, HUnit (a' i) 1), Once.Classical Γ a o T ∧
      (∀ i, Builds (a i) (o i) (testOf fun a y => runTest a (b i y, 0.98 / γ i)) (T i)) ∧
      ∀ i wf (β : HBox (a i) (o i)) (α : ℝ), GapNumbers (n i) (m i) (q i) (γ i) α → 200 * m i / α ≤ 2 ^ p i →
        GapBases (γ i) (b i) → SolvesGap (γ i) (b i) (β.test _) →
        IsDist (((T i).box wf β).test (Query (n i) (m i) (q i) (p i))) α (1 / 4) := by
  obtain ⟨a', ha', fit⟩ := exists_fit hΓ hn hm hq hp
  have tester := tester_runTest (f := fun i y => (b i y, 0.98 / γ i)) ha ho (by poly)
  obtain ⟨T, once, builds, spec⟩ := tester.exists_test hΓ ha' fit
  refine ⟨a', T, once, fun i => builds i _ rfl, fun i wf β α numbers digits bases solves => ?_⟩
  have law := spec i wf β (gapTest (γ i) (b i) (β.test _)) fun _ => dist_runTest β _
  exact (isDist_congr law).2 (isDist_gapTest numbers digits bases solves)

end QL.P02
