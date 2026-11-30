/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Iterate.Finite
public import QL.P02.Q.Chain
public import QL.P02.QFinite.Sample
public import QL.P02.Lwe.Solver
import QL.P02.Decoder.Ideal
import Mathlib.Data.Set.Finite.List

/-! # Paper 2: tests that run a given circuit once, and Lemma 19.4 for algorithms that run such a test -/

public section

namespace QL.P02

open Alg Common

theorem wp_tick_bind {S : Interface} {A : Type} (t : Alg S A) (E f) : (tick.bind fun _ => t).wp E 0 f = t.wp E 0 f :=
  (wp_tick_le.trans (zero_add _).le).antisymm ((zero_add _).ge.trans (le_wp_tick (f := fun _ => t.wp E 0 f)))

section
variable {I γ : Type} [Enc I] {a o : ℕ}

theorem runCircuit_eq (rd : List Bool → Option γ) (x : I) : runCircuit a rd x = runOn a rd x := by
  simp only [runCircuit, runOn, bitsOf_eq]
  rfl

theorem runCircuit_reading [Enc γ] [Dec γ] (x : I) : runCircuit (γ := γ) a Common.reading x = runOn a readOut x :=
  (runCircuit_eq ..).trans (congrArg (runOn a · x) (funext readOut_eq).symm)

theorem dist_runTest (β : HBox a o) (x : I) :
    (runTest a x).Dist (runsLaws β) ((β.test I x).map (· == some true)) := by
  rw [runTest, runCircuit_eq]
  exact (dist_runOn β _ x).map _

end

variable {Γ : Ctx} {k m q p p' N a o r l : Γ.ι → ℕ} {I γ : Γ.ι → Type} [∀ i, Enc (I i)] [∀ i, Enc (γ i)] {x : ∀ i, I i}

/-- `τ i y` answers a run of the test on `y` with at most one run of a circuit with `a` input and `o` output bits. -/
structure Tester (Γ : Ctx) (k m q p a o : Γ.ι → ℕ) (τ : ∀ i, Query (k i) (m i) (q i) (p i) → Alg runsSig Bool) :
    Prop where
  ha : PolyU Γ a
  ho : PolyU Γ o
  swift : Brisk (Γ.all fun i => Query (k i) (m i) (q i) (p i)) (fun x => runsAns (o x.1)) fun x => τ x.1 x.2.1
  asks : ∀ i y, (τ i y).Asks (runsAns (o i)) (·.length = a i)
  runs : ∀ i y, (τ i y).total (runsAns (o i)) 1 ≤ 1

/-- A test that computes the input of the circuit and a bit from its output. -/
theorem tester_runOn {f : ∀ i, Query (k i) (m i) (q i) (p i) → I i} {rd : ∀ i, List Bool → Option (γ i)}
    {g : ∀ i, Query (k i) (m i) (q i) (p i) → Option (γ i) → Bool} (ha : PolyU Γ a) (ho : PolyU Γ o)
    (hf : Poly (Γ.all fun i => Query (k i) (m i) (q i) (p i)) fun x => f x.1 x.2.1)
    (hr : Poly (Γ.ext (fun _ => List Bool) fun _ _ => True) fun p => rd p.1 p.2.1)
    (hg : Poly ((Γ.all fun i => Query (k i) (m i) (q i) (p i)).all fun x => Option (γ x.1)) fun x =>
      g x.1.1 x.1.2.1 x.2.1) :
    Tester Γ k m q p a o fun i y => (runOn (a i) (rd i) (f i y)).bind fun b => .pure (g i y b) where
  ha := ha
  ho := ho
  swift := .bind (.share hf fun input => brisk_runOn ha.weaken⁺ ho.weaken⁺ input
    (hr.feed (f := rd) Ctx.Le.refl.ext⁺ .var fun _ => trivial)) (.pure hg.ofAll)
  asks _ _ := .bind (asks_runOn _ _) fun _ _ => .pure
  runs _ _ := (total_bind_le (y := 0) (total_runOn _ _) fun _ _ => (total_pure _).le).trans_eq (add_zero _)

theorem tester_runTest {f : ∀ i, Query (k i) (m i) (q i) (p i) → I i} (ha : PolyU Γ a) (ho : PolyU Γ o)
    (hf : Poly (Γ.all fun i => Query (k i) (m i) (q i) (p i)) fun x => f x.1 x.2.1) :
    Tester Γ k m q p a o fun i y => runTest (a i) (f i y) := by
  simp only [runTest, runCircuit_eq]
  poly [tester_runOn]

theorem dist_runSolver {k m q p p' N a o : ℕ} [NeZero q] (β : HBox a o) (test) (y : Query k (m + N) q p') :
    (runSolver a p test y).Dist (runsLaws β)
      ((solverWith (β.orc (Query k m q p) fun _ => Fin k → ZMod q) test).law y) := by
  rw [runSolver, runCircuit_reading]
  refine ((dist_runOn β _ _).map _).congr ?_
  simp only [Test.law, solverWith, PMF.map_comp, HBox.orc, readOut_eq]
  exact congrArg (PMF.map · _) (funext fun o => by simp)

theorem tester_runSolver [∀ i, NeZero (q i)]
    {test : ∀ i, Query (k i) (N i) (q i) (p' i) → (Fin (k i) → ZMod (q i)) → Bool}
    (ha : PolyU Γ a) (ho : PolyU Γ o) (hk : PolyU Γ k) (hm : PolyU Γ m) (hN : PolyU Γ N) (hq : Poly Γ q)
    (hp : PolyU Γ p) (hp' : PolyU Γ p')
    (htest : Poly (Γ.all fun i => Query (k i) (N i) (q i) (p' i) × (Fin (k i) → ZMod (q i))) fun x =>
      test x.1 x.2.1.1 x.2.1.2) :
    Tester Γ k (fun i => m i + N i) q p' a o fun i y => runSolver (a i) (p i) (test i) y := by
  simp only [runSolver, runCircuit_reading]
  refine tester_runOn ha ho ?_ (poly_readOut ((PolyDec.pi (.fin hk) (.zmod hq)).weaken) .var) ?_
  · unfold dropTo
    poly
  · have any_eq {A : Type} (o : Option A) (test : A → Bool) : o.any test = o.elim false test := by cases o <;> rfl
    simp only [any_eq]
    refine .option_elim .var (.const false) ?_
    refine htest.feed₂ (f := test) Ctx.Le.refl.ext⁺ ?_ .var fun _ => trivial
    poly

variable {τ : ∀ i, Query (k i) (m i) (q i) (p i) → Alg runsSig Bool}

local_rules [le] Tester

theorem Tester.brisk (h : Tester Γ k m q p a o τ) {Δ : Ctx} {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) {y} (hy : Poly Δ y) :
    Brisk Δ (fun x => runsAns (o (φ x))) fun x => tick.bind fun _ => τ (φ x) (y x) := by poly

theorem Tester.total (h : Tester Γ k m q p a o τ) (i y) :
    (tick.bind fun _ => τ i y).total (runsAns (o i)) 1 ≤ (1 : ℕ) :=
  (wp_tick_bind ..).trans_le ((h.runs i y).trans_eq Nat.cast_one.symm)

theorem follows_runsP [HMode] [Phase] {a o : ℕ} {α : Type} {t : Alg runsSig α}
    (asks : t.Asks (runsAns o) (·.length = a)) : Follows a o (runsP t) (t.subst (Hole.once o)) := by
  refine .calling (ans := runsAns o) (StandsFor.hole_once (β := .idle (a := a))).sure (asks.mono ?_)
  rintro x rfl 𝓑 ready
  have same : List.ofFn (padTo x.length x) = x := List.ext_getElem (by simp) fun k _ hk => by simp [padTo, hk]
  have run := ((HJob.Runs.once ready.good (padTo x.length x)).tries.map List.ofFn).congr (out' := (·.take o)) fun y =>
    List.ext_getElem (by simp [HJob.once]) fun k hk _ => by
      have lt : k < o + x.length := (List.length_take_le .. |>.trans_lt' hk).trans_le (Nat.le_add_right ..)
      simp [padTo, HJob.once, lt]
  rw [same] at run
  exact ⟨_, _, rfl, serves_single (HJob.wf_once o x) run⟩

/-- The runs are runs of the box. -/
theorem does_runsP [HMode] [Phase] [Among] {c : Γ.ι → ℕ} {t : ∀ i, Alg runsSig (γ i)} (ho : PolyU Γ o)
    (time : Brisk Γ (fun i => runsAns (o i)) t) (asks : ∀ i, (t i).Asks (runsAns (o i)) (·.length = a i))
    (runs : ∀ i, (t i).total (runsAns (o i)) 1 ≤ c i) : HDoes Γ a o (fun _ => 1) c (fun i _ => runsP (t i))
      (fun i β μ => ∀ ν, (t i).Dist (runsLaws β) ν → μ = ν) 0 ⊤ HJob.Once :=
  have fast := HFast.runs ho time asks runs
  ⟨_, fast, fun _ => .subst_all (.once_once _), fun i => (follows_runsP (asks i)).among, fun _ _ _ => trivial,
    fun i β _ _ hμ _ hν => (fast.dist_of_within hμ).unique
      (hν.hole_once fun x asked => asks i x (asked.mono (StandsFor.hole_once (β := β)).laws))⟩

/-- A polynomial-time algorithm follows `A` and applies the box at most once to each copy, and so its inverse; the law
of its output satisfies `G`. -/
abbrev Realized [HMode] [Phase] [Among] (Γ : Ctx) (a o : Γ.ι → ℕ) {γ : Γ.ι → Type} [∀ i, Enc (γ i)]
    (A : ∀ i, Printed (γ i)) (G : ∀ i, HBox (a i) (o i) → PMF (γ i) → Prop) : Prop :=
  ∃ c, HDoes Γ a o (fun _ => 1) c (fun i _ => A i) G 0 ⊤ HJob.Once

/-- An object is computed first and kept. -/
theorem Realized.share [HMode] [Phase] [Among] {Γ : Ctx} {a o : Γ.ι → ℕ} {γ δ : Γ.ι → Type} [∀ i, Enc (γ i)]
    [∀ i, Enc (δ i)] {A : ∀ i, Printed (γ i)} {G : ∀ i, HBox (a i) (o i) → PMF (γ i) → Prop} {v : ∀ i, δ i}
    (hv : Poly Γ v) (h : Poly (Γ.ext δ fun i y => y = v i) (fun p => v p.1) →
      Realized (Γ.ext δ fun i y => y = v i) (fun p => a p.1) (fun p => o p.1) (fun p => A p.1) fun p => G p.1) :
    Realized Γ a o A G := by
  obtain ⟨c, h⟩ := h (Poly.var.congr fun p => p.2.2)
  have same : c = fun p => c ⟨p.1, _, rfl⟩ := funext (by rintro ⟨_, _, rfl⟩; rfl)
  exact ⟨fun i => c ⟨i, _, rfl⟩, .share hv (same ▸ h)⟩

section
variable (hΓ : (QCtx.of Γ).Ok) (hr : PolyU Γ r) (hl : PolyU Γ l)
variable [HMode] [Phase]
include hΓ hr hl

/-- Lemma 19.4, with an output register that holds all outputs. -/
theorem exists_chain_unit
    {j : Γ.ι → ℕ} {u : ∀ x : (Γ.all fun i => Coset (r i) (l i)).ι, Alg runsSig (Coefficients (r x.1))}
    (ha : PolyU Γ a) (ho : PolyU Γ o) (hj : PolyU Γ j)
    (hu : Brisk (Γ.all fun i => Coset (r i) (l i)) (fun x => runsAns (o x.1)) u)
    (runs : ∀ x, (u x).total (runsAns (o x.1)) 1 ≤ j x.1) :
    ∃ (w : Γ.ι → ℕ) (U : ∀ i, HUnit (r i * l i) (r i * w i)), PolyU Γ w ∧ Poly Γ U ∧ (PBd Γ fun i => (U i).cost) ∧
      ∀ i, (U i).WF (a i) (o i) ∧ (U i).Chain (j i) ∧
        (U i).Simulates (a i) (o i) (j i) (vecBits _) (coefOf _ _) (fun c => u ⟨i, c, trivial⟩) ∧
        ∀ wf (β : HBox (a i) (o i)) c μ, (u ⟨i, c, trivial⟩).Dist (runsLaws β) μ →
          (boxDecoder ((U i).box wf β)).law c = μ := by
  obtain ⟨w, hw, fits⟩ := exists_width hΓ hr hl hu.feas.small
  obtain ⟨U, spec⟩ := exists_chain_decoder₀ hΓ hr hl hw ha ho hj hu runs fits
  exact ⟨w, U, hw, spec⟩

/-- Lemma 19.4 for an algorithm that runs the test. -/
theorem Tester.exists_unit (hτ : Tester Γ k m q p a o τ)
    {u : ∀ x : (Γ.all fun i => Coset (r i) (l i)).ι,
      Alg (testSig (k x.1) (m x.1) (q x.1) (p x.1)) (Coefficients (r x.1))} (hu : Brisk _ (fun _ => ⊤) u) :
    ∃ (w : Γ.ι → ℕ) (U : ∀ i, HUnit (r i * l i) (r i * w i)), PolyU Γ w ∧ Poly Γ U ∧ (PBd Γ fun i => (U i).cost) ∧
      ∀ i, (U i).WF (a i) (o i) ∧ (∃ j, (U i).Chain j ∧
      (U i).Simulates (a i) (o i) j (vecBits _) (coefOf _ _) fun c => (u ⟨i, c, trivial⟩).subst (τ i)) ∧
      ∀ wf (β : HBox (a i) (o i)) (T : Test _ _ _ (p i)),
        (∀ y, (τ i y).Dist (runsLaws β) (T.law y)) → ∀ c μ, (u ⟨i, c, trivial⟩).Dist (.one T.law) μ →
          (boxDecoder ((U i).box wf β)).law c = μ := by
  let Δ := Γ.all fun i => Coset (r i) (l i)
  obtain ⟨_, bound, events_le⟩ := hu.events
  obtain ⟨j, hj, le_runs⟩ := exists_unary hΓ bound (small_cos hr hl)
  have fast : Brisk Δ (fun x => runsAns (o x.1)) fun x => (u x).subst fun y => tick.bind fun _ => τ x.1 y := by
    refine hu.subst ?_ (fun _ _ _ _ _ => trivial) fun _ _ => trivial
    exact hτ.brisk Ctx.Le.refl.ext⁺ (@Poly.var Δ (fun x => Query _ _ _ (p x.1)) _ _)
  have runs (x : Δ.ι) : ((u x).subst fun y => tick.bind fun _ => τ x.1 y).total (runsAns (o x.1)) 1 ≤ j x.1 := by
    refine (total_subst_le (ans := ⊤) (p := 1) (fun _ _ _ _ => trivial) fun y _ => hτ.total _ y).trans
      ((count_le_events fun _ => le_rfl).trans ?_)
    exact (events_le x).trans (Nat.cast_le.2 (le_runs _ _ trivial))
  obtain ⟨w, U, hw, hU, cost, spec⟩ := exists_chain_unit hΓ hr hl hτ.ha hτ.ho hj fast runs
  refine ⟨w, U, hw, hU, cost, fun i => ?_⟩
  obtain ⟨wf, chain, ⟨ρ, work, carries, replays⟩, law⟩ := spec i
  refine ⟨wf, ⟨_, chain, ρ, work, carries, fun c v len hv => (replays c v len hv).imp fun _ h => ⟨?_, h.2⟩⟩,
    fun wf β T hT c μ hμ => law wf β c μ (hμ.subst fun y _ f => (wp_tick_bind ..).trans (hT y f))⟩
  rw [shown_subst] at h ⊢
  exact h.1.of_calls fun _ _ _ => .of_tick ⟨fun _ => .inl ⟨rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩⟩

end

/-! ## The decoder `Dec_ω` is given by Lemma 19.4, also for exact real choices `ω` -/

variable [HMode] [Phase] {a o : ℕ}

/-- Lemma 19.4 for an algorithm all of whose executions end: its classical computations are functions of finitely many
bit strings. -/
theorem exists_finitary_unit {r l : ℕ} {u : Coset r l → Alg runsSig (Coefficients r)} (ends : ∀ c, Finitary (u c)) :
    ∃ (j w : ℕ) (U : HUnit (r * l) (r * w)) (wf : U.WF a o), U.Chain j ∧ U.Simulates a o j (vecBits _) (coefOf _ _) u ∧
      ∀ (β : HBox a o) c μ, (u c).Dist (runsLaws β) μ → (boxDecoder (U.box wf β)).law c = μ := by
  choose u' brisk renders using fun c => (ends c).programmed (ans := runsAns o) fun _ => List.finite_length_eq Bool o
  let Γ := Ctx.given fun _ : Unit => ()
  have fast : Brisk (Γ.all fun _ => Coset r l) (fun _ => runsAns o) fun x => u' x.2.1 :=
    .of_finite Set.finite_univ brisk .var fun _ => trivial
  obtain ⟨E, -, events⟩ := fast.events
  obtain ⟨j, hj⟩ := (Set.finite_range fun c => E ⟨(), c, trivial⟩).bddAbove
  obtain ⟨w, U, -, -, -, spec⟩ :=
    exists_chain_unit (Γ := Γ) (.of Poly.given.un_leafCount .sz) (.un_const r) (.un_const l)
    (.un_const a) (.un_const o) (.un_const j) fast fun x =>
      (count_le_events fun _ => le_rfl).trans ((events x).trans (Nat.cast_le.2 (hj ⟨x.2.1, rfl⟩)))
  obtain ⟨wf, chain, ⟨ρ, work, carries, replays⟩, law⟩ := spec ()
  refine ⟨j, _, U (), wf, chain, ⟨ρ, work, carries, fun c v len hv => ?_⟩,
    fun β c μ hμ => law wf β c μ ((renders c).dist hμ)⟩
  exact (replays c v len hv).imp fun _ h => ⟨(renders c).shown _ _ _ _ h.1, h.2⟩

variable {n k k' m q p : ℕ} {K : Type} [Field K] [LinearOrder K] [FloorRing K] [Enc K]

omit [HMode] [Phase] in
/-- A witness: the hypothesis of `Setup.exists_decoderUnit` holds of `runTest`. -/
theorem finitary_runTest (y : Query k m q p) : Finitary (runTest a y) :=
  .bind (.bind (.ask (S := runsSig) _) fun _ _ => .pure _) fun _ _ => .pure _

/-- P02 Section 21: given `ω`, with numbers in any ordered field `K`, `Dec_ω` alternates classical computations on bit
strings with runs of `T`, and Lemma 19.4 gives a decoder for it: the circuit of that lemma with `j` copies of the given
circuit. The test `τ` runs this circuit, for instance `runTest`. -/
theorem Setup.exists_decoderUnit [Among] (P : Setup K n k' q) {τ : Query k m q p → Alg runsSig Bool}
    (hτ : ∀ y, Finitary (τ y)) (l : ℕ) (ϱ : K) (ω : Omega K n k m q) :
    let dec c := ((P.decode p l ϱ ω c).bind fun r => .pure r.1).subst τ
    (∀ c, Programmed (runsAns o) (dec c)) ∧ ∃ (j w : ℕ) (U : HUnit (P.B.length * l) (P.B.length * w)) (wf : U.WF a o),
      U.Chain j ∧ Builds a o (decoderOf j dec) U ∧ ∀ (β : HBox a o) (T : Test k m q p),
        (∀ y, (τ y).Dist (runsLaws β) (T.law y)) → (boxDecoder (U.box wf β)).law = P.decLaw T l ϱ ω := by
  intro dec
  have ends c : Finitary (dec c) := .subst (.bind (P.finitary_decode l ϱ ω c) fun _ _ => .pure _) hτ
  obtain ⟨j, w, U, wf, chain, simulates, law⟩ := exists_finitary_unit (a := a) (o := o) ends
  refine ⟨fun c => (ends c).programmed fun _ => List.finite_length_eq Bool o, j, w, U, wf, chain,
    simulates.builds.among, fun β T hT => funext fun c => ?_⟩
  obtain ⟨μ, hμ, -, law_eq⟩ := P.dist_decode T l ϱ ω c
  exact (law β c _ ((hμ.map _).subst fun y _ => hT y)).trans law_eq

/-- A witness: these circuits are decoders as the exact form of Proposition 22.2 asks for them. -/
theorem exists_chainDecoders [Among] [Enc ℝ] (I : Iter ℝ n) {τ : Query k m q p → Alg runsSig Bool}
    (hτ : ∀ y, Finitary (τ y)) :
    ∃ (j w : ℕ → ℝ → Omega ℝ n k m q → ℕ) (U : ∀ l ϱ ω, HUnit (I.B.length * l) (I.B.length * w l ϱ ω))
      (wf : ∀ l ϱ ω, (U l ϱ ω).WF a o), (∀ l ϱ ω, (U l ϱ ω).Chain (j l ϱ ω)) ∧ ∀ (β : HBox a o) (T : Test k m q p),
        (∀ y, (τ y).Dist (runsLaws β) (T.law y)) → ∀ l ϱ ω,
          (boxDecoder ((U l ϱ ω).box (wf l ϱ ω) β)).law = (I.setup q).decLaw T l ϱ ω := by
  choose j w U wf chain _ law using fun l ϱ ω => ((I.setup q).exists_decoderUnit (a := a) (o := o) hτ l ϱ ω).2
  exact ⟨j, w, U, wf, chain, fun β T hT l ϱ ω => law l ϱ ω β T hT⟩

end QL.P02
