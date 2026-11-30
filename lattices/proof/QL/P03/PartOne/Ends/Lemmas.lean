/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.PartOne.Ends.Basic
public import QL.P03.PartOne.Written
public import QL.P03.PartOne.Classical
import QL.P03.ExtrapolateWeights
import QL.Num.Logs.Basic

/-! # Paper 3, Propositions 11.4, 11.7, Lemma 11.6 and the first algorithm of Theorem 5.1 on the trusted machine -/

public section

namespace QL.P03

open Alg QL.Common Real
open scoped ENNReal NNReal

variable (G : Type) [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Gates.Turned G]

/-! ## The closings -/

section
variable {ι : Type} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] {n p : ι → ℕ}
  {x : ∀ i, α i}

/-- What is told is not needed. -/
private theorem le_told {κ : Type} (u : κ → ℕ) (φ : κ → ι) : (told u fun z => x (φ z)).Le (told 0 x) φ := by poly

/-- One program for two texts; a bit of the input chooses. -/
private theorem brisk_parts {S : ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {γ : Bool × ι → Type} [∀ z, Enc (γ z)] {t : ∀ z, Alg (S z.2) (γ z)}
    (first : Brisk (told 0 x) ans fun i => t (true, i)) (second : Brisk (told 0 x) ans fun i => t (false, i)) :
    Brisk (told 0 fun z : Bool × ι => (z.1, x z.2)) (fun z => ans z.2) t := by
  have given : Poly (told 0 fun z : Bool × ι => (z.1, x z.2)) fun z => (UnaryNumber.mk 0, z.1, x z.2) := .given
  have known (b : Bool) : (told 0 fun i => (b, x i)).Le (told 0 x) id :=
    have given : Poly (told 0 fun i => (b, x i)) fun i => (UnaryNumber.mk 0, b, x i) := .given
    (given.fst.mk given.snd.snd).le_given
  refine (Feas.dite (R := fun z : Bool × ι => z.1 = true) (f := fun z _ => t z) (g := fun z _ => t z) (by poly)
    (.of_surjective (fun i => ⟨(true, i), rfl⟩) ?_ (first.le (known true)))
    (.of_surjective (fun i => ⟨(false, i), Bool.false_ne_true⟩) ?_ (second.le (known false)))).congr
    fun _ => by split <;> rfl
  · rintro ⟨⟨_ | _, i⟩, eq⟩
    exacts [absurd eq Bool.false_ne_true, ⟨i, rfl⟩]
  · rintro ⟨⟨_ | _, i⟩, ne⟩
    exacts [⟨i, rfl⟩, absurd rfl ne]

omit [Gates.Turned G] in
/-- CLOSING for an algorithm with coherent calls to a distinguisher, whose jobs have the gates of `G`. Jobs that read
`y` from a register are handed over as circuits that do so. -/
theorem exists_withCalls [Letters G] [Gates.Equipped G] {N c : ι → ℕ} {t : ∀ i, Alg holeSig (γ i)}
    (h : HFast (told 0 x) (mode := HMode.all.gates G) (ph := .none) (fun i => n i * p i) (fun _ => 1) N c t) :
    ∃ᵈ (s : Made) (e : ℕ), (∀ i A W Φ,
      @Follows _ (n i * p i) 1 (HMode.all.gates G) .none A (t i) (.only (Letters.env G)) →
      (∀ β : HBox (n i * p i) 1, β.Plain → β.env = Letters.env G → ∀ μ,
        ((t i).bind fun y => .pure (some y)).Dist (holeLaws β) μ → Φ (boxLaw (p i) β) μ) →
      (∀ D, IsTest D (n i * p i) → ∀ Ψ, s.oalg.Coherent 0 (x i) D (c i) (N i * (bitSize (x i) + 2) ^ e) Ψ G →
        ∀ E, s.oalg.Asks 0 (x i) (D.spec G) E → W D (N i * (bitSize (x i) + 2) ^ e) E Ψ) →
      WithCalls G s.oalg e (p i) (x i) A (c i) (N i) W Φ) ∧
      (∀ i (D : Common.QuantumCircuit G), IsTest D (n i * p i) → s.oalg.Executes 0 (x i) (fun T => T.qubits * 2 + 1)
        (((t i).bind fun y => .pure (some y)).subst (Hole.trusted · G)) ∧ ∀ ok : Template G → Prop,
          ((t i).Asks holeAns fun J => ok (J.template G)) →
            s.oalg.Asks 0 (x i) (D.spec G) fun l => ∀ S ∈ l, ok S) ∧
      ∃ T : HReader → Reading G, ∀ i (ρs : List HReader) y, (t i).Lists (ρs.map (·.job y)) →
        ∀ D : Common.QuantumCircuit G, IsTest D (n i * p i) →
          s.oalg.Asks 0 (x i) (D.spec G) (· = (ρs.map T).reverse.map (·.on y)) := by
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  let κ := Σ i, {D : Common.QuantumCircuit G // IsTest D (n i * p i)}
  have total := (h.bind (N' := fun _ => 0) (c' := fun _ => 0) (k := fun _ y => .pure (some y))
    (.free Poly.var.some)).le (le_told (x := x) 0 (Sigma.fst : κ → ι))
  have fast : HFast _ (fun z : κ => z.2.1.inputQubits) (fun z : κ => z.2.1.outputQubits) _ _ _ :=
    ⟨total.brisk, fun z => by simpa only [z.2.2.ins, z.2.2.out] using total.wf z, total.calls, total.cost⟩
  obtain ⟨s, e, called, asked, T, handed⟩ := exists_exactly fast (·.2.2.wf)
  refine ⟨s, e, fun i A W Φ follows law out D acc test tests => ?_, fun i D test =>
    ⟨(asked ⟨i, D, test⟩).1.executes,
    fun ok asks => (asked ⟨i, D, test⟩).2 ok (asks.bind fun _ _ => .pure)⟩, T,
    fun i ρs y lists D test => handed ⟨i, D, test⟩ ρs y (lists.first fun _ => .pure) _⟩
  obtain ⟨⟨μ, exact, coherent⟩, printed⟩ := called ⟨i, D, test⟩
  replace out := out D test
  obtain ⟨a, o, w, l⟩ := D
  obtain ⟨wf, rfl : a = _, rfl : o = _⟩ := test
  obtain rfl : acc = boxLaw (p i) (Common.QuantumCircuit.box _ wf (Common.QuantumCircuit.blank _) (Letters.env G)) :=
    (tests.eq ⟨wf, rfl, rfl⟩ _).trans (funext fun y => hbit_ofFn ..)
  intro N
  refine and_assoc.1 ⟨(fun calls => ⟨calls, out _ calls⟩) ?_,
    printed _ (follows.within fun serves => serves.bind fun _ _ => .pure _)⟩
  exact ⟨coherent.runs.imp fun _ e => e ▸ law _ (Common.QuantumCircuit.plain_box wf _) rfl μ exact, coherent.calls,
    coherent.size⟩

omit [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Gates.Turned G] in
/-- The steps of the template that are not gates are the calls, tests and exchanges of the job. -/
private theorem others_template [Spelling G] (J : HJob) : (J.template G).others = J.calls + J.gates.tests := by
  have on {ι κ ρ σ : Type} (C : HCirc ι ρ) (e : ι → κ) (f : ρ → σ) :
      (C.on e f).unroll.countP (!·.regs.isEmpty) = C.unroll.countP (!·.regs.isEmpty) := by
    rw [HCirc.countP_regs, HCirc.countP_regs, HCirc.calls_on]
    exact congrArg (_ + ·) (HCirc.tests_on e f)
  have written (J : HJob) : (J.written G).others = J.gates.unroll.countP (!·.regs.isEmpty) := by
    rw [Template.others, HJob.steps_written]
    induction J.gates.unroll with
    | nil => rfl
    | cons g l ih =>
      rw [List.flatMap_cons, List.countP_append, ih, ← List.singleton_append, List.countP_append]
      cases g <;> simp [HGate.steps, HGate.regs, Expand.isOther]
  exact (written _).trans ((on ..).trans (HUnit.countP_regs_expand.trans ((on ..).trans HCirc.countP_regs)))

omit [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Gates.Turned G] in
/-- A job with at least `T` calls, `O(T)` calls and tests, one register and `T m` steps. -/
private theorem sparse_template [Spelling G] {J : HJob} {T m b : ℕ} (pos : 1 ≤ T) (many : T ≤ J.calls)
    (few : J.calls + J.gates.tests ≤ 4 * T) (regs : J.r = 1) (cost : J.cost ≤ T * m) (le : 3 * m ≤ b) :
    (J.template G).Sparse T b :=
  have size : 3 * J.cost ≤ T * b :=
    calc _ ≤ 3 * (T * m) := by gcongr
      _ = T * (3 * m) := mul_left_comm ..
      _ ≤ T * b := by gcongr
  ⟨pos, many.trans_eq HJob.calls_template.symm, (others_template G J).trans_le few,
    (HJob.r_template.trans regs).trans_le pos, HJob.size_template_le.trans size⟩

/-- The law `μ` is possible for the output of `t` if the calls are answered with the help of the distinguisher `D`. -/
structure Possibly {n : ℕ} {γ : Type} (t : Alg (meanSig n) γ) {p : ℕ} (D : Grid p n → PMF Bool) (μ : PMF (Option γ)) :
    Prop where
  out : ∀ o ∈ μ.support, ∃ y, o = some y ∧ t.Out meanAns y
  fails (P : Option γ → Prop) : μ.toOuterMeasure {o | P o} ≤ t.prob (meanTask p D).laws (P <| some ·)

/-- The data of the two algorithms: the one that runs `𝒟`, the one that makes coherent calls, the degree for the size of
its circuits, the further numbers of a record, the host that writes the circuits out, and its front. -/
abbrev TwinData : Type := ((Tape.Source × ℕ) × ℕ) × Made × ℕ × ℕ × (BinaryTree × ℕ × ℕ × ℕ) × Play.Herald × ℕ

/-- The two algorithms. -/
@[expose] def TwinData.twin : TwinData → Twin
  | (runner, caller, e, l, host, front) =>
    ⟨.ofSource runner, caller.oalg, Expand.unrollerPer l host caller.oalg front, e, l⟩

/-- Witness (non-vacuity): there are a bound for the time and an oracle on words, so that something is said. -/
theorem not_runsFor_bot {α γ I : Type} {O : I → Type} [Enc α] [Enc γ] [Enc I] [∀ y, Enc (O y)] [Enc.Injective I]
    [∀ y, Enc.Injective (O y)] (P : BitwiseOracleProgram) (N : ℕ) (x : α) (w : ℕ) (L : OracleClass I O) :
    ¬RunsFor (γ := γ) P N x w L ⊥ :=
  fun ⟨total, run⟩ =>
    have ⟨K, hK⟩ := exists_obeys L (h := total) (64 * w)
    have ⟨_, _, no, _⟩ := (run _ le_rfl).2 K hK
    no

/-- CLOSING for a text whose calls ask for means. If the jobs for its calls read what varies from a register that holds
`y`, then so do the circuits that are handed over. -/
theorem exists_twin {ε₀ : ι → ℚ} {R c : ι → ℝ} {t : ∀ i, Alg (meanSig (n i)) (γ i)}
    (ht : Brisk (told 0 x) (fun _ => meanAns) t) (hn : PolyU (told 0 x) n) (hp : PolyU (told 0 x) p)
    (hε : Poly (told 0 x) ε₀) (uses : ∀ i, Uses (t i) (ε₀ i) (R i) (c i)) :
    ∃ᵈ d : TwinData, (∃ (Z : Glue G) (width : _) (_ : P02.Turns), ∀ i Φ, (∀ D μ, Possibly (t i) D μ → Φ D μ) →
      d.twin.Estimates Z width (p i) (x i) (t i) (ε₀ i) (R i) (c i) Φ) ∧
      ∃ (S : ∀ n, ℕ → (Est n × ℚ × ℚ) × ℕ → HReader) (T : HReader → Reading G),
        ∀ i (l : List ((meanSig (n i)).Query × HReader)) y, (t i).Lists (l.map (·.1)) →
          (∀ c ∈ l, c.2.job y = (S _ (p i) (outline c.1)).job (bitsOf (c.1.1.w, c.1.1.kind))) →
          ∀ D : Common.QuantumCircuit G, IsTest D (n i * p i) → d.twin.P₂.Asks 0 (x i) (D.spec G)
            (· = ((l.flatMap fun c => .replicate (reps c.1.2.2) c.2).map T).reverse.map (·.on y)) := by
  have known : (untoldCtx 0 x).Le (told 0 x) fun i => i := ((Poly.un_const 0).mk poly_untold).le_given
  obtain ⟨runner, carries⟩ := PerRun.exists_runner (time_meanC (ht.le known) (hp.le known)) fun i =>
    (uses i).runs_meanC_le.trans (ENNReal.ofReal_le_natCast.2 (Nat.le_ceil _))
  obtain ⟨_, _, τ, W, worded⟩ := Gates.Turned.exists_words (G := G)
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  have built := built_of_worded worded
  have tests : Fact HMode.allow := ⟨trivial⟩
  obtain ⟨r, hr⟩ := exists_meanQ
  have fast := (hr.subst ht hn hp uses).mono (N' := fun i => ⌈c i⌉₊ + 1) (.const 1) (fun _ => by omega) fun _ => le_rfl
  obtain ⟨S, jobs⟩ := hr.jobs
  have repeated i (l : List ((meanSig (n i)).Query × HReader)) y (lists : (t i).Lists (l.map (·.1)))
      (same : ∀ c ∈ l, c.2.job y = (S _ (p i) (outline c.1)).job (bitsOf (c.1.1.w, c.1.1.kind))) :
      ((t i).subst (r (n i) (p i))).Lists ((l.flatMap fun c => .replicate (reps c.1.2.2) c.2).map (·.job y)) := by
    convert lists.subst (jobs _ (p i)) using 1
    rw [List.map_flatMap, List.flatMap_map]
    exact List.flatMap_congr fun c hc => List.map_replicate.trans (congrArg _ (same c hc))
  obtain ⟨caller, e, closed, asked, T, handed⟩ := exists_withCalls G fast
  obtain ⟨m, hm, sparse⟩ := hr.sparse_subst ht hn hp uses
  obtain ⟨d, -, hd⟩ := ((PBd.const 3).mul hm).exists_le_base 0
  obtain ⟨l, narrow⟩ := Expand.exists_narrow (G := G)
  obtain ⟨w, s, out⟩ := Expand.exists_unrollsPerCall (γ := γ) (narrow.mono (Nat.le_add_right l (caller.e + 1)))
    caller.oalg (Nat.lt_add_left _ caller.e.lt_succ_self) d
    (((Poly.const 2).nat_pow (lgT.polyU hε)).le given_le_told)
  have small i : 3 * m i ≤ ((bitsOf (x i)).length + 2) ^ d := by
    have pos : 0 < (bitsOf (x i)).length := (BinaryTree.size_pos _).trans_le (leafCount_le_length_bitsOf (x i))
    exact hd i _ (by omega) ((size_told_lt (x i)).trans_eq (one_mul _).symm)
  have templates i : ((t i).subst (r (n i) (p i))).Asks holeAns fun J =>
      ∃ T ≤ 2 ^ lgT (ε₀ i), (J.template G).Sparse T (((bitsOf (x i)).length + 2) ^ d) :=
    (sparse i).2.mono fun J ⟨T, less, many, few, regs, pos, cost⟩ =>
      ⟨T, less, sparse_template G pos many few regs cost (small i)⟩
  refine ⟨(runner, caller, e, l + (caller.e + 1), w, s), out.imp fun Z => .imp fun width out => ⟨τ, fun i Φ hΦ => ?_⟩,
    S, T, fun i l y lists same => handed i _ y (repeated i l y lists same)⟩
  refine ⟨fun D => (carries i).runs _ D _ le_rfl fun μ below => ?_, (carries i).executes,
    closed i _ _ Φ ?_ ?_ fun D test _ coherent => ?_⟩
  · refine hΦ D μ ⟨fun o ho => ?_, fun P => (below.le_prob P).trans ((uses i).prob_meanC_le D _)⟩
    obtain ⟨y, out, rfl⟩ := below.out ho
    exact ⟨y, rfl, (out_subst.1 out).mono fun q y o _ => sure_meanC q y o⟩
  · exact .calling (ans := meanAns) (fun q y o _ => hr.sure _ _ q y o) fun q _ => hr.follows _ _ q
  · intro β plain env μ law
    refine hΦ _ μ ⟨fun o ho => ?_, fun P => (law.below.le_prob P).trans (hr.prob_subst plain _ _ env)⟩
    obtain ⟨y, out, rfl⟩ := law.out ho
    exact ⟨y, rfl, (out_subst.1 (out.mono holeAns_of_laws)).mono fun q y o _ => hr.sure _ _ q y o⟩
  · exact out i test.wf coherent (asked i D test).1 ((spends_trusted fun _ => _).trans (sparse i).1)
      Nat.one_le_two_pow ((asked i D test).2 _ (templates i))

omit [Gates.Lawful G] [Gates.Turned G] in
/-- The circuits are the same for all targets of one size. -/
private theorem oblivious_of {α τ : Type} [Enc α] [Enc τ] {P : PolyOracleProgram} {a : ℕ} {x : τ → α}
    {F : τ → List (Reading G)} (same : ∀ t t', leafCount t = leafCount t' → F t = F t')
    (asks : ∀ t (D : Common.QuantumCircuit G), IsTest D a →
      P.Asks 0 (x t) (D.spec G) (· = (F t).map (·.on (bitsOf t)))) : Oblivious G P a x := by
  have factors : F.FactorsThrough fun t => (bitsOf t).length := fun t t' e => same t t' <|
    Nat.eq_of_mul_eq_mul_left two_pos ((length_bitsOf t).symm.trans ((congrArg (· + 1) e).trans (length_bitsOf t')))
  exact ⟨Function.extend _ F fun _ => [], fun t => (factors.extend_apply _ t).symm ▸ asks t⟩

end

private theorem Possibly.le_pr {n p : ℕ} {γ : Type} {t : Alg (meanSig n) γ} {D : Grid p n → PMF Bool} {μ}
    (h : Possibly t D μ) {ε' : ℝ} {good : γ → Prop} (nonneg : 0 ≤ ε')
    (fails : t.prob (meanTask p D).laws (¬good ·) ≤ .ofReal ε') : 1 - ε' ≤ μ.prob {o | ∃ y ∈ o, good y} := by
  have bad : μ.prob {o | ∃ y ∈ o, good y}ᶜ ≤ ε' :=
    ENNReal.toReal_le_of_le_ofReal nonneg ((h.fails fun o => ¬∃ y ∈ o, good y).trans (by simpa using fails))
  linarith [μ.pr_compl {o | ∃ y ∈ o, good y}]

/-! ## Proposition 11.4 -/

/-- The data and the error bounds. -/
structure EstIn : Type where
  (n p : ℕ)
  B : RatMatrix n n
  τ2 : ℚ
  (J hψ : ℕ)
  ψ : Rep ℚ n
  (ε ε' : ℚ)
  site : Site B τ2 J hψ ψ
  errs : Errs ε ε'

/-- With the vectors and the target. -/
private structure FullIn extends EstIn where
  w₀ : Fin ψ.k → ℚ
  m : ℕ
  w : Fin m → Fin ψ.k → ℚ
  g : Bool
  t : Fin ψ.k → ℚ

/-- With another target. -/
private abbrev FullIn.at (x : FullIn) (t : Fin x.ψ.k → ℚ) : FullIn := { x with t }

/-- How they are given. -/
private abbrev FullIn.data (x : FullIn) :=
  ((x.B, x.τ2, x.ψ), (UnaryNumber.mk x.p, UnaryNumber.mk x.J, UnaryNumber.mk x.hψ), (x.ε, x.ε'), (x.w₀, x.w), x.g, x.t)

/-- The number that bounds the sizes in (Precision). -/
private abbrev EstIn.size (x : EstIn) (m : ℕ) : ℕ := precSize m x.p x.hψ x.J x.ε x.ε'

section
variable {κ : Type} (x : κ → EstIn) (m : κ → ℕ)

/-- The situation in which `precSize` is the size. -/
private abbrev sized : Ctx := ⟨κ, fun _ => .nil, fun z => (x z).size (m z) - 2⟩

private theorem pbd_sized : PBd (sized x m) m ∧ PBd (sized x m) (x · |>.p) ∧ PBd (sized x m) (x · |>.hψ) ∧
    PBd (sized x m) (x · |>.J.size) ∧ LogBd (sized x m) (x · |>.ε) ∧ LogBd (sized x m) (x · |>.ε') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact PBd.sz.of_le fun _ => by simp only [precSize]; omega

variable {x m}

/-- The outputs are small. -/
private theorem exists_mostly {γ : κ → Type} [∀ z, Enc (γ z)] {t : ∀ z, Alg (meanSig (x z).n) (γ z)}
    (small : Small (sized x m) γ fun z => (t z).Out meanAns) : ∃ᵈ d₀ : ℕ, ∀ d, d₀ ≤ d → ∀ z D μ good,
      Possibly (t z) D μ → (t z).prob (meanTask (x z).p D).laws (¬good ·) ≤ .ofReal (x z).ε' →
      Mostly ((x z).size (m z) ^ d) (x z).ε' good μ := by
  obtain ⟨b, hb, le⟩ := small
  refine ((PBd.const 2).mul hb).exists_le.imp fun d₀ bound d large z D μ good possible fails =>
    ⟨fun y hy => ?_, possible.le_pr (mod_cast (x z).errs.pos'.le) fails⟩
  obtain ⟨_, ⟨⟩, out⟩ := possible.out _ hy
  have := length_bitsOf y
  have := le z y out
  exact le_trans (by omega) ((bound z).trans (Nat.pow_le_pow_right (Nat.succ_pos _) large))

end

/-- The text of the chosen part. -/
private noncomputable abbrev FullIn.text (x : FullIn) :
    ∀ part : Bool, Alg (meanSig x.n) (Fin (bif part then x.ψ.k else x.m) → ℚ)
  | true => rowEst x.B x.τ2 x.J x.hψ x.ψ x.w₀ x.ε x.ε'
  | false => tiltEst x.B x.τ2 x.J x.hψ x.ψ x.w x.g x.t x.ε x.ε'

/-- The bound for the number of runs. -/
private noncomputable abbrev FullIn.runs (x : FullIn) : Bool → ℝ
  | true => (740 : ℕ) * x.ψ.k ^ 2 / x.ε ^ 2 * log (2 * x.ψ.k / x.ε')
  | false => (740 : ℕ) * x.m ^ 2 * (1 + cJ x.J) ^ 2 / x.ε ^ 2 * log (2 * x.m / x.ε')

/-- The bound for the number of coherent calls. -/
private noncomputable abbrev FullIn.calls (x : FullIn) : Bool → ℝ
  | true => (740 : ℕ) * x.ψ.k * √x.ψ.k / x.ε * log (2 * x.ψ.k / x.ε')
  | false => (740 : ℕ) * x.m * √x.m * (1 + cJ x.J) / x.ε * log (2 * x.m / x.ε')

/-- The accuracy of the means. -/
private noncomputable abbrev FullIn.accuracy (x : FullIn) : Bool → ℚ
  | true => rowErr x.ψ.k x.ε
  | false => tiltErr x.m x.J x.ε

/-- The number of the means. -/
private abbrev FullIn.means (x : FullIn) : Bool → ℕ
  | true => x.ψ.k
  | false => x.m

private theorem FullIn.counts (x : FullIn) :
    ∀ part, Counts (x.text part) (x.means part) (x.accuracy part) x.ε' (x.runs part) (x.calls part)
  | true => (counts_rowEst x.errs).mono (by simp only [FullIn.runs]; logs [x.errs.log_nonneg x.ψ.k]) le_rfl
  | false => by
    refine (counts_tiltEst (m := x.m) x.site.J x.errs).mono ?_ ?_ <;> simp only [FullIn.runs, FullIn.calls] <;>
      logs [x.errs.log_nonneg x.m, x.errs.pos, cJ_pos x.site.J]

/-- The calls of the chosen part, each with the job `S` for its outline; in part (b) the string of the vectors ends with
the target. -/
private noncomputable def FullIn.readers (x : FullIn) (S : (Est x.n × ℚ × ℚ) × ℕ → HReader) :
    Bool → List ((meanSig x.n).Query × HReader)
  | true => (List.finRange x.ψ.k).map fun i =>
    let μ₀ i := (x.ψ.gram x.B x.τ2).mulVec (gsCoef (x.ψ.gram x.B x.τ2) i)
    let q := (rowQuery x.B x.τ2 x.J x.hψ x.ψ x.w₀ x.ε μ₀ i, rowErr x.ψ.k x.ε, x.ε' / x.ψ.k)
    (q, (S (outline q)).fixed (bitsOf (q.1.w, q.1.kind)))
  | false => (List.finRange x.m).map fun i =>
    let q := (tiltQuery x.B x.τ2 x.J x.hψ x.ψ x.w x.g x.t x.ε i, tiltErr x.m x.J x.ε, x.ε' / x.m)
    (q, (S (outline q)).after (true :: bitsOf (x.w i) ++ [true, true, false, false, true] ++ bitsOf x.g))

private theorem FullIn.lists (x : FullIn) (S) : ∀ part, (x.text part).Lists ((x.readers S part).map (·.1))
  | true => by
    rw [readers, List.map_map, List.map_eq_flatMap]
    exact .step_bind (.step_bind (.step_bind (.first (.tab fun _ => .ask) fun _ => .step)))
  | false => by
    rw [readers, List.map_map, List.map_eq_flatMap]
    exact .first (.tab fun _ => .ask) fun _ => .step

private theorem FullIn.job_readers (x : FullIn) (S) : ∀ part, ∀ c ∈ x.readers S part,
    c.2.job (bitsOf x.t) = (S (outline c.1)).job (bitsOf (c.1.1.w, c.1.1.kind))
  | true => List.forall_mem_map.2 fun _ _ => HReader.job_fixed ..
  | false => List.forall_mem_map.2 fun i _ => (HReader.job_after ..).trans <| congrArg _ <| by
    simp only [bitsOf_eq, List.cons_append, List.append_assoc]
    rfl

private theorem exists_both : ∃ᵈ T : TwinData, (∃ (Z : Glue G) (width : _) (_ : P02.Turns), ∀ (x : FullIn) part Φ,
    (∀ D μ, Possibly (x.text part) D μ → Φ D μ) →
    T.twin.EstimatesEach Z width x.p (part, x.data) (x.text part) (x.means part) (x.accuracy part) x.ε' (x.runs part)
      (x.calls part) Φ) ∧
    ∀ (x : FullIn) (part : Bool),
      Oblivious G (α := Bool × type_of% x.data) T.twin.P₂ (x.n * x.p) fun t => (part, (x.at t).data) := by
  have given :
      Poly (told 0 FullIn.data) fun x =>
        (UnaryNumber.mk 0, (x.B, x.τ2, x.ψ), (UnaryNumber.mk x.p, UnaryNumber.mk x.J, UnaryNumber.mk x.hψ),
    (x.ε, x.ε'), (x.w₀, x.w), x.g, x.t) := .given
  have rows : Brisk (told 0 FullIn.data) (fun _ => meanAns) (·.text true) :=
    rowEst.brisk (by poly) (by poly) (by poly) (by poly) (by poly) (by poly) (by poly) (by poly) (·.site) (·.errs)
  have tilts : Brisk (told 0 FullIn.data) (fun _ => meanAns) (·.text false) :=
    tiltEst.brisk (by poly) (by poly) (by poly) (by poly) (by poly) (by poly) (by poly) (by poly) (by poly) (by poly)
      (·.site.J) (·.errs)
  have chosen :
      Poly (told 0 fun z : Bool × FullIn => (z.1, z.2.data)) fun z => (UnaryNumber.mk 0, z.1, (z.2.B, z.2.τ2, z.2.ψ),
    (UnaryNumber.mk z.2.p, UnaryNumber.mk z.2.J, UnaryNumber.mk z.2.hψ), (z.2.ε, z.2.ε'), (z.2.w₀, z.2.w), z.2.g,
    z.2.t) := .given
  have text : Brisk (told 0 fun z : Bool × FullIn => (z.1, z.2.data)) (fun _ => meanAns) fun z => z.2.text z.1 :=
    brisk_parts (S := fun x : FullIn => meanSig x.n) (ans := fun _ => meanAns) rows tilts
  have accuracy : Poly (told 0 fun z : Bool × FullIn => (z.1, z.2.data)) fun z => z.2.accuracy z.1 :=
    (show Poly _ fun z : Bool × FullIn => if z.1 then rowErr z.2.ψ.k z.2.ε else tiltErr z.2.m z.2.J z.2.ε by
      poly).congr (by rintro ⟨_ | _, _⟩ <;> rfl)
  obtain ⟨T, closed, S, U, handed⟩ :=
    exists_twin G (ι := Bool × FullIn) (n := (·.2.n)) (p := (·.2.p)) text (by poly) (by poly) accuracy
      fun z => (z.2.counts z.1).exact
  refine ⟨T, closed.imp fun Z => .imp fun width => .imp fun _ closed x part Φ hΦ =>
      ⟨(x.counts part).runs, (x.counts part).calls, closed (part, x) Φ hΦ⟩,
    fun x part => oblivious_of G (fun t t' same => ?_) fun t =>
      handed (part, x.at t) _ _ (FullIn.lists _ (S _ x.p) part) (FullIn.job_readers _ _ part)⟩
  have pair {α β : Type} [Enc α] [Enc β] (a : α) (b : β) : leafCount (a, b) = leafCount a + leafCount b := rfl
  have right (v : Bool × (Fin x.ψ.k → ℚ)) : leafCount (.inr v : (Fin x.ψ.k → ℚ) ⊕ _) = 2 + leafCount v := rfl
  cases part <;> simp only [FullIn.readers, List.flatMap_map, outline, withVectors, pair, right, same]

private theorem exists_target : ∃ᵈ (H : Made) (d : ℕ), ∀ (x : EstIn) (m : ℕ),
    H.oalg.Maps 0 ((x.n, x.p, x.hψ), m, x.J, x.ε) (hTarget x.n x.p m x.J x.hψ x.ε) ∧
      hTarget x.n x.p m x.J x.hψ x.ε ≤ x.size m.size ^ d := by
  have target : Poly (told 0 fun z : EstIn × ℕ => ((z.1.n, z.1.p, z.1.hψ), z.2, z.1.J, z.1.ε)) fun z =>
    hTarget z.1.n z.1.p z.2 z.1.J z.1.hψ z.1.ε := by poly [hTarget, hOne, hEst]
  obtain ⟨H, maps⟩ := target.exists_returns
  obtain ⟨hm, hp, hh, hJ, hε, -⟩ := pbd_sized (κ := EstIn × ℕ) (·.1) (·.2.size)
  obtain ⟨d, bound⟩ := (pbd_hTarget hp hh hm hJ hε (·.1.site.bounded.dim_le)).exists_le
  exact ⟨H, d, fun x m => ⟨maps (x, m), bound (x, m)⟩⟩

/-- No assumption. P03 Proposition 11.4 on the machine. -/
theorem exists_estimation : ∃ᵈ (T : TwinData) (H : Made) (d : ℕ), Estimation G T.twin H.oalg 740 d := by
  obtain ⟨T, closed, oblivious⟩ := exists_both G
  obtain ⟨hm, -, hh, hJ, hε, hε'⟩ := pbd_sized FullIn.toEstIn FullIn.m
  obtain ⟨d₁, rows⟩ := exists_mostly
    (small_rowEst (w := FullIn.w₀) (hh.of_le (·.site.bounded.dim_le)) hh hJ hε hε' (·.site) (·.errs))
  have small := small_tiltRead (Γ := sized FullIn.toEstIn FullIn.m) (B := (·.B)) (τ2 := (·.τ2)) (hψ := (·.hψ))
    (w := FullIn.w) hm hJ hε hε' (·.site.J) (·.errs)
  obtain ⟨d₂, tilts⟩ := exists_mostly (small.mono fun x _ out => ⟨x.g, x.t, out⟩)
  obtain ⟨H, d₃, target⟩ := exists_target
  refine ⟨T, H, max (max d₁ d₂) d₃, closed.imp fun Z => .imp fun width ⟨τ, closed⟩ =>
    ⟨τ, fun n p B τ2 J hψ ψ ε ε' m site errs => ?_⟩⟩
  let x₀ : EstIn := ⟨n, p, B, τ2, J, hψ, ψ, ε, ε', site, errs⟩
  refine ⟨(target x₀ m).1, hTarget_mono errs.pos m.le_succ,
    (target x₀ m).2.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right ..)),
    fun w₀ w g mid₀ mid => ⟨oblivious ⟨x₀, w₀, m, w, g, 0⟩, fun t => ?_⟩⟩
  let x : FullIn := ⟨x₀, w₀, m, w, g, t⟩
  refine ⟨closed x true _ fun D μ possible => rows _ (by omega) x D μ _ possible ?_,
    closed x false _ fun D μ possible u near => tilts _ (by omega) x D μ _ possible ?_⟩
  · simpa only [not_le] using (rowEst_spec errs).2 D site mid₀
  · simpa only [not_le] using (tiltEst_spec site errs).2 D mid near

/-! ## The first algorithm of Theorem 5.1 and its quantum variant -/

instance {n p : ℕ} : Enc.Injective (Str n p) := ⟨fun ⟨B, τ2, δ, ψ, rows⟩ ⟨B', τ2', δ', ψ', rows'⟩ e => by
  obtain ⟨⟩ : (B, τ2, δ, UnaryNumber.mk p) = (B', τ2', δ', UnaryNumber.mk p) :=
    Enc.Injective.inj (BinaryTree.cons.inj e).1
  obtain rfl : ψ = ψ' := Enc.Injective.inj (BinaryTree.cons.inj (BinaryTree.cons.inj e).2).1
  obtain rfl : rows = rows' :=
    Enc.Injective.inj (BinaryTree.cons.inj (BinaryTree.cons.inj (BinaryTree.cons.inj e).2).2).2
  rfl⟩

/-- No assumption. P03 Theorem 5.1, proof of (a), for both algorithms, on the machine. -/
theorem exists_firstAlgorithm : ∃ᵈ T : TwinData, FirstAlgorithm G T.twin (10 ^ 30) (10 ^ 12) := by
  have given : Poly (told 0 fun x : PrepIn => (x.B, x.τ2, x.δ, x.ε, UnaryNumber.mk x.p)) fun x =>
    (UnaryNumber.mk 0, x.B, x.τ2, x.δ, x.ε, UnaryNumber.mk x.p) := .given
  have precision : PolyU (told 0 _) PrepIn.p := given.snd.snd.snd.snd.snd
  obtain ⟨T, closed, -⟩ := exists_twin G (brisk_prep (hn := fun x : PrepIn => x.ok.range.one_le) (by poly) (by poly)
    (by poly) (by poly) precision PrepIn.ok) (by poly) precision (by poly) fun x => uses_prep x.ok
  refine ⟨T, closed.imp fun Z => .imp fun width ⟨τ, closed⟩ => ⟨τ, fun n p hn B τ2 δ ε hB hτ hδ hδ' hε hε' => ?_⟩⟩
  have input : Input B τ2 δ ε := ⟨⟨isBasis_iff.1 hB, hτ⟩, ⟨hn, hδ, hδ'⟩, hε, hε'⟩
  intro ℓ
  have runs : ((10 ^ 30 : ℕ) * (n * ⌈1 / δ⌉₊) ^ 14 * (1 + ⌈1 / ε⌉₊.size) : ℝ) = prepRuns n δ ε := by
    simp [prepRuns, decodeRuns]
  have calls : ((10 ^ 12 : ℕ) * n ^ 7 / δ * ℓ ^ (3 / 2 : ℝ) * (ℓ + log (1 / ε)) : ℝ) = prepCalls n δ ε := by
    simp only [prepCalls, ell, ℓ, Nat.cast_pow, Nat.cast_ofNat]
  rw [runs, calls]
  refine closed ⟨n, p, B, τ2, δ, ε, input⟩ _ fun D μ possible advantage => ?_
  have good := possible.le_pr (good := fun o => PrepGood B τ2 δ D o ∧ PrepFrom B τ2 δ o) (mod_cast hε.le)
    ((prob_mono fun o out => mt fun good => ⟨good, prep_from o out⟩).trans
      (prep_prob (hn := hn) input advantage))
  refine good.trans (PMF.pr_mono _ ?_)
  rintro _ ⟨_ | d | s, rfl, good, formed⟩
  exacts [good, good, ⟨good, formed⟩]

/-! ## Lemma 11.6 and Proposition 11.7 -/

/-- An advice string for an input with `n ≥ 1` and `0 < δ ≤ 1`. -/
private structure StrIn : Type where
  (n p : ℕ)
  s : Str n p
  range : Range n s.δ

/-- An input of the algorithms of Lemma 11.6. -/
private structure DecIn extends StrIn where
  t : Fin s.ψ.k → ℚ

private theorem exists_hTwo : ∃ᵈ (H : Made) (d : ℕ), ∀ x : StrIn,
    H.oalg.Maps 0 x.s x.s.hTwo ∧ x.s.hTwo ≤ ((bitsOf (x.s.B, x.s.τ2, x.s.δ)).length + x.p + 2) ^ d := by
  have given : Poly (told 0 StrIn.s) fun x => (UnaryNumber.mk 0, x.s) := .given
  obtain ⟨H, maps⟩ := (Str.poly_hTwo given.snd StrIn.range).toPoly.exists_returns
  obtain ⟨d, bound⟩ := (Str.pbd_hTwo (Γ := ⟨StrIn, fun _ => .nil, fun x => leafCount (x.s.B, x.s.τ2, x.s.δ) + x.p⟩)
    (PBd.sz.of_le fun _ => Nat.le_add_left ..) (PBd.sz.of_le fun _ => Nat.le_add_right ..) StrIn.range).exists_le
  refine ⟨H, d, fun x => ⟨maps x, (bound x).trans (Nat.pow_le_pow_left ?_ _)⟩⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right (leafCount_le_length_bitsOf _) _) _

/-- No assumption. P03 Lemma 11.6 on the machine. -/
theorem exists_decoding_prog : ∃ᵈ (T : TwinData) (H : Made) (d : ℕ), Decoding G T.twin H.oalg (10 ^ 30) d := by
  obtain ⟨H, d, precision⟩ := exists_hTwo
  have given : Poly (told 0 fun x : DecIn => (x.s, x.t)) fun x => (UnaryNumber.mk 0, x.s, x.t) := .given
  have string := given.snd.fst
  have uses (x : DecIn) : Uses (x.s.decodeFin x.t) (tiltErr x.s.rows.length x.s.J x.s.ε)
      ((10 ^ 30 : ℕ) * (x.n * ⌈1 / x.s.δ⌉₊) ^ 14) ((10 ^ 30 : ℕ) * decodingCalls x.n x.s.δ) := by
    have nonneg := x.range.decodeCalls_nonneg
    refine Str.decodeFin_spec.1.mono (by simp [decodeRuns]) ?_
    rw [decodeCalls] at nonneg ⊢
    push_cast
    linarith
  obtain ⟨T, closed, -⟩ := exists_twin G (Str.brisk_decodeFin string (·.range) given.snd.snd) (by poly)
    (Str.poly_p string) (by have range := fun x : DecIn => x.range; poly) uses
  refine ⟨T, H, d, closed.imp fun Z => .imp fun width ⟨τ, closed⟩ => ⟨τ, fun n p s range =>
    and_assoc.1 ⟨precision ⟨n, p, s, range⟩, fun t => closed ⟨⟨n, p, s, range⟩, t⟩ _ fun D μ possible =>
      ⟨?_, fun l u good near err => ?_⟩⟩⟩⟩
  · by_contra ne
    obtain ⟨_, ⟨⟩, -⟩ := possible.out none ne
  · have found := possible.le_pr (good := (· = l)) (by norm_num) (Str.decodeFin_spec.2 good near err)
    exact found.trans_eq (congrArg _ (by ext; simp))

/-- No assumption. P03 Proposition 11.7 on the machine. -/
theorem exists_sampling : ∃ᵈ (s : Made) (e : ℕ) (l : ℕ) (w : BinaryTree × ℕ × ℕ) (r : Play.Herald × ℕ),
    Sampling G s.oalg (Expand.unroller l w s.oalg r) e l (2 * 10 ^ 13) := by
  obtain ⟨_, _, τ, W, worded⟩ := Gates.Turned.exists_words (G := G)
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  have built := built_of_worded worded
  have tests : Fact HMode.allow := ⟨trivial⟩
  let letters := Alphabet.of G
  have written := Alphabet.built_over G .all id
  obtain ⟨u, hu⟩ := exists_samplerQ
  let ι := {x : AnyStr // x.2.Formed}
  have given : Poly (told 0 fun x : ι => x.1.2) fun x => (UnaryNumber.mk 0, x.1.2) := .given
  have string := given.snd
  have fast := hu.hfast (by poly) (Str.poly_p string) string (·.2) fun _ => rfl
  obtain ⟨s, e, closed, -⟩ := exists_withCalls G fast
  obtain ⟨l, narrow⟩ := Expand.exists_narrow (G := G)
  obtain ⟨w, ample⟩ := Expand.exists_ample narrow s.oalg.widthExponent s.oalg.timeExponent
  obtain ⟨r, out⟩ := exists_unrolled (γ := fun x : ι => Fin x.1.1.1.n → ℚ) (N := fun x : ι => ⌈1 / x.1.2.δ⌉₊)
    narrow s.oalg ample (by poly) e
  refine ⟨s, e, l, w, r, Expand.glue G, (Expand.manyRounds s.oalg.widthExponent l).total l, inferInstance,
    { P02.Prep.series, τ with }, inferInstance,
    fun n p s formed => ?_⟩
  have calls : ⌊(2 * 10 ^ 13 : ℕ) * decodingCalls n s.δ⌋₊ = samplerCalls n s.δ := by
    rw [samplerCalls, decodeCalls, ← mul_assoc]
    norm_num
  rw [calls]
  refine closed ⟨⟨(⟨n⟩, ⟨p⟩), s⟩, formed⟩ _ _ _ (hu.isSampler formed).follows
    (fun β plain env μ law => ⟨fun o ho => ?_, fun good => ?_⟩) fun _ test _ =>
      out ⟨⟨(⟨n⟩, ⟨p⟩), s⟩, formed⟩ _ _ _ test.wf
  · obtain ⟨d, out, rfl⟩ := law.out ho
    exact ((hu.isSampler formed).mem d (out.mono holeAns_of_laws)).imp fun _ => congrArg some
  · obtain ⟨ν, law', near⟩ := (hu.isSampler formed).law β plain env good
    exact law.unique (law'.map some) ▸ (PMF.tv_map_le ..).trans near

end QL.P03
