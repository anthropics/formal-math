/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P02.Iterate.Coins
import QL.Quantum.Listing.Read.Requests
public import QL.P02.Iterate.Checker
public import QL.P02.Iterate.Time.Basic

/-! # Paper 2, Proposition 22.2: the quantum algorithm -/

public section

namespace QL.P02

open Alg Real

/-- The claims of Proposition 22.2 hold for the law `μ` of the output, with `3/4` of the printed error bounds. -/
structure Job.Runs [Rounding] {n : ℕ} (J : Job n) (T : Test J.k J.m J.q J.p) (μ : PMF (Answer n)) : Prop where
  alg : IsDist T J.α J.δ → μ.prob {y | ¬J.iter.Right y} ≤ 3 / 4 * J.ε₁
  sound : largeC * log (J.iter.bits / J.ε) ≤ n → ∀ ε' : ℝ, 2 / 3 * J.ε ≤ ε' →
    ¬Euclid.IsSmooth ε' (√(2 * n) * J.ϱ / J.α) (latL J.B) → μ.prob {y | ∃ U, y = some (.inl U)} ≤ 3 / 4 * 8⁻¹ ^ n

/-- They hold if the calls to the quantum step are answered by QSample for the decoders `Dec_ω`. -/
private theorem Job.Ok.runs [Rounding] [Rounding.Allowed] {n : ℕ} {J : Job n} (h : J.Ok) {T O write μ}
    (dist : (J.short write).Dist (finLaws T O) μ)
    (quantum : 16 ≤ n → Gauss.Quantum (I := J.iter) (J.gauss write) ((finLaws T O).fn 0) T) : J.Runs T μ :=
  have holds := h.holds T O (write := write)
  ⟨fun distinguishes => dist.below.pr_le (by positivity [h.ε₁_pos]) (holds.alg quantum distinguishes),
    fun big ε' hε rough => dist.below.pr_le (by positivity) (holds.sound big ε' hε rough).1⟩

/-! ## The calls to the quantum step -/

section
variable {n : ℕ} {J : Job n} {write : J.Drafts}

/-- The decoder `Dec_ω`, given by `lg R`, `ϱ` and `ω`. -/
private structure DecIn (J : Job n) : Type where
  lgR : UnaryNumber
  ϱ : ℚ
  ω : Omega ℚ n J.k J.m J.q
  deriving Enc

/-- The decoder of a call. -/
private abbrev callDecoder (J : Job n) (x : J.Step.Query) : DecIn J := ⟨x.1, x.2.1, x.2.2.1⟩

/-- The width `s` of the error vectors of a call. -/
private abbrev callWidth (J : Job n) (x : J.Step.Query) : ℚ := x.2.2.2.2.1

/-- The square `r²` of the width of the sample that a call asks for. -/
private abbrev callRadiusSq (J : Job n) (x : J.Step.Query) : ℚ := x.2.2.2.2.2

/-- The calls that occur. -/
private structure CallOk (J : Job n) (write : J.Drafts) (x : J.Step.Query) : Prop where
  written : x.2.2.2.1 = write x.1.n x.2.1 x.2.2.1
  rank : 16 ≤ n
  pos : 0 < callWidth J x
  le : 1 / callWidth J x ^ 2 ≤ callRadiusSq J x
  grid : Fine (fam J.B) x.1.n n √(1 / callWidth J x ^ 2 : ℚ)

private theorem callOk_of_le (rank : 16 ≤ n) {l : ℕ} {ϱ s r : ℚ} {ω} (pos : 0 < s) (le : 1 / s ≤ √r)
    (grid : Fine (fam J.B) l n (1 / s)) : CallOk J write (⟨l⟩, ϱ, ω, write l ϱ ω, s, r) := by
  have s_pos : (0 : ℝ) < s := mod_cast pos
  have r_pos : (0 : ℝ) < r := sqrt_pos.1 ((one_div_pos.2 s_pos).trans_le le)
  have sq_le : (1 / s ^ 2 : ℝ) ≤ r := by simpa using (le_sqrt (by positivity) r_pos.le).1 le
  exact ⟨rfl, rank, pos, mod_cast sq_le, by simpa [callWidth, sqrt_sq s_pos.le] using grid⟩

private theorem asks_callOk [Rounding] [Rounding.Allowed] (hJ : J.Ok) :
    (J.short write).Asks finAns (Sum.elim ⊤ (CallOk J write)) := by
  have left {γ : Type} (u : Alg (coinSig ⊞ testSig J.k J.m J.q J.p) γ) :
      (u.inl : Alg J.Sig γ).Asks finAns (Sum.elim ⊤ (CallOk J write)) := .inl fun _ _ => trivial
  refine hJ.good.asks_short (J.draws_asks fun _ => trivial)
    (fun x hx => .inl (.inl (hJ.allowed.one_le_factor hx))) (fun _ => left _) (fun _ _ => left _)
    fun rank i ω r le => .subst (fun _ _ => id) (.ask (S := J.Step) rfl) ?_
  rintro _ rfl
  exact .ask (S := J.Sig) (callOk_of_le rank (re_pos.1 (hJ.good.s_pos (hJ.good.rho_pos i))) le (hJ.good.fine_err i))

variable (τ : Query J.k J.m J.q J.p → Alg runsSig Bool) (a o : ℕ)

/-- The unit `U` carries out the decoder `x`, with the test `τ`, which is written down in `v`. -/
private structure IsDecUnit [Rounding] [HMode] [Phase] [Among] (x : DecIn J) (v : BinaryTree) {w : ℕ}
    (U : HUnit (J.B.length * x.lgR.n) (J.B.length * w)) :
    Prop where
  wf : U.WF a o
  single : U.Single
  builds : Builds a o (decoderIn v fun c =>
    ((J.setup.decode J.p x.lgR.n x.ϱ x.ω c).bind fun r => .pure r.1).subst τ) U
  law : ∀ (β : HBox a o) (T : Test _ _ _ J.p), (∀ y, (τ y).Dist (runsLaws β) (T.law y)) →
    (boxDecoder (U.box wf β)).law = J.setup.decLaw T x.lgR.n x.ϱ x.ω

end

variable [HMode] [Phase] {Γ : Ctx} {n a o : Γ.ι → ℕ} {J : ∀ i, Job (n i)}
  {τ : ∀ i, Query (J i).k (J i).m (J i).q (J i).p → Alg runsSig Bool} {write : ∀ i, (J i).Drafts}

variable (Γ J write) in
/-- The calls to the quantum step. -/
private abbrev callCtx : Ctx := Γ.ext (fun i => (J i).Step.Query) fun i => CallOk (J i) (write i)

variable [Among] [Rounding] [Rounding.Fast] (hΓ : (QCtx.of Γ).Ok) (hJ : Job.Given Γ J)
  (hτ : Tester Γ (fun i => (J i).k) (fun i => (J i).m) (fun i => (J i).q) (fun i => (J i).p) a o τ)
include hΓ hJ hτ

/-- Lemma 19.4 for `Dec_ω`; the gates that are written down are the elementary gates of the unit. The writer is handed
the dual basis and the numbers, and writes them next to the input. -/
private theorem exists_decUnit : ∃ (w : ∀ i, DecIn (J i) → ℕ)
    (U : ∀ i x, HUnit ((J i).B.length * x.lgR.n) ((J i).B.length * w i x)),
    Poly ((Γ.ext _ fun i v => v = (J i).fixed).all fun i => DecIn (J i.1))
        (fun x => ((U x.1.1 x.2.1).template, UnaryNumber.mk (w x.1.1 x.2.1))) ∧
      (PBd (Γ.all fun i => DecIn (J i)) fun x => (U x.1 x.2.1).cost) ∧
        ∀ i x, (U i x).WF (mode := .plain) (a i) (o i) ∧
          IsDecUnit (τ i) (a i) (o i) x (enc ((U i x).template, UnaryNumber.mk (w i x))) (U i x).expand := by
  let Δ := (Γ.ext _ fun i v => v = (J i).fixed).all fun i => DecIn (J i.1)
  let fix i x : Δ.ι := ⟨⟨i, _, rfl⟩, x, trivial⟩
  have sizes : (Γ.all fun i => DecIn (J i)).Le Δ fun x => fix x.1 x.2.1 :=
    (Ctx.Le.refl.ext.cut (P := fun i v => v = (J i).fixed) hJ.fixed.weaken fun _ => rfl).cut .var fun _ => trivial
  have known : Job.Known Δ fun x => J x.1.1 := (hJ.weaken.known_fixed (Poly.var.congr fun x => x.2.2)).weaken
  have hl : PolyU Δ fun x => x.2.1.lgR.n := DecIn.poly_lgR .var
  have hϱ : Poly Δ fun x => x.2.1.ϱ := DecIn.poly_ϱ .var
  have hω : Poly Δ fun x => x.2.1.ω := DecIn.poly_ω .var
  have decode : Brisk (Δ.all fun x => Coset (J x.1.1).B.length x.2.1.lgR.n) (fun _ => ⊤) fun y =>
      ((J y.1.1.1).setup.decode (J y.1.1.1).p y.1.2.1.lgR.n y.1.2.1.ϱ y.1.2.1.ω y.2.1).bind fun r => .pure r.1 :=
    .bind (known.weaken.decode hϱ.weaken hω.weaken hl.weaken .var) (.pure (.fst .var))
  obtain ⟨w, U, hw, hU, cost, spec⟩ :=
    (hτ.le Ctx.Le.refl.ext⁺).exists_unit (Γ := Δ) ((hΓ.extPar ..).extPar ..) known.hB.un_length hl decode
  refine ⟨fun i x => w (fix i x), fun i x => U (fix i x),
    (hU.hunit_template.mk hw).congr fun ⟨⟨_, _, rfl⟩, _⟩ => rfl, cost.le sizes, fun i x => ?_⟩
  obtain ⟨wf, ⟨j, chain, simulates⟩, law⟩ := spec (fix i x)
  refine ⟨chain.plain wf, wf.expand, chain.single.expand, (simulates.builds_written wf chain).among,
    fun β T hT => funext fun c => ?_⟩
  obtain ⟨μ, hμ, -, law_eq⟩ := (J i).setup.dist_decode T _ x.ϱ x.ω c
  rw [law_boxDecoder, (HUnit.emb_expand_pad wf β).law, ← law_boxDecoder]
  exact (law wf β T hT c _ (hμ.map _)).trans law_eq

variable [Turns] [Turns.Built]

/-- What is written of the decoders: the gates of the units and the numbers of bits of a coefficient. -/
private abbrev drafts (w : ∀ i, DecIn (J i) → ℕ)
    (U : ∀ i x, HUnit ((J i).B.length * x.lgR.n) ((J i).B.length * w i x)) (i) : (J i).Drafts :=
  fun l ϱ ω => enc ((U i ⟨⟨l⟩, ϱ, ω⟩).template, UnaryNumber.mk (w i ⟨⟨l⟩, ϱ, ω⟩))

omit hτ [Rounding.Fast] in
/-- The calls to the quantum step are answered by QSample; the circuit of the decoder is read from the call. -/
private theorem answers_step {w : ∀ i, DecIn (J i) → ℕ}
    {U : ∀ i x, HUnit ((J i).B.length * x.lgR.n) ((J i).B.length * w i x)}
    (cost : PBd (Γ.all fun i => DecIn (J i)) fun x => (U x.1 x.2.1).cost)
    (unit : ∀ i x, (U i x).WF (mode := .plain) (a i) (o i) ∧
      IsDecUnit (τ i) (a i) (o i) x (enc ((U i x).template, UnaryNumber.mk (w i x))) (U i x).expand) :
    HDoes.AnswerUncounted Γ (fun i => (J i).Step) (fun i => CallOk (J i) (drafts w U i)) a o
      (fun i _ => (J i).stepP (τ i)) (fun i β x ν => Fine (fam (J i).B) x.1.n (n i) √(callRadiusSq (J i) x) →
        (boxDecoder ((U i (callDecoder (J i) x)).expand.box (unit i _).2.wf β)).NearQ (fam (J i).B) (n i)
          (callWidth (J i) x) √(callRadiusSq (J i) x) ν) 0 (fun i x => (finAns : AllowedAnswers (J i).Sig) (.inr x))
      HJob.Once := by
  let Δ := callCtx Γ J (drafts w U)
  have written : Poly Δ fun x =>
      ((U x.1 (callDecoder (J x.1) x.2.1)).template, UnaryNumber.mk (w x.1 (callDecoder (J x.1) x.2.1))) :=
    Poly.var.snd.snd.snd.fst.of_enc fun x => x.2.2.written
  have rank : PolyU Δ fun x => (J x.1).B.length := hJ.hB.un_length.weaken
  have decoder := P03.poly_unit_of_template written.fst (rank.un_mul Poly.var.fst) (rank.un_mul written.snd)
    fun _ => (unit _ _).1
  have toDecoder : Δ.Le (Γ.all fun i => DecIn (J i)) fun x => ⟨x.1, callDecoder (J x.1) x.2.1, trivial⟩ :=
    Ctx.Le.refl.ext.cut (by poly) fun _ => trivial
  have sample := does_qsample_of (Γ := Δ)
    (B := fun x => (J x.1).B) (sq := fun x => callWidth (J x.1) x.2.1 ^ 2) (rq := fun x => callRadiusSq (J x.1) x.2.1)
    (l := fun x => x.2.1.1.n) (hΓ.extPar _ _) hJ.hB.weaken (by poly) (by poly) hJ.hn.weaken Poly.var.fst
    written.snd (fun _ => (hJ.ok _).indep) (fun _ => (hJ.ok _).indep.length_le)
    (fun x => le_trans (by norm_num) x.2.2.rank) (fun x => pow_pos x.2.2.pos 2)
    (·.2.2.le) (·.2.2.grid) hJ.frame.snd.weaken
  have filled := (sample.ofKind fun _ => And.left).after (U := fun x => (U x.1 (callDecoder _ x.2.1)).expand) decoder
    (((PBd.const 3).mul (cost.le toDecoder)).of_le fun _ => HUnit.cost_expand_le) (fun _ => (unit _ _).2.wf)
    (fun x => (unit x.1 (callDecoder _ x.2.1)).2.builds) fun _ _ once => once.fill (unit _ _).2.single
  refine ⟨_, (filled.text fun x _ _ _ printed => ?_).imp fun x β ν near fine => ?_⟩
  · change (J x.1).stepP (τ x.1) x.2.1 _ _
    rwa [Job.stepP, x.2.2.written]
  · simpa only [Rat.cast_pow, sqrt_sq (Rat.cast_nonneg.2 x.2.2.pos.le)] using Decoder.nearQ_of_le (near fine)

/-- `exists_short`, where the rounds and the calls to the quantum step read the same data of the basis. -/
private theorem exists_short_of : Realized Γ a o (fun i => (J i).shortP (τ i)) fun i β μ =>
    ∀ T : Test _ _ _ (J i).p, (∀ y, (τ i y).Dist (runsLaws β) (T.law y)) → (J i).Runs T μ := by
  obtain ⟨w, U, draft, cost, unit⟩ := exists_decUnit hΓ hJ hτ
  have fromParts : (Γ.ext (fun i => (J i).Fixed × UnaryNumber × ℚ × Omega ℚ (n i) (J i).k (J i).m (J i).q)
      fun i x => x.1 = (J i).fixed).Le ((Γ.ext _ fun i v => v = (J i).fixed).all fun i => DecIn (J i.1))
      fun x => ⟨⟨x.1, x.2.1.1, x.2.2⟩, ⟨x.2.1.2.1, x.2.1.2.2.1, x.2.1.2.2.2⟩, trivial⟩ :=
    (Ctx.Le.refl.ext.cut (P := fun i v => v = (J i).fixed) Poly.var.fst (·.2.2)).cut (by poly) fun _ => trivial
  have drafted : Job.Drafted Γ J (drafts w U) := (draft.enc.le fromParts :)
  have bits : HDoes.AnswerUncounted Γ (fun _ => coinSig) ⊤ a o (fun _ _ => .toss)
      (fun _ _ _ ν => ν = .uniformOfFintype _) 0 (fun _ => ⊤) HJob.Once := ⟨_, .coins fun _ => HJob.once_ofJob _⟩
  have tests : HDoes.AnswerUncounted Γ (fun i => testSig (J i).k (J i).m (J i).q (J i).p) ⊤ a o
      (fun i _ y => runsP (τ i y)) (fun i β y ν => ∀ ν', (τ i y).Dist (runsLaws β) ν' → ν = ν') 0 (fun _ => ⊤)
      HJob.Once :=
    ⟨fun _ => 1, does_runsP hτ.ho.weaken (hτ.swift.le (Ctx.Le.refl.ext.cut Poly.var fun _ => trivial))
      (fun _ => hτ.asks _ _) fun _ => (hτ.runs _ _).trans_eq Nat.cast_one.symm⟩
  let L i (β : HBox (a i) (o i)) : ∀ x, PMF ((J i).Sig.Answer x) → Prop :=
    Sum.rec (Sum.rec (fun j (ν : PMF (Fin j → Bool)) => ν = .uniformOfFintype _) fun y ν =>
      ∀ ν', (τ i y).Dist (runsLaws β) ν' → ν = ν') fun x ν => Fine (fam (J i).B) x.1.n (n i) √(callRadiusSq (J i) x) →
        (boxDecoder ((U i (callDecoder (J i) x)).expand.box (unit i _).2.wf β)).NearQ (fam (J i).B) (n i)
          (callWidth (J i) x) √(callRadiusSq (J i) x) ν
  have answers : HDoes.AnswerUncounted Γ (fun i => (J i).Sig) (fun i => Sum.elim ⊤ (CallOk (J i) (drafts w U i))) a o
      (fun i _ => Sum.rec (Sum.rec .toss fun y => runsP (τ i y)) ((J i).stepP (τ i))) L 0 (fun _ => finAns)
      HJob.Once := .add (.add bits tests) (answers_step hΓ hJ cost unit)
  obtain ⟨_, served⟩ := answers.calling (fun i => asks_callOk (hJ.ok i))
    (fun le _ => (hJ.short drafted).mono fun i q y out => (le i q y out).2)
    fun _ => Sum.rec (Sum.rec (fun _ _ => false) fun _ => false) fun _ => (0 : Coefficients _)
  refine ⟨_, (served.text fun i _ _ _ printed => ⟨drafts w U i, printed⟩).imp ?_⟩
  rintro i β μ ⟨O, good, dist⟩ T hT
  have same : Laws.one O = finLaws T fun x => O (.inr x) := funext fun
    | .inl (.inl j) => congrArg singleton (good (.inl (.inl j)) trivial)
    | .inl (.inr y) => congrArg singleton (good (.inl (.inr y)) trivial _ (hT y))
    | .inr _ => rfl
  refine (hJ.ok i).runs (same ▸ dist) fun rank l ϱ ω => ?_
  have unit := (unit i ⟨⟨l⟩, ϱ, ω⟩).2
  exact ⟨_, _, _, boxDecoder (HUnit.box _ unit.wf β), unit.law β T hT, fun s r =>
    ⟨_, (Law.ask (L := .one fun x => O (.inr x)) rfl).inr, fun _ pos le fine =>
      good (.inr _) (callOk_of_le rank pos le fun c => le_trans (by gcongr; exact le) (fine c)) fine⟩⟩

/-- P02 Proposition 22.2, with finite precision; (b) holds for every `ε' ≥ 2ε/3`. -/
theorem exists_short : Realized Γ a o (fun i => (J i).shortP (τ i)) fun i β μ =>
    ∀ T : Test _ _ _ (J i).p, (∀ y, (τ i y).Dist (runsLaws β) (T.law y)) → (J i).Runs T μ :=
  .share hJ.data fun kept =>
    exists_short_of (hΓ.extPar ..) (hJ.weaken.of_data kept) (hτ.le Ctx.Le.refl.ext)

end QL.P02
