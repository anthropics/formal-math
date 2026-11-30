/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Long.SeenLong
import QL.Quantum.Staged.Long.Run
public import QL.P01.LongCircuits.Samples
import QL.P01.Sampler.Sizes
import QL.P01.LongCircuits.Draws
import QL.Data.Height.Integer
import QL.Data.Matrix.Det
public import QL.Data.Sizes.Binary
import QL.Quantum.Stages.Purifies
import QL.P01.Sieve.Group.Params
public import QL.Quantum.Built.Prepare.Regev.Trial
import QL.Quantum.Staged.Long.CTrial
public import QL.P01.LongCircuits.Parameters
public import QLStatement.P01.Text.One.Inputs
import QL.Quantum.Staged.Long.Held
import QL.Poly.Tactic.Size.Search

/-! # The circuit of Proposition 7.3; steps and qubits in Propositions 7.4, 7.5, Theorem 1.4 (a), (c), Corollary 1.5 -/

public section

/-- The circuit of a family as in `Family.Samples` for the parameters `par i` is executed on the input `x i`; it is
handed `v`, of which `y` is a part. `T i` is the circuit with its input, `J i` the stream of its gates and `out i` reads
the outcome. The execution is feasible, of the size `N`, with a short output; the input register tells the parameters;
the circuit is one of the `samplers`, its law is within `ε` of the Gaussian, and the output is a content of the
register of `y`. -/
theorem QL.Regev.Family.Samples.exists_runs {E : Type} [Enc E] [Enc.Injective E] {range : Pars E → Prop}
    {X A : {i // range i} → Type} [∀ i, Enc (X i)] [∀ i, Enc.Injective (X i)] [∀ i, Enc (A i)]
    {F : Family (bounded range X)} {N R} {Y : (bounded range X).all.ι → Type} [∀ j, Enc (Y j)] {y : ∀ j, Y j}
    (h : F.Samples N R y) (fine : (bounded range X).Fine) {v : ∀ j : (bounded range X).all.ι, A j.1}
    (hv : Poly (bounded range X).all v) (part : PartOf y v) {Γ : Ctx} {par} (told : Γ.Le (bounded range X).par par)
    {x : ∀ i, X (par i)} (hx : Poly Γ x) :
    ∃ (T : ∀ i, InputTrial (Fin (F.size (par i)).m → ℤ)) (J : Γ.ι → Stream)
      (out : ∀ i, List Bool → Fin (F.size (par i)).m → ℤ),
      let law i := (J i).law.map (out i)
      Feas Γ (fun _ => runAns) (fun i => (J i).run (out i)) ∧
      Sized Γ (fun i => N (par i)) (fun i => N (par i)) (fun i => (J i).run (out i)) ∧
      Small Γ _ (fun i => (· ∈ (law i).support)) ∧ Indifferent (Function.onFun Eq fun i => Set.range (T i).bits) par ∧
      ∃ τ, ∀ i, let at' (d : X (par i)) : (bounded range X).all.ι := ⟨par i, d, trivial⟩
        (J i).RunsUnder τ (out i) (T i) ∧
        T i ∈ samplers (A := A (par i)) (UnaryNumber.mk (par i).1.r, UnaryNumber.mk (par i).1.β, (par i).1.p)
        (F.size (par i))
          (fun d => F.gram (at' d)) (fun d => F.c (at' d)) (fun d => v (at' d)) (fun d => R (at' d)) (x i) ∧
        (law i).totalVariation (F.step (at' (x i))).law ≤ (F.size (par i)).ε ∧
        ∀ y ∈ (law i).support, ∃ w : Words _ (F.size (par i)).outWidth, w.val = y := by
  obtain ⟨steps, hN, valid, n, b, V, o, pur, laid, near⟩ := h
  obtain ⟨left, trial⟩ := steps.ctrial fine laid hN hv part
  obtain ⟨J, out, feas, fits, τ, runs⟩ := CTrial.run_input (Γ := (bounded range X).par)
    (Y := fun i => Fin (F.size i).m → ℤ) (f := fun _ y => y)
    (R := fun i d => ((F.step ⟨i, d, trivial⟩).trial (fun _ => V ⟨i, d, trivial⟩) 0 (o ⟨i, d, trivial⟩)
      (v ⟨i, d, trivial⟩)).leaving (Size.staying (left i)))
    (dec := fun _ => dec) trial (PolyDec.pi (.fin (fine.ok.poly steps.m)) .int) (fun _ => dec_enc) told hx
  have law i := (runs i).runsOn.hasLaw
  have short := (trial.small.le (told.cut hx fun _ => trivial)).mono fun i _ hy => (law i).mem_support.1 hy
  have pure i := (pur (par i)).comp (φ := fun d : X (par i) => ⟨⟨par i, d, trivial⟩, rfl⟩) fun _ _ same => by
    cases same
    rfl
  replace near j {μ} (h : ((F.step j).trial (fun _ => V j) 0 (o j) (v j)).HasLaw μ) :
      μ.totalVariation (F.step j).law ≤ _ :=
    ((valid j).toInput.hasLaw (pur.at j).isUnitary _).unique h ▸ (near j).law
  refine ⟨_, J, out, feas, fits, short, fun i i' same => ?_, τ, fun i => ⟨runs i, ?_, ?_, fun _ hy => ?_⟩⟩
  · exact Subtype.ext (IntLat.Par.eq_of_range (x i) same)
  · exact ⟨_, inferInstance, inferInstance, _, 0, _, left (par i), pure i, rfl⟩
  · exact near ⟨par i, x i, trivial⟩ (law i)
  · obtain ⟨_, _, written⟩ := (law i).mem_support.1 hy
    exact ⟨_, written⟩

namespace QL.Sampler

open Matrix Alg Regev Sieve F2

/-- `N(m + 1, 145 m²)` -/
abbrev Draw.copies (q : Draw) : ℕ := parN (q.m + 1) (145 * q.m ^ 2)

/-- The rank is kept apart from the size of a query. -/
@[expose, reducible] def drawParts : Parts fun q : {q : Draw // q.Valid} => (InterfaceCode.q (S := drawSig) q.1).size :=
  ⟨fun q => [q.1.m, 0, leafCount q.1 - q.1.m], fun q => by
    simp only [List.sum_cons, List.sum_nil, zero_add, add_zero]
    exact Nat.add_sub_cancel' q.1.rank_le⟩

/-- The valid inputs of Proposition 7.3 are given. -/
abbrev draws : Ctx := .asked drawSig Draw.Valid drawParts

private theorem three_draws : draws.Three (·.1.m) (fun _ => 0) fun q => leafCount q.1 - q.1.m := fun _ => rfl

theorem poly_draws : Poly draws fun q => q.1 :=
  ⟨.inp, ((PBd.const 2).mul three_draws.trd).of_le fun q => by
    have := q.1.two_mul_le
    change leafCount q.1 ≤ _
    omega⟩

theorem rank_draws : PolyU draws fun q => q.1.m := (Draw.polyU_m poly_draws).resize three_draws.fst.leafCount_un

/-- A query of known rank. -/
theorem le_draws {Γ : Ctx} {q : Γ.ι → Draw} (hq : Poly Γ q) (valid : ∀ i, (q i).Valid)
    (hm : PBd Γ fun i => (q i).m) : Γ.Le draws fun i => ⟨q i, valid i⟩ :=
  three_draws.le hq.1 hm (.const 0) (hq.leafCount.of_le fun _ => Nat.sub_le ..)

/-- A text all of whose queries have rank at most `m`. -/
theorem cut_draws {Γ : Ctx} {β : Γ.ι → Type} {u : ∀ i, Alg drawSig (β i)} {ans : AllowedAnswers drawSig} {m : Γ.ι → ℕ}
    (hm : PBd Γ m) (rank : ∀ i, (u i).Asks ans fun q => q.m ≤ m i) : Cut Γ u ans drawParts := fun P v asked =>
  le_draws (Γ := Γ.ext (fun _ => Draw) P) .var (fun x => v _ _ x.2.2)
    (hm.weaken.of_le fun x => rank _ _ (asked _ _ x.2.2))

/-- The algorithms `t q` execute a circuit that samples as in Proposition 7.3; its size and space are at most
`size q · poly(β)` for the bit length `β` of `q`. -/
structure Draws (size : Draw → ℝ) (t : ∀ q, Alg runSig (drawSig.Answer q)) : Prop where
  served : Served Draw.Valid drawAns t size size drawParts
  refines : StandsFor runLaws.ans runLaws t (fun q => q.Fits (leafCount q))
    (fun q => drawLaws q ∩ Laws.on (S := drawSig) (fun q => q.Fits (leafCount q)) q) Draw.Valid
  law : ∀ q, q.Valid → ∃ μ, (t q).OutLaw μ ∧ μ.totalVariation q.law ≤ q.ε ∧ ∀ y ∈ μ.support, q.Fits (leafCount q) y

/-- The circuit is one of those in `F q`. -/
structure Sampling (F : ∀ q : Draw, Set (InputTrial (Fin q.m → ℤ))) (size : Draw → ℝ)
    (t : ∀ q, Alg runSig (drawSig.Answer q)) : Prop extends Draws size t where
  runs : ∃ τ, ∀ q, q.Valid → ∃ T ∈ F q, ∃ J out, t q = Stream.run J out ∧ J.RunsUnder τ out T
  idle : ∀ q, ¬q.Valid → t q = .stuck

/-- A valid query is answered by a run of the circuit, and another one is not answered. -/
theorem Sampling.answersOn {F size t} (h : Sampling F size t) : AnswersOn (S := drawSig) F t :=
  have ⟨_, runs⟩ := h.runs
  .of_runs fun q => (em q.Valid).symm.imp (h.idle q) (runs q)

section
variable {E : Type} [Enc E] (range : Pars E → Prop) (ok : E → Draw → Prop)

/-- The inputs are the data of at most `β` bits that have the property `ok e` for the further parameters `e`. -/
abbrev boundedDraws : QCtx := bounded range fun i => Draw.Inputs (ok i.1.p.1) i.1.r i.1.β i.1.p.2

variable {range ok}

/-- The data that consist of the parameters and the input. -/
abbrev drawAt (j : (boundedDraws range ok).all.ι) : Draw := .of j.1.1.p.2 j.2.1.1

variable (range ok)

/-- The steps for these data. -/
abbrev drawSteps : Family (boundedDraws range ok) :=
  ⟨fun i => drawSize i.1.r i.1.β i.1.p.2, fun j => (drawAt j).gram, fun j => (drawAt j).c⟩

theorem bounded_draws : Bounded fun i : {i // range i} => Draw.Inputs (ok i.1.p.1) i.1.r i.1.β i.1.p.2 :=
  .of fun i x => (Draw.of i.1.p.2 x.1).leafCount_data_le.1.trans x.2.2

theorem poly_drawAt : Poly (boundedDraws range ok).all fun j => (drawAt j).data := Poly.var.of_enc fun _ => rfl

theorem polys_drawSteps : (drawSteps range ok).Polys :=
  have ⟨fine, rank, bound, _, eps⟩ := bounded_draws range ok
  have data := (poly_drawAt range ok).snd
  have gram := (data.fst.matrix_scale data.snd.snd.snd).resize
    ((fine.ok.pbd (un_gramBits rank bound).bd).of_le fun j => (Nat.le_add_right ..).trans (Draw.len_le j.2.1.2.2))
  ⟨polys_drawSize rank bound eps, gram, data.snd.snd.fst⟩

/-- The circuits of Proposition 7.3 over the decoders `R e q β` form a family of size and space `N poly(β)`. -/
abbrev DrawFamily [Extra] (R : E → ∀ (q : Draw) β, (q.step β).OnCosets) (N : (boundedDraws range ok).par.ι → ℕ) :
    Prop :=
  (drawSteps range ok).Samples N (fun j => R j.1.1.p.1 (drawAt j) j.1.1.β) fun j => ((drawAt j).G, (drawAt j).X)

variable {range ok}

/-- The parameters for the data `q`, the bound `β` and the further numbers `e`. -/
abbrev Draw.pars (q : Draw) (pos : 1 ≤ q.m) {β : ℕ} (bits : leafCount q ≤ β) {e : E} (short : leafCount e ≤ 5 * β) :
    Pars E :=
  ⟨q.m, β, (e, q.ε), pos, q.rank_le.trans bits,
    (Nat.add_le_add short (q.leafCount_data_le.2.le.trans bits)).trans_eq (by omega), trivial⟩

/-- Such algorithms exist for a family with `N ≤ size · poly(β)`. The further parameters for `q` are `k q`; they are
computed first, and a caller that holds them can skip this. -/
theorem DrawFamily.exists_sampling [Enc.Injective E] {R N} (h : DrawFamily range ok R N) {k : Draw → E}
    (hk : Poly draws fun q => k q.1) (short : ∀ q, leafCount (k q) ≤ 5 * leafCount q)
    (within : ∀ q : draws.ι, range (q.1.pars q.2.pos le_rfl (short q.1))) (self : ∀ q, q.Valid → ok (k q) q)
    {size : Draw → ℝ} {p : draws.ι → ℕ} (hp : PBd draws p) (le : ∀ q, N ⟨_, within q⟩ + 1 ≤ p q * size q.1) :
    ∃ t, Sampling (fun q => samplersOn (k q) (ok (k q)) (R (k q)) q) size t ∧
      Timed (draws.holding fun q => enc (k q.1)) runAll (fun q => t q.1) (fun q => size q.1) fun q => size q.1 := by
  classical
  have data := poly_drawAt range ok
  let j (q : draws.ι) : (boundedDraws range ok).all.ι := ⟨⟨_, within q⟩, ⟨q.1.data, self _ q.2, le_rfl⟩, trivial⟩
  let Γ := draws.holding fun q => enc (k q.1)
  have query : Poly Γ fun q => q.1 := poly_draws.le .holding
  have first : draws.Le Γ fun q => q := .on (poly_draws.mk hk).1
  have told : Γ.Le (boundedDraws range ok).par fun q => (j q).1 :=
    le_bounded (rank_draws.le .holding) query.un_leafCount (hk.held.mk (Draw.poly_ε query))
  have input : Poly Γ fun q => (j q).2.1 := (Draw.poly_data query).of_enc fun _ => rfl
  obtain ⟨T, J, out, feas, fits, few, -, τ, H⟩ :=
    h.exists_runs (A := fun i => Matrix (Fin i.1.r) (Fin i.1.r) ℤ × Matrix (Fin i.1.r) (Fin i.1.r) ℤ)
      (bounded_draws range ok).fine (data.fst.mk data.snd.snd.fst) (by exact id) told input
  choose runs member near held using H
  have small (q : draws.ι) y (hy : y ∈ ((J q).law.map (out q)).support) : q.1.Fits (leafCount q.1) y :=
    have ⟨_, e⟩ := held q y hy; e ▸ q.1.fits_val _ _
  let cost (q : Draw) : ℝ := if v : q.Valid then N (j ⟨q, v⟩).1 + 1 else 0
  have cost_eq (q : draws.ι) : cost q.1 = N (j q).1 + 1 := dite_eq_left q.2
  have cost_le q := (cost_eq q).trans_le (le q)
  have sized : Sized draws (fun q => N (j q).1) (fun q => N (j q).1) fun q => (J q).run (out q) :=
    have ⟨_, width, _, factor, fits⟩ := fits
    ⟨_, width.le first, _, factor.le first, fits⟩
  obtain ⟨t, served, refines, run, idle⟩ := exists_served (S := drawSig) (ans := drawAns)
    (ans₀ := fun q => q.Fits (leafCount q)) (L := fun q => drawLaws q ∩ Laws.on (S := drawSig) (fun q => q.Fits _) q)
    (M := cost) (W' := cost) (feas.le first) sized (few.le first)
    (fun q => (cost_eq q).ge) (fun q => (cost_eq q).ge) 3 (fun q y hy => (small q y hy).leafCount_le le_rfl)
    (fun _ _ ⟨_, h, h'⟩ => h.2 _ h') fun q => ⟨fun _ => near q, small q⟩
  have samples : Draws size t := ⟨{ served with timed := served.timed.absorb hp cost_le cost_le }, refines,
    fun q v => ⟨_, run ⟨q, v⟩ ▸ Stream.outLaw_run .., near ⟨q, v⟩, small ⟨q, v⟩⟩⟩
  exact ⟨t, ⟨samples, ⟨τ, fun q v => ⟨_, ⟨self q v, member ⟨q, v⟩⟩, _, _, run ⟨q, v⟩, runs ⟨q, v⟩⟩⟩, idle⟩,
    funext run ▸ (Timed.run feas fits few).absorb hp le le⟩

end

namespace Draws

variable {size} {t : ∀ q, Alg runSig (drawSig.Answer q)} (h : Draws size t)
include h

theorem refinesTop : StandsFor runLaws.ans runLaws t ⊤ drawLaws Draw.Valid :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun q v f => (h.refines.wp q v f).trans
    (wp_mono_laws (t := .ask q) (τ := 0) (fun _ => Set.inter_subset_left) le_rfl le_rfl)⟩

/-- One call with a query of known rank. -/
theorem timed_call {Γ : Ctx} {q : Γ.ι → Draw} (hq : Poly Γ q) (valid : ∀ i, (q i).Valid)
    (hm : PBd Γ fun i => (q i).m) : Timed Γ runAll (fun i => t (q i)) (fun i => size (q i)) fun i => size (q i) :=
  h.served.call hq valid (le_draws hq valid hm)

/-- Theorem 1.4 (c): the inner product and the center are computed, then the circuit is run. -/
theorem timed_gauss {Γ : Ctx} {m : Γ.ι → ℕ} {G X : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ}
    {Sg : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ} {c : ∀ i, Fin (m i) → ℚ} {ε : Γ.ι → ℚ} (hm : PolyU Γ m) (hG : Poly Γ G)
    (hX : Poly Γ X) (inner : Poly Γ fun i => ratM (G i) * Sg i) (center : Poly Γ fun i => ratM (G i) *ᵥ c i)
    (hε : Poly Γ ε) (valid : ∀ i, (gaussDraw (G i) (X i) (Sg i) (c i) (ε i)).Valid) :
    Timed Γ runAll (fun i => (gauss (G i) (X i) (Sg i) (c i) (ε i)).subst t)
      (fun i => size (gaussDraw (G i) (X i) (Sg i) (c i) (ε i))) fun i =>
        size (gaussDraw (G i) (X i) (Sg i) (c i) (ε i)) := by
  dsimp only [gauss, bind_eq, Alg.subst, subst_step]
  keep inner
  keep center
  exact h.timed_call (poly_draw hm hG inner hX center (.const 1) hε) valid hm.bd

section
variable {Γ : Ctx} {I : Γ.ι → SamplingInstance} {X : ∀ i, Matrix (Fin (I i).D) (Fin (I i).D) ℤ}
  (hm : PolyU Γ fun i => (I i).D) (hb : Poly Γ fun i => (I i).b) (hS : Poly Γ fun i => (I i).S)
  (hc : Poly Γ fun i => (I i).c) (hε : Poly Γ fun i => (I i).eps) (hX : Poly Γ X) (ok : ∀ i, (I i).Valid)
  (valid : ∀ i, (instDraw (I i) (X i)).Valid)
include hm hb hS hc hε hX ok valid

/-- Lemma 9.6 (c): `Σ` and `c'` are computed and given to `𝒜₁`; its call contains `G Σ = S` and `G c' = c` again. -/
theorem timed_gaussFor : Timed Γ runAll (fun i => (gaussFor (I i).b (X i) (I i).S (I i).c (I i).eps).subst t)
    (fun i => size (instDraw (I i) (X i))) fun i => size (instDraw (I i) (X i)) := by
  dsimp only [gaussFor, bind_eq, Alg.subst, subst_step]
  keep inverse := hb.matrix_intCast.matrix_inv
  keep operator := by poly
  keep point := by poly
  exact h.timed_gauss hm hb hX
    (.resize (by poly) (hS.leafCount.of_le fun i => (congrArg leafCount (mul_S (ok i))).le))
    (.resize (by poly) (hc.leafCount.of_le fun i => (congrArg leafCount (mulVec_c (ok i))).le)) hε valid

end

variable {even : Bool} {Γ : Ctx} {m : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ} {M : Γ.ι → ℝ}
  (hm : PolyU Γ m) (hG : Poly Γ G) (pos : ∀ i, 1 ≤ m i) (form : ∀ i, Matrix.PosDef (G i))
  (le : ∀ i q, IsRoundDrawBy even (G i) q → size q ≤ M i)
include hm hG pos form le

/-- The algorithm of Proposition 7.5, if the circuits of the calls have size at most `M poly(β)`. -/
theorem timed_dualBy {ε : Γ.ι → ℚ} (hε : Poly Γ ε) :
    Timed Γ runAll (fun i => (dualBy even (G i) (ε i)).subst t) M M := by
  have asks i := dual_spec.asks (even := even) (G := G i) (ε := ε i) (pos i)
  refine h.served.subst (ans₀ := ⊤) (fun _ _ _ _ => trivial)
    (fun _ => dual_spec.steps hm hG pos form hε (.of_poly hG)) (pbd_events_dual hm hε hG) (fun i => ?calls) (.const 1)
    (fun i => ?valid) (cut_draws hm.bd fun i => ?rank)
  case calls => exact (dual_spec.calls (pos i) _ (T := 1) (fun _ _ => le_rfl) 1).trans_eq (by simp [one_add_one_eq_two])
  case valid => exact (asks i).mono fun q r => ⟨r.valid (pos i) (form i), by simpa using le i q r⟩
  case rank => exact (asks i).mono fun _ ⟨_, _, _, _, e⟩ => e ▸ le_rfl

/-- The rounds until the output is not «failure». -/
theorem timed_prepareBy : Timed Γ runLaws (fun i => (prepareBy even (G i)).subst t) M M := by
  have asks i := prepare_spec.asks (even := even) (G := G i) (pos i)
  refine h.served.subst_mean h.refinesTop (fun _ _ _ _ => trivial)
    (fun _ => prepare_spec.steps hm hG pos form (.of_poly hG)) (pbd_events hm hG) (fun i => ?calls) (.const 1)
    (fun i => ?valid) (cut_draws hm.bd fun i => ?rank)
  case calls =>
    exact (prepare_spec.calls (pos i) (form i) (fun _ => le_rfl) (T := 1) (fun _ _ => le_rfl) 1).trans_eq
      (by simp [one_add_one_eq_two])
  case valid => exact (asks i).mono fun q r => ⟨r.valid (pos i) (form i), by simpa using le i q r⟩
  case rank => exact (asks i).mono fun _ ⟨_, _, _, _, e⟩ => e ▸ le_rfl

end Draws

/-- The algorithms `t q` execute the circuit of Proposition 7.3. -/
abbrev Server (t : ∀ q, Alg runSig (drawSig.Answer q)) : Prop := Sampling Draw.runs (fun q => q.copies + 1) t

/-- The inputs of Proposition 7.3 for all parameters. -/
abbrev allDraws : QCtx := boundedDraws (E := Unit) ⊤ fun _ => IntLat.IsDraw

theorem valid_allDraws (j : allDraws.all.ι) : (drawAt j).Valid := j.2.1.2.1.valid j.1.1.one_le

/-- Proposition 7.3, for the family of all parameters: Construction B.1 is applied to the decoder of Proposition 6.3
with `δ = ε²/2⁴` in place of `ε`. -/
theorem samples_family [Extra] [Extra.Had] : DrawFamily (E := Unit) ⊤ (fun _ => IntLat.IsDraw) (fun _ => Draw.decoding)
    fun i => parN (i.1.r + 1) (145 * i.1.r ^ 2) := by
  have ⟨fine, rank, bound, _, eps⟩ := bounded_draws (E := Unit) ⊤ fun _ => IntLat.IsDraw
  have data := poly_drawAt (E := Unit) ⊤ fun _ => IntLat.IsDraw
  have step (j : allDraws.all.ι) := (valid_allDraws j).step j.2.1.2.2
  have input (j : allDraws.all.ι) := (valid_allDraws j).input j.2.1.2.2
  have copies := Poly.parN rank.un_succ
    ((Poly.const (145 : ℚ)).rat_mul (rank.toPoly.rat_natCast.rat_pow (.const (UnaryNumber.mk 2))))
  have error := (eps.rat_pow (.const (UnaryNumber.mk 2))).rat_div (.const (2 ^ 4 : ℚ))
  have error_pos (j : allDraws.all.ι) := div_pos (pow_pos (valid_allDraws j).eps_pos 2) (pow_pos two_pos 4)
  refine (polys_drawSteps ..).samples fine step copies (data.fst.mk data.snd.snd.fst) (fun _ => le_rfl)
    (good := fun j => (drawAt j).Finds _) (fun cosets known target => ⟨?_, fun p => ?_⟩) fun j D finds => ?_
  · exact Decoder.decoder_spec.size cosets rank (un_decBits rank bound eps) error known.fst known.snd target
      fun p => input p.1.1 p.2.1
  · exact ⟨_, Decoder.decoder_spec.law (input ..) _, fun _ => Decoder.decoder_spec.finds (input ..) (error_pos _)⟩
  · exact (step j).toInput.samples ((valid_allDraws j).rare j.2.1.2.2 D finds)

theorem Draw.unit_short (q : Draw) {β : ℕ} (bits : leafCount q ≤ β) : leafCount () ≤ 5 * β := by
  have := q.leafCount_data_le.2
  change 1 ≤ _
  omega

theorem exists_server : ∃ t, Server t :=
  have ⟨t, samples, _⟩ := samples_family.exists_sampling (k := fun _ => ()) (size := fun q => q.copies + 1)
    (.const ()) (·.unit_short le_rfl) (fun _ => trivial) (fun _ v => v.isDraw) (.const 1)
    fun q => by simp [Draw.copies]
  ⟨t, samples⟩

/-- A number `N(r, R)` with the bound of Lemma 5.1 (c) is bounded by (1.1). -/
theorem parN_add_one_le_TT {m r β : ℕ} {R : ℚ} (hβ : 8 * m ≤ β) (hr : 1 ≤ r)
    (h : (parN r R : ℝ) ≤ (m : ℝ) ^ (4 * Real.logb 2 m + 4 * Real.logb 2 (Real.logb 2 (4 * m))) * (4 * m) ^ 80) :
    (parN r R + 1 : ℝ) ≤ IntLat.TT 80 m β := by
  have one_le : (1 : ℝ) ≤ parN r R := mod_cast parN_pos hr
  have room : (2 * (4 * m) : ℝ) ≤ β := mod_cast (by omega : 2 * (4 * m) ≤ β)
  have factor : 2 * (4 * m : ℝ) ^ 80 ≤ β ^ 80 :=
    calc _ ≤ 2 ^ 80 * (4 * m : ℝ) ^ 80 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by positivity) _)
      _ = (2 * (4 * m : ℝ)) ^ 80 := (mul_pow ..).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) room _
  calc (parN r R + 1 : ℝ) ≤ 2 * parN r R := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h zero_le_two
    _ ≤ IntLat.TT 80 m β := (mul_left_comm ..).trans_le (mul_le_mul_of_nonneg_left factor (by positivity))

namespace Server

variable {t : ∀ q, Alg runSig (drawSig.Answer q)} (h : Server t)
  {m : ℕ} {G X : Matrix (Fin m) (Fin m) ℤ} {ε : ℚ} (hm : 1 ≤ m) (hG : Matrix.PosDef G)
include h hm hG

/-- Proposition 7.4 over the circuits: the probability of "failure". -/
theorem prob_shape (hX : IsShortDual G X ((12 * m) ^ 2)) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    ((shape G X ε).subst t).prob runLaws (· = none) ≤ .ofReal ε :=
  (h.refinesTop.prob_subst (shape_spec.asks.mono fun _ e => e ▸ shape_spec.valid hm hG hX) _).trans
    (shape_spec.prob hm hG hX h0 h1)

/-- Proposition 7.5 over the circuits: the probability of "failure". -/
theorem prob_dual (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : ((dual G ε).subst t).prob runLaws (· = none) ≤ .ofReal ε :=
  (h.refinesTop.prob_subst ((dual_spec.asks hm).mono fun _ h => h.valid hm hG) _).trans
    (dual_spec.prob hm hG h0 h1)

omit hG in
/-- Theorem 1.4 (a) over the circuits: every output. -/
theorem sure_prepare : ((prepare G).subst t).Sure runLaws.ans fun X => IsShortDual G X ((12 * m) ^ 2) :=
  h.refinesTop.sure_subst (prepare_spec.sure hm)

end Server

namespace Server

variable {t : ∀ q, Alg runSig (drawSig.Answer q)} (h : Server t) {Γ : Ctx} {m : Γ.ι → ℕ}
  {G X : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ} {ε : Γ.ι → ℚ} (hm : PolyU Γ m) (hG : Poly Γ G) (pos : ∀ i, 1 ≤ m i)
  (form : ∀ i, Matrix.PosDef (G i))

include h hm hG pos form

/-- Proposition 7.4 over the circuits: at most `N(m + 1, 145 m²) poly(β)` steps and qubits. -/
theorem timed_shape (hε : Poly Γ ε) (hX : Poly Γ X) (short : ∀ i, IsShortDual (G i) (X i) ((12 * m i) ^ 2)) :
    Timed Γ runAll (fun i => (shape (G i) (X i) (ε i)).subst t) (fun i => parN (m i + 1) (145 * m i ^ 2) + 1)
      fun i => parN (m i + 1) (145 * m i ^ 2) + 1 := by
  have diag i k : G i k k ≤ 2 ^ leafCount (G i) :=
    (le_abs_self _).trans (abs_le_of_leafCount (leafCount_entry_le (G i) k k))
  refine h.served.subst (ans₀ := ⊤) (fun _ _ _ _ => trivial)
    (fun _ => shape_spec.steps hm hG hX hε form hG.leafCount diag) (pbd_events_shape hm hε) (fun _ => ?calls) (.const 1)
    (fun i => ?valid) (cut_draws hm.bd fun _ => ?rank)
  case calls => exact (shape_spec.calls ..).trans_eq (by simp [one_add_one_eq_two])
  case valid =>
    exact shape_spec.asks.mono fun _ e =>
      e ▸ ⟨shape_spec.valid (pos i) (form i) (short i), by simp [shapeDraw, formDraw]⟩
  case rank => exact shape_spec.asks.mono fun _ e => e ▸ le_rfl

/-- Proposition 7.5 over the circuits: at most `N(m + 1, 145 m²) poly(β)` steps and qubits. -/
theorem timed_dual (hε : Poly Γ ε) :
    Timed Γ runAll (fun i => (dual (G i) (ε i)).subst t) (fun i => parN (m i + 1) (145 * m i ^ 2) + 1)
      fun i => parN (m i + 1) (145 * m i ^ 2) + 1 :=
  h.timed_dualBy hm hG pos form (fun _ _ ⟨_, _, _, _, e⟩ => e ▸ le_rfl) hε

/-- Theorem 1.4 (a) over the circuits: the expected number of steps, and the qubits. -/
theorem timed_prepare :
    Timed Γ runLaws (fun i => (prepare (G i)).subst t) (fun i => parN (m i + 1) (145 * m i ^ 2) + 1)
      fun i => parN (m i + 1) (145 * m i ^ 2) + 1 :=
  h.timed_prepareBy hm hG pos form fun _ _ ⟨_, _, _, _, e⟩ => e ▸ le_rfl

end Server

end QL.Sampler
