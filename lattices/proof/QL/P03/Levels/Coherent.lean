/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Levels.Lwe
import QL.P03.Levels.Analysis
public import QL.P03.Levels.Time
import QL.Run.Texts.OnTape
import QL.Text.Alg.Value.Compute
import QL.Run.Texts.Repeat
import QL.Quantum.Built.Party.Around
import QL.P03.Decoding.Reversed
import QL.Quantum.Built.Universal.Unitary
import QL.P02.Iterate.Checker
import QL.Algo.Problems.NonAdaptive
import QL.P03.PartOne.Bridge

/-! # Paper 3, Theorem 16.3: the algorithm with coherent calls to `𝒯`; the numbers of steps and calls -/

public section

namespace QL.P03

open P02 QL.Draw Euclid Matrix Real

noncomputable instance : LevelMeans :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun _ => inferInstance, inferInstance, inferInstance⟩

/-! ## The inputs -/

/-- A test of the bounds, and the computation of an overlattice. -/
structure Cover : Type 1 where
  ok : LweAt → TransQ → Prop
  text : ∀ (W : LweAt) (x : TransQ), Alg noInterface (OverData x.1 (min W.a.k x.1) W.a.q)

/-- The overlattice that is computed. -/
@[expose] noncomputable def Cover.data (c : Cover) (W : LweAt) (x : TransQ) : OverData x.1 (min W.a.k x.1) W.a.q :=
  (c.text W x).val

/-- The parameters with `n̄`, the numbers of input and output qubits of `𝒯`, and the input `(B, 2^t)`. -/
abbrev LvIn : Type := Par LweAt × TransQ

namespace LvIn

variable (z : LvIn)

/-- The parameters and `n̄`. -/
abbrev W : LweAt := z.1.1

/-- The parameters. -/
abbrev a : LweArgs := z.W.a

/-- `n̄` -/
abbrev nb : ℕ := z.W.n

/-- The number of input qubits of `𝒯`. -/
abbrev ins : ℕ := z.1.2.1.n

/-- The number of output qubits of `𝒯`. -/
abbrev outs : ℕ := z.1.2.2.n

/-- The input `(B, 2^t)` with its rank. -/
abbrev x : TransQ := z.2

/-- The numbers. -/
abbrev P : Lv := z.a.lv z.nb

/-- The rank. -/
abbrev n : ℕ := z.x.1
/-- The basis. -/
abbrev B : QMat z.n := z.x.2.1
/-- `2^t` -/
abbrev T : ℚ := z.x.2.2

/-- The input is in the range of the theorem. -/
structure Proper (dom : LweArgs → ℕ → Prop) : Prop extends z.P.Ok z.B z.T where
  range : LvRange dom z.a z.nb

theorem proper_of {dom} {z : LvIn} (range : LvRange dom z.a z.nb) (h : z.x.UpTo z.nb) : z.Proper dom :=
  have ⟨pos, le, basis, level⟩ := h
  ⟨⟨range.lv, ⟨pos, le⟩, isBasis_iff.1 basis, level⟩, range⟩

end LvIn

theorem LvIn.ctx {Γ : Ctx} {z : Γ.ι → LvIn} {dom} (h : Poly Γ z) (proper : ∀ i, (z i).Proper dom) :
    LvGiven Γ (fun i => (z i).P) (fun i => (z i).B) fun i => (z i).T :=
  have hW := h.fst.fst
  have hx := h.snd.sigma_snd
  ⟨poly_at_m hW, LweAt.polyU_n hW, poly_at_inv hW, LweArgs.poly_α (LweAt.poly_a hW), LweArgs.poly_δ (LweAt.poly_a hW),
    hx.fst, hx.snd, fun i => (proper i).toOk⟩

variable (c : Cover) (dom : LweArgs → ℕ → Prop)

/-- The input is in the range of the theorem and passes the test. -/
abbrev Cover.Passes (z : LvIn) : Prop := z.Proper dom ∧ c.ok z.W z.x

/-- What the proof of Theorem 16.3 uses of Proposition 15.6. -/
structure Cover.Good (A H : LweArgs → ℕ → ℝ) : Prop where
  ok : ∀ z : LvIn, z.Proper dom → area (fam (cols z.B)) (logb 2 z.T) ≤ A z.a z.nb →
    height (fam (cols z.B)) (logb 2 z.T) ≤ H z.a z.nb → c.ok z.W z.x
  sure : ∀ z, c.Passes dom z → (c.text z.W z.x).Sure ⊤ fun o => Covers (latM (matR z.B)) z.a.k z.a.q o.1 o.lab z.T
  poly_ok : Poly (.of {z : LvIn // z.Proper dom}) fun z => c.ok z.1.W z.1.x
  brisk : Brisk (.of {z // c.Passes dom z}) (fun _ => ⊤) fun z => c.text z.1.W z.1.x

namespace LvIn

variable (z : LvIn)

/-- The integer `p` of Appendix B.2. -/
@[expose, irreducible] noncomputable def p : ℕ := z.P.prec z.B z.T z.a.k z.a.p

/-- The parameters of the proof. -/
noncomputable abbrev params : Lv.Params z.n := z.P.params z.B z.T z.p

/-- `lg R` -/
noncomputable abbrev l : ℕ := z.P.lgR z.B z.T

/-- The number of bits of a coefficient of an output of the decoder. -/
@[expose] noncomputable def w : ℕ := z.l + 2 + Nat.clog 4 ⌈z.P.ϱ ^ 2 / z.P.σ z.T ^ 2 * maxNormSq (cols z.B)⌉₊

/-- The number of members of the basis. -/
abbrev len : ℕ := (cols z.B).length

/-- A bound for the number of calls in a run of the decoding algorithm. -/
noncomputable abbrev callsDec : ℕ := (z.P.steps + 1) * (nZero * z.a.count z.nb 18)

/-- A bound for the number of calls in the procedure of Corollary 2.7. -/
noncomputable abbrev callsShort : ℕ := 54 * (z.n + 5) * (2 * (2 * z.callsDec))

end LvIn

/-- The inputs that pass the test. -/
structure Cover.In : Type where
  val : LvIn
  passes : c.Passes dom val

/-- They come with the overlattice and the parameters. -/
noncomputable instance : Enc (c.In dom) := ⟨fun z => enc (z.1, c.data z.1.W z.1.x, z.1.params)⟩

variable {c dom}

theorem Cover.Good.spec {A H : LweArgs → ℕ → ℝ} (hc : c.Good dom A H) (z : c.In dom) :
    Covers (latM (matR z.1.B)) z.1.a.k z.1.a.q (c.data z.1.W z.1.x).1 (c.data z.1.W z.1.x).lab z.1.T :=
  hc.sure _ z.2 _ (hc.brisk.halts ⟨_, z.2⟩).out_val

instance (z : c.In dom) : NeZero z.1.a.q := z.2.1.range.valid.neZero

variable (c dom) in
/-- An input and a pair `(x, χ)`. -/
noncomputable abbrev Cover.EmbCtx : Ctx :=
  (Ctx.of (c.In dom)).ext (fun z => QVec z.1.n × ℚ) fun z => z.1.P.EmbAsk z.1.B z.1.T z.1.p

variable (c dom) in
/-- An input and a pair `(ū, χ)`. -/
noncomputable abbrev Cover.TorCtx : Ctx :=
  (Ctx.of (c.In dom)).ext (fun z => QVec z.1.n × ℚ) fun z => z.1.P.TorAsk z.1.p

/-- The overlattice. -/
noncomputable abbrev Cover.In.over (z : c.In dom) : OverData z.1.n (min z.1.a.k z.1.n) z.1.a.q := c.data z.1.W z.1.x

/-- The inputs of `𝒯`. -/
abbrev Cover.In.Query (z : c.In dom) : Type := P02.Query z.1.a.k z.1.a.m z.1.a.q z.1.a.p

/-- The input on which `𝒟_(x,χ)` runs `𝒯`; the bits hold the grid point. -/
@[expose] noncomputable def Cover.In.inEmb (z : c.In dom) (q : QVec z.1.n × ℚ) (b : Fin ((z.1.n + 1) * z.1.p) → Bool) :
    Alg coinSig z.Query :=
  P03.inEmb z.over.1 z.over.lab (z.1.P.σ z.1.T) q.2 z.1.p _ _ _ z.1.B q.1 (vecOfBits _ z.1.p _ b)

/-- The input on which `𝒟'_(ū,χ)` runs `𝒯`; the bits hold the grid point. -/
@[expose] noncomputable def Cover.In.inTorus (z : c.In dom) (q : QVec z.1.n × ℚ) (b : Fin (z.1.n * z.1.p) → Bool) :
    Alg coinSig z.Query :=
  P03.inTorus z.over.1 z.over.lab (z.1.P.σ z.1.T) q.2 z.1.p _ _ _ z.1.B q.1 (vecOfBits _ z.1.p _ b)

/-! ## Circuits that run the test once -/

/-- On the bits `b`, the box `β'` draws an input by `t b` and runs the test `β` on it. -/
@[expose] def RunsOn {a o N : ℕ} {I : Type} [Enc I] (t : (Fin N → Bool) → Alg coinSig I) (β : HBox a o)
    (β' : HBox N 1) : Prop :=
  ∀ b, ∃ μ, (t b).Dist .fair μ ∧ ((β'.law b).map (· 0)).real true = (β.test I).accepts μ

section
variable [HMode] [Phase] [Among] {Γ : Ctx} {a o N : Γ.ι → ℕ} {I : Γ.ι → Type} [∀ i, Enc (I i)]

/-- The law of the answer of the box to a string of bits. -/
private noncomputable def bitsLaw {a o : ℕ} (β : HBox a o) (x : List Bool) : PMF (Option Bool) :=
  (β.law (padTo a x)).map fun z => if x.length ≤ a then (List.ofFn z).head? else none

omit [HMode] [Phase] [Among] in
private theorem dist_testOn {a o : ℕ} {I : Type} [Enc I] (β : HBox a o) {t : Alg coinSig I} {ω r}
    (out : (t.hosted Alg.tape ω).Out ⊤ r) : (testOn t ω).Dist (.one (bitsLaw β))
      ((t.onTape ω).elim (.pure false) fun y => (β.test I y).map (· == some true)) := by
  rw [Alg.onTape, out.val_eq]
  refine ((out.computed.dist _).bind (κ := fun r => (r.map Prod.fst).elim (.pure false) fun y =>
    (β.test I y).map (· == some true)) ?_).congr (PMF.pure_bind ..)
  rintro (_ | y) -
  · exact .pure _
  · refine ((Alg.Law.ask rfl).map _).congr (congrArg _ ?_)
    simp only [bitsLaw, HBox.test]
    split <;> simp [PMF.map_const']

/-- The part of the circuit that follows the Hadamard gates. -/
private theorem reversed_testOn {Q : QCtx} {a o : Q.par.ι → ℕ} {I : Q.all.ι → Type} [∀ j, Enc (I j)]
    [∀ j, Enc.Injective (I j)] {t : ∀ j, Alg coinSig (I j)} {ω : Q.all.ι → List Bool} (hQ : Q.Ok) (ha : PolyU Q.par a)
    (ho : PolyU Q.par o) (ht : Brisk Q.all (fun _ => ⊤) t) (hω : Poly Q.all ω)
    (enough : ∀ j, ((t j).onTape (ω j)).isSome) : HReversed Q a o (fun _ => 4) (fun _ => 1) (S := fun _ => testSig)
      (fun _ _ _ 𝓢 => runBits 𝓢) fun j => testOn (t j) (ω j) := by
  have input := HReversed.compute (a := a) (o := o) (N := fun _ => 4) (S := fun _ => testSig)
    (R := fun _ _ _ 𝓢 => runBits 𝓢) hQ (ht.hosted_tape hω)
  let Q' := Q.ext _ fun j => ((t j).hosted Alg.tape (ω j)).compute.Out (S := testSig) ⊤
  have hQ' : Q'.Ok := input.next
  have some (p : Q'.all.ι) : p.2.1.isSome := by
    simpa [Alg.onTape, (Alg.out_compute.1 p.2.2).val_eq] using enough p.1
  have bits : Poly Q'.all fun p => bitsOf (p.2.1.get (some p)).1 := (Poly.var.option_get).fst.bitsOf
  have called := HCalls.runHeld hQ' ha ho (x := fun p k => (bitsOf (p.2.1.get (some p)).1).getD k false)
    (.pad_bits (hQ'.poly ha) bits)
  have answer := called.map
    (f := fun p z => if (bitsOf (p.2.1.get (some p)).1).length ≤ a (Q.π p.1) then (List.ofFn z).head? else none)
    (.ite (bits.list_length.nat_le (PolyU.toPoly (hQ'.poly ha))).weaken (by poly) .none)
    (P' := ⊤) (.of_small (by size)) fun _ _ _ => trivial
  have run := HReversed.ask (Q := Q') (S := fun _ => testSig) (R := fun _ _ _ 𝓢 => runBits 𝓢) answer
    fun _ => le_rfl
  have verdict : Poly (Q'.all.ext (fun _ => Option Bool) fun p =>
      (Alg.ask (S := testSig) (bitsOf (p.2.1.get (some p)).1)).Out ⊤) fun p => p.2.1 == .some true := by poly
  have test := run.bind (k := fun _ z => .pure (z == .some true)) (.pure run.next verdict)
  refine (input.bind (test.congr fun p => ?_)).mono fun _ => le_rfl
  conv_rhs => rw [← Option.some_get (some p)]
  rfl

theorem exists_runsTest [∀ i, Enc.Injective (I i)] {t : ∀ i, (Fin (N i) → Bool) → Alg coinSig (I i)}
    (hΓ : (QCtx.of Γ).Ok) (ha : PolyU Γ a) (ho : PolyU Γ o) (bits : PolyU Γ N)
    (ht : Brisk (Γ.all fun i => Fin (N i) → Bool) (fun _ => ⊤) fun y => t y.1 y.2.1) :
    ∃ U, HUnits Γ a o (fun _ => 1) (fun i _ => testing (t i)) (fun i => RunsOn (t i)) U := by
  have inputs : Small Γ (fun i => Fin (N i) → Bool) ⊤ := by size
  obtain ⟨_, bound, enough⟩ := ht.exists_coins
  obtain ⟨_, bound, le⟩ := bound.of_ext inputs
  obtain ⟨len, hlen, le'⟩ := hΓ.unary _ bound
  have long (i b) : (t i b).total ⊤ id ≤ len i :=
    (enough ⟨i, b, trivial⟩).trans (Nat.cast_le.2 ((le i b trivial).trans (le' i)))
  have dist (i b) := ht.exists_dist ⟨i, b, trivial⟩
  have ends (i b) (ω : Fin (len i) → Bool) : ((t i b).onTape (.ofFn ω)).isSome :=
    (dist i b).elim fun _ hμ => hμ.isSome_onTape (by simpa using long i b)
  have reversed := reversed_testOn (Q := .drawn Γ N len) (hΓ.drawn bits hlen) ha ho (t := fun j => t j.1.1 j.1.2.1)
    (ω := fun j => .ofFn j.2.1) ht.weaken Poly.var.ofFn_fun fun _ => ends ..
  obtain ⟨U, hU, ⟨_, bound, cost⟩, spec⟩ := HReversed.exists_unit hΓ bits hlen (P := ⊤)
    (t := fun i b ω => testOn (t i b) (.ofFn ω)) (code := fun _ z (_ : Fin 1) => z) (.un_const 1) reversed .bool
    (fun _ _ _ _ _ => trivial) (.fun_const (.fin (.const _)) .var)
  choose wf calls builds law using spec
  refine ⟨U, hU, ((PBd.const 5).mul bound).of_le cost, wf, fun i => (calls i).1,
    fun i => have ⟨r, C, follows, builds⟩ := builds i
      builds.mono fun _ _ built => ⟨len i, r, C, fun b ω => ⟨ends i b ω, follows _ _ _ b ω⟩, built⟩,
    fun i β env b => (dist i b).imp fun μ hμ => ⟨hμ, ?_⟩⟩
  have hosted := Brisk.hosted_tape (Γ := (QCtx.drawn Γ N len).all) ht.weaken Poly.var.ofFn_fun
  have out ω := (hosted.halts ⟨⟨i, b, trivial⟩, ω, trivial⟩).out_val
  have tape := hμ.onTape (long i b)
  rw [Cryptography.coins_eq_uniform, PMF.map_comp] at tape
  have mixed := congrArg (PMF.bind · fun y : Option (I i) =>
    y.elim (.pure false) fun y => (β.test _ y).map (· == some true)) tape
  simp only [PMF.bind_map] at mixed
  rw [law i β _ (fun _ => ((Caller.HasLaw.run β _).shown _).map _) env b _ fun ω => dist_testOn β (out ω),
    PMF.map_comp, ← PMF.pr_singleton, PMF.pr_map, Common.RandomFunction.accepts, PMF.pr_bind (μ := μ)]
  refine (congrArg (PMF.prob · _) mixed).trans ((PMF.pr_bind ..).trans ?_)
  congr 1 with x
  rw [Function.comp, Option.elim_some, PMF.pr_map]
  congr 1 with (_ | _ | _) <;> simp

end

/-! ## The data are computed -/

open Alg

variable {A H : LweArgs → ℕ → ℝ}

theorem LvIn.poly_p {Γ : Ctx} {v : Γ.ι → LvIn} (hv : Poly Γ v) (proper : ∀ i, (v i).Proper dom) :
    PolyU Γ fun i => (v i).p := by
  have g := LvIn.ctx hv proper
  unfold LvIn.p
  exact poly_gridPrec g.hB g.σ g.hα g.eps (poly_at_k hv.fst.fst).toPoly g.hm.toPoly (poly_at_p hv.fst.fst)

section
variable {Γ : Ctx} {z : Γ.ι → c.In dom} (hz : Poly Γ z)
include hz

private theorem Cover.parts : Poly Γ fun i => ((z i).1, c.data (z i).1.W (z i).1.x, (z i).1.params) := hz

theorem Cover.ctx : LvCtx Γ (fun i => (z i).1.P) (fun i => (z i).1.B) (fun i => (z i).1.T) fun i => (z i).1.p :=
  (LvIn.ctx (parts hz).fst fun i => (z i).2.1).ctx (parts hz).snd.snd (LvIn.poly_p (parts hz).fst fun i => (z i).2.1).bd

theorem Cover.poly_par : Poly Γ fun i => (z i).1.1 := (parts hz).fst.fst

theorem Cover.poly_p : PolyU Γ fun i => (z i).1.p := (ctx hz).hp

theorem Cover.poly_len : PolyU Γ fun i => (z i).1.len := (ctx hz).cols.un_length

theorem Cover.poly_w : PolyU Γ fun i => (z i).1.w := by
  poly [LvIn.w, (ctx hz).lgR, (ctx hz).ϱ, (ctx hz).σ, (ctx hz).cols]

end

/-- The situations whose input passes the test, with the overlattice and the parameters. -/
abbrev Cover.Passing (c : Cover) (dom : LweArgs → ℕ → Prop) {Γ : Ctx} (v : Γ.ι → LvIn) : Ctx :=
  Γ.ext (fun i => OverData (v i).n (min (v i).a.k (v i).n) (v i).a.q × Lv.Params (v i).n) fun i y =>
    c.Passes dom (v i) ∧ y = (c.data (v i).W (v i).x, (v i).params)

theorem Cover.poly_passing {Γ : Ctx} {v : Γ.ι → LvIn} (hv : Poly Γ v) :
    Poly (c.Passing dom v) fun i => (⟨v i.1, i.2.2.1⟩ : c.In dom) :=
  hv.weaken.mk (Poly.var.congr fun i => i.2.2.2)

private theorem Cover.Good.pairData (hc : c.Good dom A H) {Γ : Ctx} {z : Γ.ι → c.In dom} (hz : Poly Γ z) {χ : Γ.ι → ℚ}
    (hχ : Poly Γ χ) {x : ∀ i, QVec (z i).1.n} (hx : Poly Γ x) : PairData Γ (fun i => (z i).1.a.k)
      (fun i => (z i).1.a.m) (fun i => (z i).1.a.p) (fun i => (z i).1.p) (fun i => (z i).1.B)
      (fun i => (z i).over.1) (fun i => (z i).over.lab) (fun i => (z i).1.P.σ (z i).1.T) χ x := by
  have hW := (Cover.poly_par hz).fst
  have hq := LweArgs.poly_q (LweAt.poly_a hW)
  have g := Cover.ctx hz
  have data := (Cover.parts hz).snd.fst
  have rank := (poly_at_k hW).un_min_left g.hn.toPoly
  exact ⟨poly_at_k hW, rank, g.hm, hq, poly_at_p hW, Cover.poly_p hz, g.hB, data.fst,
    fun le _ => OverData.poly_lab (rank.le le) (hq.le le) (data.le le), g.σ, hχ, hx,
    fun i => (g.ok i).wide (hc.spec (z i))⟩

/-! ## The registers of the decoder -/

/-- The output of the decoding algorithm has coefficients of at most `w` bits. -/
theorem two_mul_abs_lt {z : LvIn} (h : z.Proper dom) {x : Coset z.len z.l} {v : Coefficients z.len}
    (hv : v = (fun j => ((x j).val : ℤ)) ∨ P02.normSq (gptQ (cols z.B) z.l v) ≤ z.P.ϱ ^ 2 / z.P.σ z.T ^ 2) (j) :
    2 * |v j| < 2 ^ z.w := by
  set a := Nat.clog 4 ⌈z.P.ϱ ^ 2 / z.P.σ z.T ^ 2 * maxNormSq (cols z.B)⌉₊
  suffices |v j| ≤ 2 ^ z.l * 2 ^ a by
    rw [show z.w = z.l + 2 + a from rfl, pow_add, pow_add]
    linarith [show (0 : ℤ) < 2 ^ z.l * 2 ^ a by positivity]
  obtain rfl | hv := hv
  · rw [Nat.abs_cast]
    exact_mod_cast (x j).val_lt.le.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have sq_le : (v j / 2 ^ z.l : ℚ) ^ 2 ≤ (2 ^ a) ^ 2 :=
    calc _ ≤ P02.normSq (gptQ (cols z.B) z.l v) * P02.normSq (cols z.B)[j] := by
          simpa only [← gptQ_dotProduct h.indep, P02.normSq, dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq ..
      _ ≤ z.P.ϱ ^ 2 / z.P.σ z.T ^ 2 * maxNormSq (cols z.B) :=
        mul_le_mul hv (le_maxNormSq (List.getElem_mem _)) (dotProduct_self_nonneg _) (by positivity)
      _ ≤ (4 ^ a : ℕ) := (Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_pow_clog (by norm_num) _))
      _ = _ := by
        rw [pow_right_comm]
        norm_num
  have abs_le : |(v j / 2 ^ z.l : ℚ)| ≤ 2 ^ a := abs_le_of_sq_le_sq sq_le (by positivity)
  rw [abs_div, abs_of_pos (a := (2 : ℚ) ^ z.l) (by positivity), div_le_iff₀' (by positivity)] at abs_le
  exact_mod_cast abs_le

/-- The parameters and the number of bits that the inputs `(B, 2^t)` take at most. -/
abbrev DecPar (dom : LweArgs → ℕ → Prop) : Type := {w : Par LweAt × UnaryNumber // LvRange dom w.1.1.a w.1.1.n}

namespace DecPar

variable (w : DecPar dom)

/-- The parameters. -/
abbrev a : LweArgs := w.1.1.1.a

/-- `n̄` -/
abbrev nb : ℕ := w.1.1.1.n

/-- The number of input qubits of `𝒯`. -/
abbrev ins : ℕ := w.1.1.2.1.n

/-- The number of output qubits of `𝒯`. -/
abbrev outs : ℕ := w.1.1.2.2.n

/-- The numbers. -/
abbrev P : Lv := w.a.lv w.nb

/-- The number of bits of the inputs. -/
abbrev bits : ℕ := w.1.2.n

/-- The parameters with the input `x`. -/
abbrev on (x : TransQ) : LvIn := (w.1.1, x)

/-- The input `x` is in the range of the theorem and takes at most `w.bits` bits. -/
abbrev Takes (x : TransQ) : Prop := x.Within w.nb w.bits

theorem proper {x} (h : w.Takes x) : (w.on x).Proper dom := LvIn.proper_of w.2 h.2

/-- The content of the input register. -/
noncomputable abbrev code (z : w.P.Coded) : List Bool :=
  .ofFn (padTo w.bits (enc z.1).prefixCode) ++ .ofFn (vecBits (w.on z.1).l z.2)

theorem small_takes : Small (.of (DecPar dom)) _ Takes :=
  .of_le (PolyU.bd Poly.self.val.snd) fun _ x fits =>
    le_trans (by have := (enc x).length_prefixCode; unfold leafCount; omega) fits.1

theorem ctx {Δ : Ctx} {φ : Δ.ι → DecPar dom} (hφ : Poly Δ fun p => (φ p).1) {x} (hx : Poly Δ x)
    (takes : ∀ p, (φ p).Takes (x p)) :
    LvGiven Δ (fun p => ((φ p).on (x p)).P) (fun p => ((φ p).on (x p)).B) fun p => ((φ p).on (x p)).T :=
  LvIn.ctx (z := fun p => (φ p).on (x p)) (hφ.fst.mk hx) fun p => (φ p).proper (takes p)

theorem padTo_code {M : ℕ} (z : w.P.Coded) :
    padTo (w.bits + M) (w.code z) =
      Fin.append (padTo w.bits (enc z.1).prefixCode) (padTo M (.ofFn (vecBits (w.on z.1).l z.2))) := by
  funext k
  induction k using Fin.addCases <;> simp [padTo, List.getElem?_append_left, List.getElem?_append_right]

/-- The bound for the number of calls depends on the parameters only; it is computed with the input `((1), 1)`. -/
theorem poly_count : PolyU (.of (DecPar dom)) fun w => (w.on ⟨1, 1, 1⟩).callsDec := by
  have hw : Poly (.of (DecPar dom)) fun w => w.1 := Poly.self.val
  have proper (w : DecPar dom) : (w.on ⟨1, 1, 1⟩).Proper dom :=
    ⟨⟨w.2.lv, ⟨le_rfl, le_trans (by norm_num [nLv]) w.2.large⟩, by simp [LvIn.B], one_pos⟩, w.2⟩
  exact (LvIn.ctx (hw.fst.mk (.const _)) proper).steps.un_succ.un_mul (.un_mul (.const _) (poly_at_count hw.fst.fst _))

/-- The registers for the coset and the output. -/
theorem exists_registers : ∃ M, PolyU (.of (DecPar dom)) M ∧
    ∀ w x, w.Takes x → (w.on x).len * (w.on x).l + (w.on x).len * (w.on x).w ≤ M w := by
  let Γ := Ctx.of (DecPar dom)
  have hw : Poly Γ fun w => w.1 := Poly.self.val
  have g := DecPar.ctx (Δ := Γ.ext _ DecPar.Takes) hw.weaken .var (·.2.2)
  have width : PolyU (Γ.ext _ DecPar.Takes) fun p => (p.1.on p.2.1).w := by poly [LvIn.w, g.lgR, g.ϱ, g.σ, g.cols]
  obtain ⟨_, bound, le_bound⟩ :=
    ((g.cols.un_length.un_mul g.lgR).un_add (g.cols.un_length.un_mul width)).bd.of_ext DecPar.small_takes
  obtain ⟨M, hM, bound_le⟩ := (ok_of (δ := DecPar dom)).unary _ bound
  exact ⟨M, hM, fun w x hx => (le_bound w x hx).trans (bound_le w)⟩

/-- The input is read off its code. -/
theorem exists_back {M : DecPar dom → ℕ} (hM : PolyU (.of (DecPar dom)) M)
    (width : ∀ w x, w.Takes x → (w.on x).len * (w.on x).l + (w.on x).len * (w.on x).w ≤ M w) :
    let In (w : DecPar dom) (z : w.P.Coded) : Prop := w.Takes z.1
    let Coded (w : DecPar dom) (b : Fin (w.bits + M w) → Bool) : Prop := ∃ z, In w z ∧ b = padTo _ (w.code z)
    ∃ back : ∀ w, Subtype (Coded w) → Subtype (In w),
      ((Ctx.of (DecPar dom)).ext _ Coded).Le ((Ctx.of (DecPar dom)).ext _ In) (fun p => ⟨p.1, back p.1 p.2⟩) ∧
        ∀ w z hz, back w ⟨_, z, hz, rfl⟩ = ⟨z, hz⟩ := by
  intro In Coded
  let Γ := Ctx.of (DecPar dom)
  have hw : Poly Γ fun w => w.1 := Poly.self.val
  have bits : PolyU Γ DecPar.bits := hw.snd
  have parse {w z} (hz : In w z) : BinaryTree.parse (.ofFn (padTo (w.bits + M w) (w.code z))) = enc z.1 := by
    rw [DecPar.padTo_code, List.ofFn_fin_append, ofFn_padTo hz.1, List.append_assoc, BinaryTree.parse_prefixCode_append]
  have coset {w z} (hz : In w z) : vecOfBits _ (w.on z.1).l _ (padTo _ (.ofFn fun k : Fin (M w) =>
      padTo (w.bits + M w) (w.code z) (k.natAdd _))) = z.2 := by
    simp only [DecPar.padTo_code, Fin.append_right]
    rw [padTo_ofFn_padTo (le_of_add_le_left (width w _ hz)), vecOfBits_vecBits le_rfl]
  let back w (b : Subtype (Coded w)) : Subtype (In w) := ⟨b.2.choose, b.2.choose_spec.1⟩
  have unique {w z z'} (hz : In w z) (hz' : In w z') (e : padTo (w.bits + M w) (w.code z) = padTo _ (w.code z')) :
      z' = z := by
    obtain ⟨x, y⟩ := z
    obtain ⟨x', y'⟩ := z'
    obtain rfl : x' = x := Enc.Injective.inj ((parse hz').symm.trans (e ▸ parse hz))
    exact congrArg _ ((coset hz').symm.trans (e ▸ coset hz))
  have back_code w z hz : back w ⟨_, z, hz, rfl⟩ = ⟨z, hz⟩ :=
    have ⟨hz', e⟩ := Exists.choose_spec (⟨z, hz, rfl⟩ : Coded w _)
    Subtype.ext (unique hz hz' e)
  have first : Poly (Γ.ext _ Coded) fun p => (back p.1 p.2).1.1 :=
    Poly.resize_small (PolyT.congr Poly.var.ofFn_fun.val_parse fun p =>
      (congrArg (fun b => BinaryTree.parse (.ofFn b)) p.2.2.choose_spec.2).trans (parse p.2.2.choose_spec.1))
      DecPar.small_takes.weaken fun p => (back p.1 p.2).2
  have g₁ := DecPar.ctx hw.weaken first fun p => (back p.1 p.2).2
  have rest : Poly (Γ.ext _ Coded) fun p (k : Fin (M p.1)) => p.2.1 (k.natAdd _) := by
    have all : Poly (Γ.ext _ Coded) fun p => p.2.1 := .var
    have place : Poly ((Γ.ext _ Coded).all fun p => Fin (M p.1)) fun q => q.2.1.natAdd q.1.1.bits :=
      bits.toPoly.weaken.weaken.fin_natAdd .var
    exact .lam (.fin hM.weaken) (all.weaken.app place)
  have second : Poly (Γ.ext _ Coded) fun p => (back p.1 p.2).1.2 :=
    (poly_coset g₁.cols.un_length g₁.lgR (.pad_bits (g₁.cols.un_length.un_mul g₁.lgR) rest.ofFn_fun)).congr fun p =>
      (congrArg (fun b : Fin _ → Bool => vecOfBits _ _ _ (padTo _ (.ofFn fun k : Fin (M p.1) => b (k.natAdd _))))
        p.2.2.choose_spec.2).trans (coset p.2.2.choose_spec.1)
  exact ⟨back, Ctx.Le.refl.ext.cut (first.sigma_mk second) fun p => (back p.1 p.2).2, back_code⟩

end DecPar

/-! ## The circuits of the proof -/

variable [HMode] [Phase] [Among]

/-- P03, proof of Theorem 16.3: one circuit serves for `χ` and all `x` of `b` bits. It uses `x` only as a control and
contains one copy of `𝒯`; it is computed from `(B, t)`, `χ` and `b`. -/
theorem exists_embTest (hc : c.Good dom A H) :
    ∃ U : ∀ w : c.In dom × ℚ × UnaryNumber, HUnit (w.2.2.n + (w.1.1.n + 1) * w.1.1.p) 1,
    HUnits (.of _) (·.1.1.ins) (·.1.1.outs) (fun _ => 1)
      (fun w _ => w.1.1.P.embTest w.1.1.a.k w.1.1.a.p w.1.1.B w.1.1.T w.1.1.p w.1.over w.2.1 w.2.2.n)
      (fun w => RunsOn fun y => inEmb w.1.over.1 w.1.over.lab (w.1.1.P.σ w.1.1.T) w.2.1 w.1.1.p w.1.1.a.k w.1.1.a.m
        w.1.1.a.p w.1.1.B ((Common.reading (true :: .ofFn y)).getD 0) (vecOfBits _ w.1.1.p _ (y ∘ .natAdd w.2.2.n)))
      U := by
  have hw : Poly (.of (c.In dom × ℚ × UnaryNumber)) (·) := .self
  have hn := (Cover.ctx hw.fst).hn
  have hp := Cover.poly_p hw.fst
  have grid := hn.un_succ.un_mul hp
  let N (w : c.In dom × ℚ × UnaryNumber) := w.2.2.n + (w.1.1.n + 1) * w.1.1.p
  let Δ := (Ctx.of (c.In dom × ℚ × UnaryNumber)).all fun w => Fin (N w) → Bool
  have input : Poly Δ (·.2.1) := .var
  have hx : Poly Δ fun y => ((Common.reading (true :: .ofFn y.2.1)).getD 0 : QVec y.1.1.1.n) :=
    (Poly.reading (.pi (.fin hn.weaken) .rat) ((Poly.const true).cons input.ofFn_fun)).option_getD (poly_zero hn.weaken)
  have point : Poly Δ fun y => y.2.1 ∘ Fin.natAdd y.1.2.2.n := .fun_comp (.fin grid.weaken)
    (input.weaken.app ((PolyU.toPoly hw.snd.snd).weaken.weaken.fin_natAdd .var))
  exact exists_runsTest (Γ := .of _) (N := N) ok_of (Cover.poly_par hw.fst).snd.fst
    (Cover.poly_par hw.fst).snd.snd (.un_add hw.snd.snd grid)
    ((hc.pairData hw.fst.weaken hw.snd.fst.weaken hx).brisk_inEmb (poly_coset hn.un_succ.weaken hp.weaken point) :)

/-- The bits of `x` are written into the input register of this circuit. -/
theorem exists_emb (hc : c.Good dom A H) : ∃ U, HUnits (c.EmbCtx dom) (·.1.1.ins) (·.1.1.outs) (fun _ => 1)
    (fun y _ => y.1.1.P.embAt y.1.1.a.k y.1.1.a.p y.1.1.B y.1.1.T y.1.1.p y.1.over y.2.1)
    (fun y => RunsOn (y.1.inEmb y.2.1)) U := by
  obtain ⟨U, hU⟩ := exists_embTest hc
  have hq : Poly (c.EmbCtx dom) (·.2.1) := .var
  obtain ⟨σ, named, built⟩ := (hU.le (Δ := c.EmbCtx dom) (φ := fun y => (y.1, y.2.1.2, ⟨(bitsOf y.2.1.1).length⟩))
    (.call (Poly.self.weaken.mk (hq.snd.mk hq.fst.bitsOf.un_length)))).exists_sockets
  refine ⟨_, (named.fix hq.fst.bitsOf.list_get).mono ?_ (fun _ => le_rfl) ?_⟩
  · rintro ⟨z, ⟨x, χ⟩, _⟩ β β'' - ⟨β', runs, law⟩ b
    have read : Common.reading (true :: .ofFn (Fin.append (bitsOf x).get b)) = some x :=
      Common.reading_eq_some.2 (by simp [List.ofFn_fin_append])
    have point : Fin.append (bitsOf x).get b ∘ .natAdd _ = b := funext (Fin.append_right _ b)
    simpa only [law, read, point, Option.getD_some, Cover.In.inEmb] using runs (Fin.append (bitsOf x).get b)
  · rintro y 𝓑 _ ready ⟨⟩
    exact ⟨_, built y 𝓑 ready, rfl⟩

theorem exists_tor (hc : c.Good dom A H) : ∃ U, HUnits (c.TorCtx dom) (·.1.1.ins) (·.1.1.outs) (fun _ => 1)
    (fun y _ => testing (y.1.inTorus y.2.1)) (fun y => RunsOn (y.1.inTorus y.2.1)) U :=
  have hz : Poly (c.TorCtx dom) (·.1) := Poly.self.weaken
  have hq : Poly (c.TorCtx dom) (·.2.1) := .var
  have hn := (Cover.ctx hz).hn
  exists_runsTest (ok_of.extPar ..) (Cover.poly_par hz).snd.fst (Cover.poly_par hz).snd.snd
    (hn.un_mul (Cover.poly_p hz)) ((hc.pairData hz.weaken hq.snd.weaken hq.fst.weaken).brisk_inTorus
      (fun y => y.1.2.2.1) (poly_coset hn.weaken (Cover.poly_p hz).weaken .var))

end QL.P03
