/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Built.Universal.Unitary
import QL.Quantum.Built.Universal.Basic
public import QL.P03.Sivp.FromLwe
public import QL.P03.Levels.Theorem
import QL.P03.Quick
import QL.P02.Iterate.Checker

/-! # Paper 3: programs for Theorems 16.3 and B, Proposition 16.5, Remark 18.7 and Lemma 18.8 -/

public section

namespace QL.P03

open QL.Common Real

section
variable {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Gates.Turned G]

/-! ## The algorithm `ℛ` -/

section
variable {dom : LweArgs → ℕ → Prop} {A H : LweArgs → ℕ → ℝ}

variable (G) in
/-- A run of the algorithm `ℛ` with a given circuit. -/
private structure Run (r : LweArgs → ℕ → Prop) : Type where
  a : LweArgs
  n : ℕ
  V : QuantumCircuit G
  q : TransQ
  range : r a n
  broken : a.Broken V
  upTo : q.UpTo n

private theorem exists_transfers {T : Circuits → _} {τ₀} (words : Words G τ₀)
    (hR : ∀ [HMode] [Phase] [Among] [τ : Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow],
      LweTransfers dom A H (T τ)) : ∃ᵈ (s : MadeA) (s' : MadeM) (d : ℕ), ∀ _ : Form, ∀ e a n, 2 * eLv ≤ e →
      LvRange dom a n → TransfersWithin G cLv e (.made s s' d) a n (A a n) (H a n)
        (T ⟨Form.turns τ₀, Form.gates G⟩ (a.lv n) a.k a.p a.q) := by
  let Γ := told (fun j : Run G (LvRange dom) => j.a.scale j.n) fun j => (((j.a, j.n), j.q), unary j.V.inputQubits,
    unary j.V.outputQubits)
  have given :
      Poly Γ fun j => (UnaryNumber.mk (j.a.scale j.n), ((j.a, j.n), j.q), unary j.V.inputQubits,
        unary j.V.outputQubits) := .given
  have time : PBd Γ fun j => j.a.scale j.n := PolyU.bd given.fst
  have inputs : PBd Γ fun j => j.V.inputQubits := given.snd.snd.fst.un_length.bd.of_le fun _ => List.length_replicate.ge
  have input : Poly Γ fun j => ((j.a, j.n), j.q) := given.snd.fst
  have rank : PolyU Γ fun j => j.n := .of_bd input.fst.snd (time.of_le fun j => by unfold LweArgs.scale; omega)
  have par : Poly Γ fun j => LweAt.mk j.a j.n :=
    poly_at_of input.fst.fst rank time inputs fun j => j.broken.le j.range.valid
  obtain ⟨s, s', d, uses⟩ := exists_obeying words hR (κ := Run G (LvRange dom)) (g := fun j => ((j.a, j.n), j.q))
    (i := fun j => ⟨⟨j.a, j.n⟩, j.range⟩) (·.broken.wf) (·.upTo) (Poly.mk par input.snd)
    (fun given => LweArgs.poly_scale given.fst.fst given.fst.snd) fun j => j.range.valid.one_le_scale _
  refine ⟨s, s', d, fun φ => ?_⟩
  obtain ⟨E, _, red, uses⟩ := uses φ
  intro e a n le_e range V tester hV
  have calls := range.valid.count_le range.two_le le_e
  refine ⟨fun q hq => ((uses ⟨a, n, V, q, range, hV, TransQ.upTo_of_inst hq⟩).1 _ calls).mono fun μ hμ => ?_,
    fun q pos le basis level => ?_⟩
  swap
  · obtain ⟨halts, obeys⟩ := uses ⟨a, n, V, q, range, hV, pos, le, basis, level⟩
    exact ⟨(halts _ calls).mono fun _ _ => trivial, obeys⟩
  · have tells : a.Tells (V.box hV.wf V.blank E) := by simpa [LweArgs.By, tester] using hV.by E
    exact red.le_wins (w := (⟨⟨a, n⟩, range⟩, ⟨V.inputQubits⟩, ⟨V.outputQubits⟩)) tells hμ hq

end

variable (G) in
/-- P03 Theorem 16.3, with `C = 10^17`, from the rank `1000` on. The hypotheses can be satisfied:
`exists_transferRange`, `exists_transfer_inst`. -/
theorem exists_transferFromLWE :
    ∃ᵈ (s : MadeA) (s' : MadeM) (d : ℕ), TransferFromLWE G nLv cLv (2 * eLv) (.made s s' d) := by
  obtain ⟨τ₀, words⟩ := exists_words G
  obtain ⟨s, s', d, transfers⟩ := exists_transfers words levels_pow
  refine ⟨s, s', d, inferInstance, LevelMeans.quick, fun φ => ⟨Form.quickTurns words, fun a l n ha hq hn lt => ?_⟩⟩
  obtain rfl : l = Nat.log 2 a.q := by rw [hq, Nat.log_pow one_lt_two]
  exact transfers φ _ a n le_rfl ⟨ha, hn, hq, lt⟩

variable (G) in
/-- P03 Proposition 16.5. The hypotheses can be satisfied: `exists_minimaRange`. -/
theorem exists_minimaFromLWE :
    ∃ᵈ (s : MadeA) (s' : MadeM) (d : ℕ), MinimaFromLWE G nLv cMin (2 * eMin) (.made s s' d) := by
  obtain ⟨τ₀, words⟩ := exists_words G
  obtain ⟨s, s', d, solves⟩ := FindsFrom.exists_both G words exists_minima fun _ _ ⟨valid, large, _⟩ =>
    ⟨valid, le_trans (by norm_num [nLv]) large⟩
  exact ⟨s, s', d, inferInstance, cLv, LevelMeans.quick, by norm_num [cMin, cLv], fun φ => ⟨Form.quickTurns words,
    fun a l n V ha hq hn hQ hk hV => solves φ _ a n V le_rfl ⟨ha, hn, l, hq, hQ, hk⟩ hV⟩⟩

/-! ## Theorem B and Remark 18.7 -/

private theorem LweArgs.InRange'.mono {a : LweArgs} {n : ℕ} {ξ ξ' C : ℝ} (h : a.InRange' ξ C n) (hξ : 1 ≤ ξ)
    (le : ξ ≤ ξ') : a.InRange' ξ' C n := by
  obtain ⟨valid, two_le, hQ, hn⟩ := h
  refine ⟨valid, two_le, hQ, hn.trans (mul_le_mul_of_nonneg_right le ?_)⟩
  exact nonneg_of_mul_nonneg_right (n.cast_nonneg.trans hn) (one_pos.trans_le hξ)

/-- The program for `ξ_i` serves for `ξ ≤ ξ_i`. -/
theorem solves_sivp {r : ℝ → LweArgs → ℕ → Prop} {i} {T : Circuits → _} {τ₀} (words : Words G τ₀)
    (h : ∀ [HMode] [Phase] [Among] [τ : Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow],
      FindsFrom LweArgs.By (r (xi i)) (fun a n => (SIVP n (a.factor cB n)).IsSolution) (eB i) (T τ))
    (valid : ∀ a n, r (xi i) a n → a.Valid ∧ 2 ≤ n) (mono : ∀ {a n ξ ξ'}, r ξ a n → 1 ≤ ξ → ξ ≤ ξ' → r ξ' a n) :
    ∃ᵈ (s : MadeA) (s' : MadeM) (d : ℕ), ∀ _ : Form, ∀ ξ, 1 ≤ ξ → ξ ≤ xi i →
      ∀ a n (V : QuantumCircuit G), r ξ a n → a.Broken V →
      Both.Solves (.made s s' d) (a.scale n) a V ((n * a.m / a.δ) ^ (2 * eB i)) (SIVP n (a.factor cB n))
        (1 - 2⁻¹ ^ n) ∧ ∀ B, HasIndependentColumns B → Both.Follows (.made s s' d) (a.scale n) (a, B) V
          (T ⟨Form.turns τ₀, Form.gates G⟩ a n B) :=
  have ⟨s, s', d, solves⟩ := FindsFrom.exists_both G words h valid
  ⟨s, s', d, fun φ _ one_le le a n V hr hV => solves φ _ a n V le_rfl (mono hr one_le le) hV⟩

variable (G) in
theorem exists_sivpFromLWE_level (i : ℕ) : ∃ᵈ (s : MadeA) (s' : MadeM) (d : ℕ),
    ∀ ξ, 1 ≤ ξ → IsLevel ξ i → SIVPFromLWE G ξ cB (2 * eB i) (.made s s' d) :=
  have ⟨_, words⟩ := exists_words G
  have ⟨s, s', d, solves⟩ := solves_sivp (r := fun ξ a n => a.InRange ξ cB n) words
    (exists_thmB ⟨(xi_spec.1 i).1, le_rfl⟩)
    (fun _ _ ⟨valid, two_le, _⟩ => ⟨valid, two_le⟩) LweArgs.InRange.mono
  ⟨s, s', d, fun ξ one_le le => ⟨sivpMethods, inferInstance, cLv, i, quickB, ⟨by decide, cLv_le_cB⟩, le,
    fun φ => ⟨Form.quickTurns words, solves φ ξ one_le le.le⟩⟩⟩

private theorem slack_le {ξ x : ℝ} {n : ℕ} (hξ : 1 ≤ ξ) : ξ * (x - cB * √n) ≤ ξ * (x - cSlack * √n) := by
  have le : (cSlack : ℝ) ≤ cB := by norm_num [cSlack, cB, cSivp, cOne, cLv]
  gcongr

omit [Gates.Lawful G] [Gates.Turned G] in
/-- The form with one constant. -/
theorem SIVPFromLWE.oneConstant {ξ : ℝ} {e A} (h : SIVPFromLWE G ξ cB e A) (hξ : 1 ≤ ξ) : SIVPFromLWE G ξ cB e A cB :=
  have ⟨methods, means, C₁, i, quick, le, level, solves⟩ := h
  ⟨methods, means, C₁, i, quick, le, level, fun φ => (solves φ).imp
    fun _ solves a n V ⟨valid, two_le, l, power, noise, rank⟩ =>
      solves a n V ⟨valid, two_le, l, power, noise, rank.trans (slack_le hξ)⟩⟩

variable (G) in
theorem exists_allModuli_level (i : ℕ) : ∃ᵈ (s : MadeA) (s' : MadeM) (d : ℕ) (t : MadeA) (t' : MadeM) (e : ℕ),
    ∀ ξ, 1 ≤ ξ → IsLevel ξ i →
      AllModuli G ξ nLv cLv cB (2 * eB i) (.made s s' d) (.made t t' e) := by
  obtain ⟨τ₀, words⟩ := exists_words G
  obtain ⟨s, s', d, transfers⟩ := exists_transfers words levels_moduli
  obtain ⟨t, t', e, solves⟩ := solves_sivp (r := fun ξ a n => a.InRange' ξ cB n) words
    (exists_thmB' ⟨(xi_spec.1 i).1, le_rfl⟩)
    (fun _ _ ⟨valid, two_le, _⟩ => ⟨valid, two_le⟩) LweArgs.InRange'.mono
  have exponent_le : 2 * eLv ≤ 2 * eB i := by unfold eB; omega
  exact ⟨s, s', d, t, t', e, fun ξ one_le le => ⟨sivpMethods, inferInstance, i, quickB, le, fun φ =>
    ⟨Form.quickTurns words,
    fun a n valid large lt => transfers φ _ a n exponent_le ⟨valid, large, lt⟩, solves φ ξ one_le le.le⟩⟩⟩

omit [Gates.Lawful G] [Gates.Turned G] in
@[inherit_doc SIVPFromLWE.oneConstant]
theorem AllModuli.oneConstant {ξ : ℝ} {n₀ C₀ e A A'} (h : AllModuli G ξ n₀ C₀ cB e A A') (hξ : 1 ≤ ξ) :
    AllModuli G ξ n₀ C₀ cB e A A' cB :=
  have ⟨methods, means, i, quick, level, forms⟩ := h
  ⟨methods, means, i, quick, level, fun φ => (forms φ).imp fun _ => .imp_right
    fun solves a n V ⟨valid, two_le, noise, rank⟩ => solves a n V ⟨valid, two_le, noise, rank.trans (slack_le hξ)⟩⟩

end

/-! ## Lemma 18.8: the algorithm of Theorem B with one decoder `𝒰` for all inputs `(B, t)` -/

/-! ### One implementation of the decoder -/

section Written
open P02 Alg

variable {L : powCover.Laws LweArgs.Pow}

variable (L) in
/-- On `(B, t)` and a coset, the output of `δ` has the law of the output of the decoding algorithm. -/
@[expose] def DecPar.Decodes (w : DecPar LweArgs.Pow) {M : ℕ} (β : HBox w.ins w.outs) (δ : HBox (w.bits + M) M) :
    Prop :=
  ∀ x, w.Takes x → ∀ hx y, (((w.on x).P.decode (w.on x).B (w.on x).T (w.on x).p y).bind fun y => .pure y.1).Dist
    (.one (S := embSig _) (L ⟨w.on x, hx⟩ β))
    ((δ.law (Fin.append (padTo _ (enc x).prefixCode) (padTo _ (.ofFn (vecBits (w.on x).l y))))).map
      fun v => coefOf _ (w.on x).w (padTo _ (.ofFn v)))

/-- The registers hold the cosets and the outputs for all inputs. -/
abbrev DecPar.Wide (w : DecPar LweArgs.Pow) (M : ℕ) : Prop :=
  ∀ x, w.Takes x → (w.on x).len * (w.on x).l + (w.on x).len * (w.on x).w ≤ M

variable [HMode] [Phase] [Among] [Circuits]

/-- The decoding algorithm as one algorithm with the input `(B, t, x)` and the subroutine `𝒯`; it halts immediately if
the input does not pass the test on `A_B(t)` and `H_B(t)`. -/
private theorem does_decodeAll (h : L.Good) {Γ : Ctx} {v : Γ.ι → LvIn} (hv : Poly Γ v)
    (proper : ∀ i, (v i).Proper LweArgs.Pow) {x : ∀ i, Coset (v i).len (v i).l} (hx : Poly Γ x) :
    HDoes Γ (fun i => (v i).ins) (fun i => (v i).outs) (fun _ => 1) (fun i => (v i).callsDec)
      (fun i _ => (v i).P.decodesAll (v i).a.k (v i).a.p (v i).B (v i).T ((v i).a.k * (v i).a.lq - (v i).nb) (v i).a.lq
        (powCover.text (v i).W (v i).x) (x i))
      (fun i β μ => ∀ ok, (((v i).P.decode (v i).B (v i).T (v i).p (x i)).bind fun y => .pure y.1).Dist
        (.one (S := embSig _) (L ⟨v i, proper i, ok⟩ β)) μ) 0 fun i y => coefOf _ (v i).w (coefBits (v i).w y) = y := by
  have inner := (h.decode (Cover.poly_passing hv) hx.weaken).map (f := fun _ => some) Poly.var.some
  have opened := good_powCover.opened hv proper (a := fun i => (v i).ins) (o := fun i => (v i).outs)
    (k := fun i => (v i).callsDec)
    (P := fun i _ over => ((v i).P.decodes (v i).a.k (v i).a.p (v i).B (v i).T (v i).p over (x i)).within
      fun t => t.bind fun y => .pure (some y))
    (G := fun i ok β ν => ∃ μ, (((v i).P.decode (v i).B (v i).T (v i).p (x i)).bind fun y => .pure y.1).Dist
      (.one (S := embSig _) (L ⟨v i, proper i, ok⟩ β)) μ ∧ ν = μ.map some)
    (R := fun i o => ∀ y ∈ o, coefOf _ (v i).w (coefBits (v i).w y) = y) (fun _ => nofun)
    (HDoes.imp inner (fun _ _ _ => id) (by rintro _ _ ⟨y, fits, rfl⟩ _ ⟨⟩; exact fits))
  have len := (LvIn.ctx hv proper).cols.un_length
  refine ((opened.map (f := fun _ o => o.getD 0)
    (.option_getD .var (.fun_const (.fin len.weaken) (.const (0 : ℤ))))).imp ?_ ?_).text fun _ _ _ _ printed => ?_
  · rintro i β _ ⟨ν, laws, rfl⟩ ok
    obtain ⟨μ, law, rfl⟩ := laws ok
    exact law.congr ((PMF.map_id μ).symm.trans (PMF.map_comp some μ (·.getD 0)).symm)
  · rintro i _ ⟨_ | _, fits, rfl⟩
    exacts [coefOf_coefBits fun _ => by simp, fits _ rfl]
  · unfold LvIn.params LvIn.p at printed
    exact printed

/-- «One unitary implementation `𝒰` of the decoding algorithm … can be used for all these inputs» (proof of Lemma 18.8,
second step). -/
theorem exists_oneDecoder [HSlot.Listed] [tests : Fact HMode.allow] (h : L.Good) :
    ∃ (M : DecPar LweArgs.Pow → ℕ) (U : ∀ w : DecPar LweArgs.Pow, HUnit (w.bits + M w) (M w)),
      PolyU (.of _) M ∧ (∀ w : DecPar _, w.Wide (M w)) ∧ (∀ w, (U w).OnFixed) ∧
      HUnits (.of (DecPar LweArgs.Pow)) DecPar.ins DecPar.outs (fun w : DecPar _ => 2 * (w.on ⟨1, 1, 1⟩).callsDec)
        (fun (w : DecPar _) _ => w.P.decodingAll w.a.k w.a.p w.a.q w.a.lq w.bits w.Takes fun x => (w.on x).w)
        (fun w : DecPar _ => w.Decodes L) U := by
  obtain ⟨M, hM, wide⟩ := DecPar.exists_registers (dom := LweArgs.Pow)
  obtain ⟨back, reads, back_code⟩ := DecPar.exists_back hM wide
  let Γ := Ctx.of (DecPar LweArgs.Pow)
  have hw : Poly Γ fun w => w.1 := Poly.self.val
  let In (w : DecPar LweArgs.Pow) (z : w.P.Coded) : Prop := w.Takes z.1
  have input : Poly (Γ.ext _ In) fun p => p.2.1.1 := Poly.var.sigma_fst.resize_small DecPar.small_takes.weaken (·.2.2)
  have g := DecPar.ctx hw.weaken input (·.2.2)
  obtain ⟨t, ht⟩ := does_decodeAll h (Γ := Γ.ext _ In) (v := fun p => p.1.on p.2.1.1) (x := fun p => p.2.1.2)
    (hw.fst.weaken.mk input) (fun p => p.1.proper p.2.2) (PolyT.tl Poly.var)
  have g₀ := DecPar.ctx (Δ := Γ.ext _ DecPar.Takes) hw.weaken .var (·.2.2)
  have small : Small Γ _ In :=
    (DecPar.small_takes.sigma (Q := fun _ _ _ => True) (small_cos g₀.cols.un_length g₀.lgR)).mono fun _ _ h =>
      ⟨h, trivial⟩
  have wBits : PolyU (Γ.ext _ In) fun p => (p.1.on p.2.1.1).w := by poly [LvIn.w, g.lgR, g.ϱ, g.σ, g.cols]
  obtain ⟨U, poly, cost, spec⟩ := ht.fast.exists_implementing (Y := fun w z => Coefficients (w.on z.1).len) ok_of small
    hw.fst.snd.fst hw.fst.snd.snd (.list_replicate DecPar.poly_count (.const false)) ht.fast.flags_sublist_replicate
    (Poly.un_add hw.snd hM) hM (code := DecPar.code) (back := back) reads back_code
    (read := fun w z y => coefOf _ (w.on z.1).w (padTo _ y))
    (write := fun w z y => padTo (M w) (.ofFn (coefBits (w.on z.1).w y)))
    (.pad_bits hM.weaken.weaken (poly_coefBits g.cols.un_length.weaken wBits.weaken .var).ofFn_fun)
    (fun z y out => by
      rw [padTo_ofFn_padTo (le_of_add_le_right (wide _ _ z.2.2))]
      exact ht.sure z y out) tests.out
  choose wf calls law builds using spec
  refine ⟨M, U, hM, wide, (calls · |>.2), poly, cost, wf,
    fun w => (calls w).1.trans_eq (congrArg (2 * ·) List.length_replicate),
    fun w => builds w (fun z => w.P.decodesAll w.a.k w.a.p z.1.2.1 z.1.2.2 (w.a.k * w.a.lq - w.nb) w.a.lq
      (powCover.text w.1.1.1 z.1) z.2) fun z hz => ht.follows ⟨w, z, hz⟩,
    fun w β env x takes hx y => ?_⟩
  rw [← DecPar.padTo_code w ⟨x, y⟩]
  exact ht.goal ⟨w, ⟨x, y⟩, takes⟩ β env _ (law w (wf w) β ⟨x, y⟩ takes).within hx.2

omit [HMode] in
/-- The algorithm `ℛ` whose decoder is `σ`. -/
theorem runs_written {mode : HMode} (h : L.Good) [HMode] (sample : powCover.Sampling LweArgs.Pow) {Γ : Ctx}
    {w : Γ.ι → DecPar LweArgs.Pow} (hw : Poly Γ w) {M a o c : Γ.ι → ℕ} (wide : ∀ i, (w i).Wide (M i))
    {T : ∀ i, HBox (a i) (o i) → HBox (w i).ins (w i).outs → Prop} {𝓣} (lift : ServedBy mode ‹_› Γ 𝓣 T)
    {σ : ∀ i, Plug → Socket ((w i).bits + M i) (M i)} {U : ∀ i, HUnit ((w i).bits + M i) (M i)}
    (hU : HUnits Γ a o c (fun i 𝓑 => (σ i 𝓑).is)
      (fun i γ δ => ∀ β, Among.ok β.env → T i γ β → (w i).Decodes L β δ) U)
    (calls : ∀ i, c i ≤ 2 * ((w i).on ⟨1, 1, 1⟩).callsDec) :
    Runs (fun a n => a.k * a.lq - n) (fun a _ => a.lq) Γ (fun i => (w i).1.1.1) (fun i => (w i).Takes)
      (fun i 𝓑 x _ _ _ => (w i).P.forWritten (w i).a.k (w i).a.p (w i).a.q (w i).a.lq (w i).bits
        (fun x => ((w i).on x).w) (σ i 𝓑) x (𝓣 i 𝓑))
      fun i γ => ∃ β, T i γ β ∧ Among.ok β.env ∧ (w i).a.Tells β := by
  let Θ := Γ.ext (fun _ => TransQ) fun i => (w i).Takes
  let v (j : Θ.ι) := (w j.1).on j.2.1
  have hv : Poly Θ v := hw.weaken.val.fst.mk .var
  let Δ := powCover.Passing LweArgs.Pow v
  have hz : Poly Δ _ := Cover.poly_passing hv
  have ins (y : Δ.ι) : (v y.1).len * (v y.1).l ≤ M y.1.1 := (Nat.le_add_right ..).trans (wide _ _ y.1.2.2)
  have outs (y : Δ.ι) : (v y.1).len * (v y.1).w ≤ M y.1.1 := (Nat.le_add_left ..).trans (wide _ _ y.1.2.2)
  have front :=
    ((hU.le (Δ := Δ) (φ := (·.1.1)) Ctx.Le.refl.ext.ext).fix (x := fun y => padTo _ (enc y.1.2.1).prefixCode)
    (.pad_bits hw.val.snd.weaken.weaken (.val_prefixCode Poly.var.weaken.enc))).narrow
    ((Cover.poly_len hz).un_mul (Cover.ctx hz).lgR) ((Cover.poly_len hz).un_mul (Cover.poly_w hz)) ins outs
  let D (j : Θ.ι) 𝓑 : Construction := fun _ _ _ a o 𝓓 => (w j.1).Takes j.2.1 ∧ o = (v j).len * (v j).w ∧
    ∃ ho : o ≤ M j.1, 𝓓 = ((σ j.1 𝓑).fixed fun i => (enc j.2.1).prefixCode.getD i false).narrowed a ho
  obtain ⟨_, decoder⟩ : ∃ U : ∀ y : Δ.ι, HUnit ((v y.1).len * (v y.1).l) ((v y.1).len * (v y.1).w),
      HUnits Δ (a ·.1.1) (o ·.1.1) (fun y => 2 * (v y.1).callsDec) (fun y => D y.1)
        (fun y γ δ => ∀ β, Among.ok β.env → T y.1.1 γ β → L.Decodes ⟨v y.1, y.2.2.1⟩ β δ) U := by
    refine ⟨_, .mono front ?_ (fun _ => calls _) (by rintro y 𝓑 _ - ⟨⟩; exact ⟨y.1.2.2, rfl, outs y, rfl⟩)⟩
    -- «With `(B, t)` written into its input register, `𝒰` is a decoder for `X^*` (Definition 2.3) whose output on every
    -- coset has the distribution of the output of the algorithm that it implements»
    rintro y γ δ - ⟨_, ⟨δ₀, decodes, fixed⟩, narrowed⟩ β env serves b
    rw [law_boxDecoder, narrowed, fixed, PMF.map_comp]
    exact decodes β env serves _ y.1.2.2 _ b
  have short := ((sample.le (.call hz)).fill decoder).calls fun _ => (mul_assoc ..).le
  refine .text (h.levels good_powCover hv (fun j => (w j.1).proper j.2.2) (T := (T ·.1)) (𝓣 := (𝓣 ·.1))
    (fun _ _ le => lift (le.trans Ctx.Le.refl.ext))
    (Q := fun j 𝓑 _ => ((v j).P.sampling (v j).B (v j).T).after (D j 𝓑))
    (.imp' (.text short fun _ _ _ _ => id) fun y _ _ env _ samples β env' serves =>
      ⟨_, decoder.post y _ env β env' serves, samples⟩)) fun _ _ _ _ printed => ?_
  unfold LvIn.params LvIn.p at printed
  exact printed

end Written

/-! ### The first claim -/

variable {ξ : ℝ} {i : ℕ}

/-- The range of Theorem B for a distinguisher. -/
abbrev TestRange (ξ : ℝ) : LweArgs → ℕ → Prop :=
  SivpRange LweArgs.Pow (fun a n => a.k * a.lq - n) (fun a _ => a.lq) floorPow ξ

/-- The subroutine is handed to the algorithm `ℛ`. -/
theorem sivpByLevels_at {_ : SivpMethods} {n a x y x' y' : ℕ} {g g' : ℚ} {R : ∀ q, Printed (Option (TransA q))}
    {B : RatMatrix n n} {𝓢 : Socket x y} {𝓣 : Socket x' y'}
    {s} (h : sivpByLevels i g g' a (fun q _ _ _ => R q 𝓣) B 𝓢 s) :
    sivpByLevels i g g' a R B 𝓣 s :=
  h.imp fun _ => .imp_left fun each y => (each y).imp_left <| .imp fun _ => .imp_left fun calls =>
    Sum.rec (fun m => calls (.inl m)) fun q => calls (.inr q)

theorem SivpRange.lv {dom A H fl a n} (h : SivpRange dom A H fl ξ a n) (large : nLv ≤ n) : LvRange dom a n :=
  ⟨h.valid, large, h.mem⟩

section
variable [HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow]

/-- The algorithm for a distinguisher, in the ranks in which Theorem 16.3 is applied. The circuit `𝒰` is written
down once. -/
private theorem exists_carriedTest (hξ : 1 ≤ ξ ∧ ξ ≤ xi i) :
    FindsFrom LweArgs.Tells (fun a n => TestRange ξ a n ∧ nLv ≤ n)
      (fun a n => (SIVP n (cSivp * √(n * a.g n * a.g' n))).IsSolution) (cRuns i + eLv)
      fun a n B _ _ 𝓣 s => ∃ bits w M O, ∃ (𝓤 : Socket (bits + M) O) (v : BinaryTree),
        @LweArgs.Covers _ sivpMethods cLv i a n bits ∧
        (a.OneDecoder n bits w).writtenIn v (Universal.OnFixed ·.steps) 𝓣 𝓤 ∧
        ((@LweArgs.byDecoder _ _ sivpMethods cLv i a n bits w M O 𝓤 B).within
          fun t => (Alg.step [18, 8, 1] v).bind fun _ => t) 𝓣 s := by
  obtain ⟨L, h⟩ := good_powCover.exists_laws
  obtain ⟨M, U, -, wide, fixed, hU⟩ := exists_oneDecoder h
  obtain ⟨v, U', record, written⟩ := hU.exists_written
    (fun _ _ _ _ _ decodes emb x takes hx y => emb.law _ ▸ decodes x takes hx y) (Universal.OnFixed ·.steps)
    fun w => (fixed w).template
  obtain ⟨σ, named, built⟩ := written.exists_sockets
  let D := Dom fun a n => TestRange ξ a n ∧ nLv ≤ n
  obtain ⟨s, hs, short⟩ := exists_short hξ (δ := D) Poly.self.val (·.2.1)
  let Γ := RedCtx fun (z : D) (B : RatMatrix z.1.n z.1.n) => HasIndependentColumns B
  have known : Γ.Le (ParCtx _) (·.1) := Ctx.Le.refl.ext
  have bits : PolyU Γ fun j => s j.1.1 := hs.le (.call known.param)
  let w (j : Γ.ι) : DecPar LweArgs.Pow := ⟨((j.1.1.1, j.1.2), ⟨s j.1.1⟩), j.1.1.2.1.lv j.1.1.2.2⟩
  have hw : Poly Γ w := ((known.param.val.mk (known.ins.mk known.outs)).mk bits).of_enc fun _ => rfl
  let R (j : Γ.ι) (𝓑 : Plug) := @LweArgs.byDecoder _ _ sivpMethods cLv i (w j).a (w j).nb (w j).bits
    (fun x => ((w j).on x).w) _ _ (σ ⟨w j, _, rfl⟩ 𝓑) j.2.1
  refine .of_does (poly_at_count Poly.self.val _) (.text
    (P := fun j 𝓑 => (R j 𝓑).within fun t => (Alg.step [18, 8, 1] (v (w j))).bind fun _ => t)
    (.recorded [18, 8, 1] (record.le (.call hw)) (P := R) ?_ fun _ _ _ follows =>
      follows.within fun serves => .bind (.step ..) fun _ _ => serves) fun j 𝓑 _ ready printed =>
    ⟨_, _, _, _, _, _, fun B hB x => short j.1.1 B hB (.inr x), built ⟨w j, _, rfl⟩ 𝓑 ready, printed⟩)
  let Δ := Γ.ext (fun _ => BinaryTree) fun j y => y = v (w j)
  have read := named.le (Δ := Δ) (φ := fun j => ⟨w j.1, _, rfl⟩)
    ((Ctx.Le.call hw.weaken).cut (Poly.var.congr (·.2.2)) fun _ => rfl)
  have decoder := read.mono (Γ := Δ) (Post' := fun j γ δ => ∀ β, Among.ok β.env → γ = β →
    (w j.1).Decodes L β δ) fun _ _ _ _ decodes _ _ same => same ▸ decodes
  have runs := runs_written h Cover.sampling hw.weaken (fun j => wide (w j.1)) .refl decoder fun _ => le_rfl
  have whole := Runs.sivp known.param.val.weaken Poly.var.weaken (·.1.2.2) hξ poly_floorPow (·.1.1.1.2.1)
    bits.bd.weaken (short ·.1.1.1) runs
    fun j _ _ ⟨_, _, env, tells⟩ => levels_pow.exists_wins (w j.1).2 env tells
  exact (whole.imp' fun _ β _ env _ wins hβ _ => wins ⟨β, rfl, env, hβ⟩).text fun _ _ _ _ => sivpByLevels_at

/-- P03 Lemma 18.8, first claim, for the text. -/
theorem exists_carried (hξ : 1 ≤ ξ ∧ ξ ≤ xi i) :
    FindsFrom LweArgs.By (·.InRange ξ cB) (fun a n => (SIVP n (a.factor cB n)).IsSolution) (eB i)
      (@LweArgs.carried _ _ sivpMethods nLv cLv i) :=
  (exists_carriedTest hξ).exists_allRanks hξ (fun _ _ ⟨valid, two_le, _⟩ => ⟨valid, two_le⟩) Akin.sivpRange

end

variable (G : Type) [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Gates.Turned G]

attribute [local instance] sivpMethods in
/-- No assumption. Lemma 18.8, first claim, for the numbers `ξ` up to `ξ_i`. -/
theorem exists_carriedAt {τ₀} (words : Words G τ₀) (i : ℕ) : ∃ᵈ (s : MadeA) (s' : MadeM) (d : ℕ),
    ∀ ξ, 1 ≤ ξ → ξ ≤ xi i → ∀ _ : Form, let _ : Circuits := ⟨Form.turns τ₀, Form.gates G⟩
      CarriedSIVP G cLv i ξ cB (2 * eB i) (.made s s' d) :=
  have ⟨s, s', d, solves⟩ := solves_sivp (r := fun ξ a n => a.InRange ξ cB n) words
    (exists_carried ⟨(xi_spec.1 i).1, le_rfl⟩)
    (fun _ _ ⟨valid, two_le, _⟩ => ⟨valid, two_le⟩) LweArgs.InRange.mono
  ⟨s, s', d, fun ξ one_le le φ => solves φ ξ one_le le⟩

end QL.P03
