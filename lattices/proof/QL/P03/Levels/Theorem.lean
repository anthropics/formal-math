/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Levels.Coherent
import QL.P03.Levels.Grid
public import QL.Cited.GINX16.Structural
import QL.P02.Iterate.Checker
import QL.Text.Alg.Value.Compute
import QL.Run.Texts.Repeat
public import QL.P03.Levels.Analysis
import QL.P03.PartOne.Bridge
import QL.P02.Decoding
import QL.Algo.Problems.NonAdaptive
import QL.Num.Logs.Basic
import QL.Quantum.Built.Universal.Unitary
public import QL.P03.PartOne.ShortDual

/-! # Paper 3, Theorem 16.3 and Remark 18.7 -/

public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)
open P02 Euclid Matrix Real

/-! ## The precision -/

section

open QL.Draw Alg

variable {c : Cover} {dom : LweArgs → ℕ → Prop} {A H : LweArgs → ℕ → ℝ}

section
variable {z : LvIn} (h : z.P.Ok z.B z.T)
include h

/-- The integer `p` suffices for `B` and the width `σ/2`. -/
private theorem prec_tor : Prec z.B (z.P.σ z.T / 2) z.a.k z.a.m z.a.p z.p z.P.eps := by
  have α0 := h.α_pos
  unfold LvIn.p
  refine prec_gridPrec (h.σ_pos h.pos) α0 h.eps_pos z.n.le_succ ?_ ..
  rw [div_div_eq_mul_div, mul_div_right_comm, mul_comm, mul_add]
  exact le_add_of_nonneg_right (by positivity)

/-- It suffices for the bases of the lattices `Λ(x)` and the width `1/√2`. -/
private theorem prec_emb {q} (hq : z.P.EmbAsk z.B z.T z.p q) :
    Prec (lamBasis z.B (z.P.σ z.T) q.2 q.1) (1 / √2) z.a.k z.a.m z.a.p z.p z.P.eps := by
  obtain ⟨x, χ⟩ := q
  obtain ⟨⟨x, rfl⟩, hχ⟩ : (∃ c, x = _) ∧ χ ∈ _ := hq
  have σ0 := h.σ_pos h.pos
  have α0 := h.α_pos
  have coefficient (j) : |z.P.rep z.B z.T x ⬝ᵥ z.B.col j| ≤ 1 := by
    have value := gptQ_dotProduct (l := z.l) h.indep (fun j => (x j).val) (j.cast (length_cols z.B).symm)
    rw [show (cols z.B)[j.cast (length_cols z.B).symm] = z.B.col j from List.getElem_ofFn _] at value
    rw [Lv.rep, cosetRep, value, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (mod_cast (ZMod.val_lt _).le) (by positivity)
  unfold LvIn.p
  refine prec_gridPrec σ0 α0 h.eps_pos le_rfl ?_ ..
  have root : √2 ≤ 2 := sqrt_le_iff.2 (by norm_num)
  grw [div_div_eq_mul_div, div_one, sum_norm_col_lamBasis_le σ0 (h.chi_pos hχ) coefficient, ← (h.mem_chis hχ).1,
    add_mul, div_div_eq_mul_div, div_mul_eq_mul_div (_ * √2), mul_assoc, mul_self_sqrt zero_le_two, root]
  exact le_of_eq (by ring)

private theorem fine : z.P.Fine z.p := by
  have digits : 1000 * z.P.m * (z.n + z.a.k + z.p) * 2 ^ z.a.p * 2⁻¹ ^ z.p ≤ (z.P.eps : ℝ) := (prec_tor h).digits
  have large : 20 ≤ z.p := by
    unfold LvIn.p Lv.prec gridPrec
    omega
  have eps : (z.P.eps : ℝ) = z.P.δ / (100 * z.P.m) := by simp [Lv.eps]
  exact ⟨large, by logs [h.m, h.δ_pos, z.p ≤ z.n + z.a.k + z.p]⟩

end

/-! ## The three kinds of calls -/

/-- What (16.1) and Theorem A give for the law `ν` of `Find(x, χ)`. -/
@[expose] def Cover.In.FindsOn (z : c.In dom) (β : HBox z.1.ins z.1.outs) (q : QVec z.1.n × ℚ)
    (ν : PMF (Option (QVec (z.1.n + 1)))) : Prop :=
  β.Plain → ∀ O, OverBy z.1.B O z.over.1 z.over.lab (z.1.P.σ z.1.T) q.2 z.1.P.eps → ∀ ub,
    toSpace q.1 - ((q.2 : ℝ) / z.1.P.σ z.1.T) • ub ∈ dual (latM (matR z.1.B)) →
      z.1.P.Detects |aBar (β.test z.Query) O (z.1.P.σ z.1.T) q.2 ub - aTop (β.test z.Query)|
        (ν.prob {o | ¬∃ v ∈ o, z.1.P.IsFound z.1.B z.1.T q.1 q.2 v})

/-- The same for the runs in case (ii). -/
@[expose] def Cover.In.FindsShort (z : c.In dom) (β : HBox z.1.ins z.1.outs) (q : QVec z.1.n × ℚ)
    (ν : PMF (Option (QVec z.1.n))) : Prop :=
  β.Plain → ∀ O, OverBy z.1.B O z.over.1 z.over.lab (z.1.P.σ z.1.T) q.2 z.1.P.eps →
    z.1.P.Detects |aBar (β.test z.Query) O (z.1.P.σ z.1.T) q.2 (toSpace q.1) -
      aT (β.test z.Query) (q.2 * √(1 + ‖toSpace q.1‖ ^ 2))|
        (ν.prob {o | ¬∃ d ∈ o, z.1.P.IsShort z.1.B z.1.T d})

/-- What Corollary 2.7 gives for the decoder `δ`. -/
@[expose] def LvIn.Samples (z : LvIn) (δ : HBox (z.len * z.l) (z.len * z.w)) (ν : PMF (Option (List (QVec z.n)))) :
    Prop :=
  1 - (boxDecoder δ).success (fam (cols z.B)) √(z.P.s2 z.T) ≤ 0.003 → ν.prob {o | ¬∃ v ∈ o,
    IsFull (latL (cols z.B)) (fam v) ∧ ∀ x ∈ v, ‖toSpace x‖ ≤ √(2 * z.P.nb) / √(z.P.s2 z.T)} ≤ 0.01

/-- Laws of the answers of `Find`. -/
abbrev Cover.Laws (c : Cover) (dom : LweArgs → ℕ → Prop) : Type 1 :=
  ∀ z : c.In dom, HBox z.1.ins z.1.outs → QVec z.1.n × ℚ → PMF (Option (QVec (z.1.n + 1)))

/-- On every coset, the output of `δ` has the law of the output of the decoding algorithm. -/
@[expose] def Cover.Laws.Decodes (L : c.Laws dom) (z : c.In dom) (β : HBox z.1.ins z.1.outs)
    (δ : HBox (z.1.len * z.1.l) (z.1.len * z.1.w)) : Prop :=
  ∀ x, ((z.1.P.decode z.1.B z.1.T z.1.p x).bind fun y => .pure y.1).Dist (.one (S := embSig _) (L z β))
    ((boxDecoder δ).law x)

variable [HMode] [Phase] [Among] [Circuits]

/-- `Find(x, χ)` is carried out with the laws `L`; the runs in case (ii). -/
structure Cover.Laws.Good (L : c.Laws dom) : Prop where
  emb : HDoes (c.EmbCtx dom) (·.1.1.ins) (·.1.1.outs) (fun _ => 1) (fun y => nZero * y.1.1.a.count y.1.1.nb 18)
    (fun y _ => y.1.1.P.onEmb y.1.1.a.k y.1.1.a.p y.1.1.B y.1.1.T y.1.1.p y.1.over y.2.1)
    (fun y β ν => ν = L y.1 β y.2.1) 0 fun y o => ∀ v ∈ o, y.1.1.P.IsFound y.1.1.B y.1.1.T y.2.1.1 y.2.1.2 v
  finds : ∀ z β q, z.1.P.EmbAsk z.1.B z.1.T z.1.p q → Among.ok β.env →
    z.FindsOn β q (L z β q) ∧ ∀ o ∈ (L z β q).support, ∀ v ∈ o, z.1.P.IsFound z.1.B z.1.T q.1 q.2 v
  other : ∀ z β q, ¬z.1.P.EmbAsk z.1.B z.1.T z.1.p q → L z β q = .pure none
  tor : HDoes (c.TorCtx dom) (·.1.1.ins) (·.1.1.outs) (fun _ => 1) (fun y => nZero * y.1.1.a.count y.1.1.nb 18)
    (fun y _ => y.1.1.P.onTorus y.1.1.a.k y.1.1.a.p y.1.1.B y.1.1.T y.1.1.p y.1.over y.2.1)
    fun y β => y.1.FindsShort β y.2.1

/-- The procedure of Corollary 2.7, with `54 (n + 5) · 2` calls of the decoder: «the algorithm of Theorem 16.3 applies
`𝒰` or its inverse `O(n)` times» (proof of Lemma 18.8). -/
abbrev Cover.Sampling (c : Cover) (dom : LweArgs → ℕ → Prop) : Prop :=
  HDoes (.of (c.In dom)) (fun z => z.1.len * z.1.l) (fun z => z.1.len * z.1.w) (fun _ => 1)
    (fun z => 54 * (z.1.n + 5) * 2) (fun z _ => z.1.P.sampling z.1.B z.1.T) fun z => z.1.Samples

omit [HMode] [Circuits] in
/-- An algorithm with circuits as in `mode` that calls the test `β` is also carried out, as in `mode'`, with a box `γ`
that contains `β` as a subroutine (`T i γ β`: it is `β` itself, or `β` is the first of two); with `𝓑` in
the calls, the test is `𝓣 i 𝓑`. -/
@[expose] def ServedBy (mode mode' : HMode) (Γ : Ctx) {x y a o : Γ.ι → ℕ} (𝓣 : ∀ i, Plug → Socket (x i) (y i))
    (T : ∀ i, HBox (a i) (o i) → HBox (x i) (y i) → Prop) : Prop :=
  ∀ ⦃Δ : Ctx⦄ ⦃φ : Δ.ι → Γ.ι⦄,
    Δ.Le Γ φ → ∀ ⦃c : Δ.ι → ℕ⦄ ⦃γ : Δ.ι → Type⦄ [∀ j, Enc (γ j)] ⦃P : ∀ j, Printed (γ j)⦄ ⦃G R⦄,
    HDoes (mode := mode) Δ (fun j => x (φ j)) (fun j => y (φ j)) (fun _ => 1) c (fun j _ => P j) G 0 R →
    HDoes (mode := mode') Δ (fun j => a (φ j)) (fun j => o (φ j)) (fun _ => 1) c
      (fun j 𝓑 _ _ _ => P j (𝓣 (φ j) 𝓑))
      fun j γ ν => ∀ β, Among.ok β.env → T (φ j) γ β → G j β ν

omit [Circuits] in
theorem ServedBy.refl {Γ : Ctx} {a o : Γ.ι → ℕ} :
    ServedBy ‹_› ‹_› Γ (fun i 𝓑 => 𝓑.socket (a i) (o i)) fun _ => Eq :=
  fun _ _ _ _ _ _ _ _ _ h =>
    .text (.imp h (fun _ _ _ good _ _ same => same ▸ good) fun _ _ _ => trivial) fun _ _ _ _ => id

section
variable [Circuits.Built]

/-- Corollary 2.7 for a decoder. -/
theorem Cover.sampling : c.Sampling dom := by
  have g := Cover.ctx (Poly.self (δ := c.In dom))
  obtain ⟨qs, fast, follows, law⟩ :=
    exists_gridSample g.cols g.hnb g.s2 (g.ok · |>.gridOk) g.lgR ok_of (Cover.poly_w .self)
  refine .of_dist (hfast_collect g.hn g.cols g.hnb.toPoly g.s2 g.hn.toPoly (by poly [g.hn]) fast) (fun z => ?_)
    fun z β ν env hν hf => hν.below.pr_le (by norm_num) ?_
  · have samples := Follows.calling (u := collect (cols z.1.B) z.1.nb (z.1.P.s2 z.1.T) z.1.n (54 * (z.1.n + 5))
      (.ask (S := onceSig _) ())) (H := fun _ => qs z) (ans := ⊤) (fun _ _ _ => trivial) fun _ _ => follows z
    rwa [subst_collect] at samples
  have len : z.1.len = z.1.n := length_cols z.1.B
  obtain ⟨μ, hμ, near⟩ := law z β env
  have runs : 54 * (z.1.n + log (1 / 0.01)) ≤ (54 * (z.1.n + 5) : ℕ) := by
    push_cast
    linarith [log_le_of_le_two_pow (x := 1 / 0.01) (k := 7) (by norm_num) (by norm_num)]
  refine le_trans (prob_mono ?_) (z.2.1.gridOk.prob_collect hf hμ near len.ge (by norm_num) (by norm_num) runs)
  rintro _ - no ⟨U, e, card, indep, all⟩
  choose mem short using all
  have full : U.length = latticeRank (latL (cols z.1.B)) := card.trans (z.2.1.indep.rk_latL.trans len).symm
  exact no ⟨U, e, ⟨indep, fun i => mem _ (List.getElem_mem _), full⟩, short⟩

variable [Fact HMode.allow]

/-- A circuit with one copy of `𝒯` is written down; up to `N₀` runs of the algorithm of Theorem A for it, until an
output passes the test. -/
private theorem does_runs {Γ : Ctx} {a o k n p : Γ.ι → ℕ} {B : ∀ i, QMat (n i)} {τ2 δ : Γ.ι → ℚ} (hB : Poly Γ B)
    (hτ : Poly Γ τ2) (hδ : Poly Γ δ) (hp : PolyU Γ p) (inv : PBd Γ fun i => ⌈1 / δ i⌉₊) (data : ∀ i, Data (B i) (τ2 i))
    (range : ∀ i, Range (n i) (δ i)) (le : ∀ i, callsA cA (n i) (δ i) ≤ k i) {I : Γ.ι → Type} [∀ i, Enc (I i)]
    {t : ∀ i, (Fin (n i * p i) → Bool) → Alg coinSig (I i)} {C : Γ.ι → Construction} {U} (line : List ℕ)
    (hU : HUnits Γ a o (fun _ => 1) (fun i _ => C i) (fun i => RunsOn (t i)) U) {good : ∀ i, QVec (n i) → Prop}
    [∀ i, DecidablePred (good i)] (test : Poly (Γ.all fun i => QVec (n i)) fun y => decide (good y.1 y.2.1))
    (small : Small Γ (fun i => Option (QVec (n i))) fun i o => ∀ d ∈ o, good i d)
    (pass : ∀ i d, ShortDual (B i) (normA cA (n i) (τ2 i) (δ i)) d → good i d) :
    HDoes Γ a o (fun _ => 1) (fun i => nZero * k i)
      (fun i _ => ((thmA (B i) (τ2 i) (δ i) (p i)).within (.firstGood nZero (good i ·))).afterWriting line (C i))
      (fun i β ν => β.Plain → ∃ μ : Grid (p i) (n i) → _, (∀ y, (t i (vecBits (p i) y)).Dist .fair (μ y)) ∧
        (δ i ≤ gridAdv (matR (B i)) (p i) (fun y => (β.test (I i)).accepts (μ y)) √(τ2 i) →
          ν.prob {o | ¬∃ d ∈ o, good i d} ≤ (1 / 2) ^ nZero)) 0 fun i o => ∀ d ∈ o, good i d := by
  have runs := ((does_shortDual hB hτ hδ hp data range).firstGood (.un_const nZero) test).imp (fun _ _ _ => id)
    fun _ _ all d hd => of_decide_eq_true (all d hd)
  have written := (runs.resize small).afterWriting line hU fun _ _ _ _ _ runs emb b => emb.law b ▸ runs b
  refine (written.mono inv (by simp) fun i => by grw [mul_one, le]).imp ?_
  rintro i β ν ⟨β', blank, runs, ν₀, once, repeated⟩ plain
  choose μ dist law using fun y => runs (vecBits _ y)
  refine ⟨μ, dist, fun big => ?_⟩
  have fails := once (blank plain) (by rwa [advantage_eq, ← funext law] at *)
  have rare : ν₀.prob {o | ¬∃ d ∈ o, decide (good i d) = true} ≤ 1 / 2 := by
    refine (PMF.pr_mono _ ?_).trans (fails.trans (by norm_num))
    exact fun _ no ⟨d, e, short⟩ => no ⟨d, e, decide_eq_true (pass i d short)⟩
  simpa using repeated (1 / 2) (by norm_num) rare

variable (hc : c.Good dom A H)
include hc

/-- Case (ii): the second line of (16.1), and Theorem A for `B`, the width `σ/2`, the advantage `δ/(4m)` and
`𝒟'_(ū,χ)`. -/
private theorem Cover.Good.does_onTorus : HDoes (c.TorCtx dom) (·.1.1.ins) (·.1.1.outs) (fun _ => 1)
    (fun y => nZero * y.1.1.a.count y.1.1.nb 18)
    (fun y _ => y.1.1.P.onTorus y.1.1.a.k y.1.1.a.p y.1.1.B y.1.1.T y.1.1.p y.1.over y.2.1)
    fun y β => y.1.FindsShort β y.2.1 := by
  classical
  obtain ⟨U, hU⟩ := exists_tor hc
  have g := Cover.ctx (Γ := c.TorCtx dom) Poly.self.weaken
  have σ0 y := (g.ok y).σ_pos (g.ok y).pos
  refine (does_runs (hB := g.hB) (hτ := (g.σ.rat_pow (.un_const 2)).rat_div (.const 4)) (hδ := g.gain) (hp := g.hp)
    (inv := g.gain_bd) (data := fun y => ⟨(g.ok y).det, div_pos (pow_pos (σ0 y) 2) four_pos⟩)
    (range := fun y => (g.ok y).range_gain (g.ok y).rank.1)
    (le := fun y => (g.ok y).callsA_le ⟨(g.ok y).rank.1, (g.ok y).rank.2.trans (Nat.le_succ _)⟩)
    (line := [16, 3, 11]) (hU := hU) (test := by poly [Lv.IsShort, g.dual, g.hn, g.σ, g.ϱ])
    (small := g.small_isShort) (pass := ?_)).imp ?_ fun _ _ _ => trivial
  · rintro y v ⟨mem, ne, short⟩
    have ok := g.ok y
    exact ⟨ne, (mem_dualL_cols ok.det).2 mem, (ok.normSq_le_iff ok.pos).2 (short.trans (ok.normA_le ok.rank ok.pos))⟩
  rintro y β ν detects plain O over
  obtain ⟨μ, dist, fails⟩ := detects plain
  have width : √((y.1.1.P.σ y.1.1.T ^ 2 / 4 : ℚ) : ℝ) = y.1.1.P.σ y.1.1.T / 2 := by
    rw [sqrt_eq_iff_mul_self_eq_of_pos (by have := σ0 y; positivity)]
    push_cast
    ring
  simp only [Cover.In.inTorus, vecOfBits_vecBits le_rfl] at dist
  exact ⟨_, over.adv_inTorus (β.test _) (g.ok y).m y.2.2.1 (prec_tor (g.ok y)) dist, fun big => fails (width ▸ big)⟩

/-- `Find(x, χ)`: the first line of (16.1), and Theorem A for `Λ(x)`, the width `1/√2`, the advantage `δ/(4m)` and
`𝒟_(x,χ)`. -/
theorem Cover.Good.exists_laws : ∃ L : c.Laws dom, L.Good := by
  classical
  obtain ⟨U, hU⟩ := exists_emb hc
  let Γ := c.EmbCtx dom
  have g := Cover.ctx (Γ := Γ) Poly.self.weaken
  have hx : Poly Γ (·.2.1.1) := Poly.var.fst
  have hχ : Poly Γ (·.2.1.2) := Poly.var.snd
  let M (y : Γ.ι) := lamBasis y.1.1.B (y.1.1.P.σ y.1.1.T) y.2.1.2 y.2.1.1
  have σ0 (y : Γ.ι) := (g.ok y).σ_pos (g.ok y).pos
  have χ0 (y : Γ.ι) := (g.ok y).chi_pos y.2.2.2
  let Found (y : Γ.ι) := y.1.1.P.IsFound y.1.1.B y.1.1.T y.2.1.1 y.2.1.2
  have found (y : Γ.ι) v (short : ShortDual (M y) (normA cA (y.1.1.n + 1) (1 / 2 : ℚ) y.1.1.P.gain) v) : Found y v := by
    obtain ⟨mem, ne, short⟩ := short
    have norm_le : ‖toSpace v‖ ≤ y.1.1.P.ϱ := short.trans ((g.ok y).normA_le_ϱ (g.ok y).rank)
    exact ⟨ne, mod_cast (norm_vecR_sq v).symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) norm_le 2),
      (inEmb_iff (σ0 y) (χ0 y) (g.ok y).det).2 mem⟩
  have runs := does_runs (Γ := Γ.ext _ fun y x => x = M y) (B := fun y => M y.1) (good := fun y => Found y.1)
    (hB := Poly.var.congr (·.2.2)) (hτ := .const (1 / 2)) (hδ := g.gain.weaken) (hp := g.hp.weaken)
    (inv := g.gain_bd.weaken)
    (data := fun y => ⟨isUnit_det_lamBasis (g.ok y.1).det (σ0 y.1) (χ0 y.1), one_half_pos⟩)
    (range := fun y => (g.ok y.1).range_gain (Nat.succ_pos _))
    (le := fun y => (g.ok y.1).callsA_le ⟨Nat.succ_pos _, Nat.succ_le_succ (g.ok y.1).rank.2⟩)
    (line := [16, 3, 10]) (hU := hU.le Ctx.Le.refl.ext)
    (test := by poly [Found, Lv.IsFound, poly_inEmb, g.dual, g.hn, g.σ, g.ϱ, hx, hχ])
    (small := (g.small_found hx hχ (·.2.2.2)).weaken) (pass := fun y => found y.1)
  have find := HDoes.recorded (Γ := Γ) (G := fun y β => y.1.FindsOn β y.2.1) [16, 3, 8]
    (P := fun y _ =>
      ((thmA (M y) (1 / 2) y.1.1.P.gain y.1.1.p).within (y.1.1.P.find y.1.1.B y.1.1.T y.2.1.1 y.2.1.2)).afterWriting
      [16, 3, 10] (y.1.1.P.embAt y.1.1.a.k y.1.1.a.p y.1.1.B y.1.1.T y.1.1.p y.1.over y.2.1))
    (N := fun _ => 1) (c := fun y => nZero * y.1.1.a.count y.1.1.nb 18)
    (R := fun y o => ∀ v ∈ o, Found y v)
    (P' := fun y _ => y.1.1.P.onEmb y.1.1.a.k y.1.1.a.p y.1.1.B y.1.1.T y.1.1.p y.1.over y.2.1)
    (poly_lamBasis g.hB g.σ hχ hx) (runs.imp ?_) fun _ _ _ follows =>
      FollowsAt.within follows fun serves => .bind (.step ..) fun _ _ => serves
  swap
  · rintro ⟨y, _⟩ β ν detects plain O over ub near
    obtain ⟨μ, dist, fails⟩ := detects plain
    simp only [Cover.In.inEmb, vecOfBits_vecBits le_rfl] at dist
    exact ⟨_, over.adv_inEmb (β.test _) (g.ok y).m (prec_emb (g.ok y) y.2.2) dist near,
      fun big => fails (by simpa using big)⟩
  obtain ⟨L, good, named⟩ := find.exists_laws
  refine ⟨fun z β q => if hq : _ then L ⟨z, q, hq⟩ β else .pure none,
    named.imp fun y _ _ e => e.trans (by rw [dite_eq_left y.2.2]), fun z β q hq env => ?_,
    fun _ _ _ hq => dite_eq_right hq, hc.does_onTorus⟩
  simpa only [hq, dite_true] using good ⟨z, q, hq⟩ β env

end

/-! ## The decoder -/

section
variable {L : c.Laws dom} (h : L.Good)
include h

/-- The decoding algorithm with subroutine `𝒯`. Its outputs fit into the registers of a decoder. -/
theorem Cover.Laws.Good.decode {Γ : Ctx} {z : Γ.ι → c.In dom} (hz : Poly Γ z)
    {x : ∀ i, Coset (z i).1.len (z i).1.l} (hx : Poly Γ x) :
    HDoes Γ (fun i => (z i).1.ins) (fun i => (z i).1.outs) (fun _ => 1) (fun i => (z i).1.callsDec)
      (fun i _ => (z i).1.P.decodes (z i).1.a.k (z i).1.a.p (z i).1.B (z i).1.T (z i).1.p (z i).over (x i))
      (fun i β => (((z i).1.P.decode (z i).1.B (z i).1.T (z i).1.p (x i)).bind fun y => .pure y.1).Dist
        (.one (S := embSig _) (L (z i) β))) 0 fun i y => coefOf _ (z i).1.w (coefBits (z i).1.w y) = y := by
  refine .imp (.calling (S := fun i => embSig (z i).1.n) (L := fun i β q ν => ν = L (z i) β q)
    (p := fun i _ => nZero * (z i).1.a.count (z i).1.nb 18)
    (ans := fun i q o => ∀ v ∈ o, (z i).1.P.IsFound (z i).1.B (z i).1.T q.1 q.2 v) (h.emb.le (Ctx.Le.call hz).under)
    (fun _ brief => ((Cover.ctx hz).decode brief hx).bind (.pure Poly.var.fst))
    (fun _ => Lv.asks_decode.bind fun _ _ => .pure) fun _ => Lv.total_decode) (fun i β μ law => ?_) ?_
  · obtain ⟨O, same, law⟩ := law fun _ _ => ⟨_, rfl⟩
    exact funext same ▸ law
  · rintro i _ ⟨y, out, rfl⟩
    exact coefOf_coefBits (two_mul_abs_lt (z i).2.1 ((z i).2.1.sure_decode (fun _ _ _ v all => all v rfl) _ y out))

/-- The decoder is the unitary implementation given by the variant of Fact 2.2, for each input `(B, t)`. -/
private theorem Cover.Laws.Good.exists_decoder [HSlot.Listed] [tests : Fact HMode.allow] :
    ∃ U, HUnits (.of (c.In dom)) (·.1.ins) (·.1.outs) (fun z => 2 * z.1.callsDec)
      (fun z _ => decoding (z.1.P.decodes z.1.a.k z.1.a.p z.1.B z.1.T z.1.p z.over)) L.Decodes U ∧
      ∀ z, (U z).OnFixed := by
  have hz : Poly (.of (c.In dom)) (·) := .self
  have g := Cover.ctx hz
  obtain ⟨t, ht⟩ := h.decode (Γ := (Ctx.of (c.In dom)).all fun z => Coset z.1.len z.1.l) hz.weaken .var
  obtain ⟨U, poly, cost, spec⟩ := exists_decoding (t := fun z x => t ⟨z, x, trivial⟩) ht.fast ok_of
    (Cover.poly_par hz).snd.fst (Cover.poly_par hz).snd.snd
    (g.steps.un_succ.un_mul (.un_mul (.const _) (poly_at_count (Cover.poly_par hz).fst _))) (Cover.poly_len hz) g.lgR
    (Cover.poly_w hz) (fun z x => ht.sure ⟨z, x, trivial⟩) tests.out
  choose wf calls law builds using spec
  exact ⟨U, ⟨poly, cost, wf, (calls · |>.1), fun z => builds z _ fun x => ht.follows ⟨z, x, trivial⟩,
    fun z β env x => ht.goal ⟨z, x, trivial⟩ β env _ (law z _ β x).within⟩, (calls · |>.2)⟩

end

/-! ## The algorithm `ℛ` -/

omit [HMode] [Phase] [Among] [Circuits] in
/-- The call is made after a successful test, with the overlattice and the parameters. -/
private theorem asks_opening {α β : Type} {ok : Prop} {s : Alg noInterface α} {n} {y : Lv.Params n} {ans} :
    Abides ans (S := Common.askSig (α × _) fun _ => β) (t := Lv.opening ok s y) (fun q => ok ∧ s.Out ⊤ q.1 ∧ q.2 = y)
    fun o => o = none ∨ ∃ q, ans q o := by
  refine .step_bind ?_
  split
  · exact .bind (.of_asks .none) fun _ out => .step_bind
      ⟨fun _ given => .inr ⟨_, given⟩, .ask ⟨by simp_all, out_compute.1 out, rfl⟩⟩
  · exact .pure (.inl rfl)

omit [HMode] [Phase] [Among] [Circuits] in
private theorem total_opening {α β : Type} {ok : Prop} {s : Alg noInterface α} {n} {y : Lv.Params n} {ans} {m : ℕ} :
    (Lv.opening (β := β) ok s y).total ans (fun _ => m) ≤ m := by
  refine (wp_step ..).trans_le ?_
  beta_reduce
  split
  · exact (total_bind_le (t := compute s) (x := 0) (y := m) wp_compute_zero.le fun o _ =>
      total_ask_le (S := Common.askSig _ fun _ => β) (p := fun _ => m) (o, y)).trans_eq (zero_add _)
  · exact zero_le

omit [Circuits] in
/-- The test, the overlattice and the parameters; then the algorithm `P`. -/
theorem Cover.Good.opened (hc : c.Good dom A H) {Γ : Ctx} {v : Γ.ι → LvIn} (hv : Poly Γ v)
    (proper : ∀ i, (v i).Proper dom) {a o k : Γ.ι → ℕ} {β : Γ.ι → Type} [∀ i, Enc (β i)]
    {P : ∀ i, Plug → _ → Printed (Option (β i))} {G : ∀ i, c.ok (v i).W (v i).x → HBox (a i) (o i) → _ → Prop} {R}
    (none : ∀ i, R i none)
    (h : HDoes (c.Passing dom v) (a ·.1) (o ·.1) (fun _ => 1) (k ·.1) (fun y 𝓑 => P y.1 𝓑 (c.data (v y.1).W (v y.1).x))
      (fun y => G y.1 y.2.2.1.2) 0 fun y => R y.1) :
    HDoes Γ a o (fun _ => 1) k
      (fun i 𝓑 => .calling (Lv.opening (c.ok (v i).W (v i).x) (c.text (v i).W (v i).x) (v i).params) fun y => P i 𝓑 y.1)
      (fun i γ μ => ∀ ok, G i ok γ μ) 0 R := by
  classical
  let Made (i : Γ.ι) (y) : Prop := c.Passes dom (v i) ∧ y = (c.data (v i).W (v i).x, (v i).params)
  let Δ (kept : Γ.ι → Bool → Prop) := (Γ.ext _ kept).sub fun p => decide (c.ok (v p.1).W (v p.1).x) = true
  have passing {kept} : (Δ kept).Le (.of {z // c.Passes dom z})
      fun p => ⟨v p.1.1, proper p.1.1, of_decide_eq_true p.2⟩ := .call hv.weaken.weakenSub
  have params : Poly Γ fun i => (v i).params := by
    unfold LvIn.params LvIn.p
    exact (LvIn.ctx hv proper).params (poly_at_k hv.fst.fst).toPoly (poly_at_p hv.fst.fst)
  have inRange : Γ.Le (.of {z : LvIn // z.Proper dom}) fun i => ⟨v i, proper i⟩ := .call hv
  refine .imp (.calling (S := fun i => Common.askSig _ fun _ => β i) (ok := Made) (p := fun i _ => k i)
    (L := fun i γ q ν => ∀ made : Made i q, G i made.1.2 γ ν) (ans := fun i _ => R i)
    ?answers ?time ?asks fun _ => total_opening) ?goal ?sure
  case answers => exact (h.text fun y _ _ _ printed => by rwa [y.2.2.2]).imp fun _ _ _ good _ => good
  case time =>
    intro _ _ answers
    refine Feas.step_share (hc.poly_ok.le inRange).decide fun bit => .ite bit.eq_true ?_ (.pure .none)
    exact (hc.brisk.le passing).compute.bind (.bind (.step _ params.weaken.weakenSub.weaken)
      ((answers.le Ctx.Le.refl.ext.sub.ext.ext).ask (Poly.var.weaken.mk .var)))
  case asks =>
    refine fun i => asks_opening.asks.mono fun q ⟨ok, out, e⟩ => ⟨⟨proper i, ok⟩, Prod.ext ?_ e⟩
    exact out.val_eq.symm
  case sure => exact fun i _ out => (asks_opening.sure _ out).elim (· ▸ none i) fun ⟨_, given⟩ => given
  intro i γ μ law ok
  obtain ⟨O, good, law⟩ := law fun _ no => ⟨.pure .none, (absurd · no)⟩
  have out := (hc.brisk.halts ⟨_, proper i, ok⟩).out_val
  simp only [Lv.opening, ok, decide_true] at law
  obtain rfl : μ = O (c.data (v i).W (v i).x, (v i).params) := by
    refine law.unique (.step_bind (((out.computed.dist _).bind (κ := fun o => O (o, (v i).params)) fun _ _ => ?_).congr
      (PMF.pure_bind ..)))
    exact .step_bind (.ask rfl)
  exact good _ ⟨⟨proper i, ok⟩, rfl⟩

omit [HMode] in
/-- The analysis in the proof of Theorem 16.3, for the laws `O` of the answers to the calls. -/
private theorem Cover.Laws.Good.pr_levels {mode : HMode} {L : c.Laws dom} (h : L.Good) (hc : c.Good dom A H)
    {z : c.In dom} {β : HBox z.1.ins z.1.outs} (env : Among.ok β.env) (hβ : z.1.a.Tells β)
    {O : ∀ q, PMF ((lvSig z.1.n).Answer q)} (coins : ∀ m, O (.inl m) = .uniformOfFintype (Fin m → Bool))
    (emb : ∀ q, O (.inr (.inl q)) = L z β q)
    (tor : ∀ q, z.1.P.TorAsk z.1.p q → z.FindsShort β q (O (.inr (.inr (.inl q))))) {δ} (decodes : L.Decodes z β δ)
    (samples : z.1.Samples δ (O (.inr (.inr (.inr ()))))) {μ} (law : (z.1.P.levels z.1.B z.1.T z.1.p).Dist (.one O) μ) :
    μ.prob {o | ¬∃ y ∈ o, (z.1.a.task z.1.nb (A z.1.a z.1.nb) (H z.1.a z.1.nb)).IsSolution z.1.x y} ≤ 0.49 := by
  obtain ⟨plain, _, adv⟩ := hβ
  obtain ⟨Y, over⟩ := z.2.1.toOk.exists_overBy (p := z.1.p) (hc.spec z)
  have serves : z.1.P.Serves z.1.B z.1.T z.1.p (β.test z.Query) Y (L z β) (fun q => O (.inr (.inr (.inl q))))
      (O (.inr (.inr (.inr ())))) := by
    refine ⟨fun x χ hq v ⟨_, e, possible⟩ => (h.finds z β _ hq env).2 _ (e ▸ possible) v rfl,
      fun x χ hq => (h.finds z β _ hq env).1 plain Y (over χ hq.2), fun ub χ hq => tor _ hq plain Y (over χ hq.2),
      _, fun κ hκ => ?_, samples⟩
    obtain rfl : (boxDecoder δ).law = κ := funext fun x => (decodes x).unique (hκ x)
    rfl
  have laws : Laws.one O = Lv.lvLaws (L z β) (fun q => O (.inr (.inr (.inl q)))) (O (.inr (.inr (.inr ())))) := by
    funext q
    rcases q with m | q | q | _
    exacts [congrArg ({·}) (coins m), congrArg ({·}) (emb q), rfl, rfl]
  have fails := serves.prob_levels z.2.1.toOk (fine z.2.1.toOk) adv (A z.1.a z.1.nb) (H z.1.a z.1.nb)
  rw [Lv.g, Lv.g', LweArgs.ell_lv] at fails
  exact (laws ▸ law).below.pr_le (by norm_num) fails

omit [HMode] in
/-- Theorem 16.3 for a box that contains the test. The three kinds of calls are answered by `Find`, by the runs in case
(ii) and by the procedure `Q` of Corollary 2.7 for a decoder that implements the decoding algorithm. -/
theorem Cover.Laws.Good.levels {mode : HMode} {L : c.Laws dom} (h : L.Good) [HMode] (hc : c.Good dom A H)
    {Γ : Ctx} {v : Γ.ι → LvIn} (hv : Poly Γ v) (proper : ∀ i, (v i).Proper dom)
    {a o : Γ.ι → ℕ} {T : ∀ i, HBox (a i) (o i) → HBox (v i).ins (v i).outs → Prop} {𝓣} (lift : ServedBy mode ‹_› Γ 𝓣 T)
    {Q : ∀ i, Plug → _ → Printed (Option (List (QVec (v i).n)))}
    (short : HDoes (c.Passing dom v) (a ·.1) (o ·.1) (fun _ => 1) (fun y => (v y.1).callsShort)
      (fun y 𝓑 _ _ _ => Q y.1 𝓑 (c.data (v y.1).W (v y.1).x) (𝓣 y.1 𝓑)) fun y γ ν => ∀ β, Among.ok β.env →
        T y.1 γ β → ∃ δ, L.Decodes ⟨v y.1, y.2.2.1⟩ β δ ∧ (v y.1).Samples δ ν) :
    HDoes Γ a o (fun _ => 1) (fun i => (v i).a.count (v i).nb eLv)
      (fun i 𝓑 _ _ _ => Printed.calling (Lv.opening (c.ok (v i).W (v i).x) (c.text (v i).W (v i).x) (v i).params)
        (fun y => (v i).P.transfers (v i).a.k (v i).a.p (v i).B (v i).T (v i).p y.1 (Q i 𝓑 y.1)) (𝓣 i 𝓑))
      (fun i γ μ => (∃ β, T i γ β ∧ Among.ok β.env ∧ (v i).a.Tells β) →
        ((v i).a.task (v i).nb (A (v i).a (v i).nb) (H (v i).a (v i).nb)).IsInstance (v i).x →
        1 / 2 ≤ ((v i).a.task (v i).nb (A (v i).a (v i).nb) (H (v i).a (v i).nb)).wins (v i).x μ) tolerance := by
  obtain ⟨emb, -, other, tor⟩ := id h
  let Δ := c.Passing dom v
  let z (y : Δ.ι) : c.In dom := ⟨v y.1, y.2.2.1⟩
  have hz : Poly Δ z := Cover.poly_passing hv
  replace emb := lift Ctx.Le.refl.ext.ext (HDoes.le (mode := mode) emb (Ctx.Le.call hz).under)
  replace tor := lift Ctx.Le.refl.ext.ext (HDoes.le (mode := mode) tor (Ctx.Le.call hz).under)
  let Good (y : Δ.ι) (γ : HBox (a y.1) (o y.1)) : ∀ q, PMF ((lvSig (z y).1.n).Answer q) → Prop
    | .inl m => fun ν => ν = .uniformOfFintype (Fin m → Bool)
    | .inr (.inl q) => fun ν => ∀ β, Among.ok β.env → T y.1 γ β → ν = L (z y) β q
    | .inr (.inr (.inl q)) => fun ν =>
      (z y).1.P.TorAsk (z y).1.p q → ∀ β, Among.ok β.env → T y.1 γ β → (z y).FindsShort β q ν
    | .inr (.inr (.inr _)) => fun ν =>
      ∀ β, Among.ok β.env → T y.1 γ β → ∃ δ, L.Decodes (z y) β δ ∧ (z y).1.Samples δ ν
  let task i := (v i).a.task (v i).nb (A (v i).a (v i).nb) (H (v i).a (v i).nb)
  let Hyp i γ := (∃ β, T i γ β ∧ Among.ok β.env ∧ (v i).a.Tells β) ∧ (task i).IsInstance (v i).x
  have analysis (y : Δ.ι) γ μ (law : (∀ q, ¬(z y).1.P.Ask (z y).1.B (z y).1.T (z y).1.p q → ∃ ν, Good y γ q ν) →
      ∃ O, (∀ q, Good y γ q (O q)) ∧ ((z y).1.P.levels (z y).1.B (z y).1.T (z y).1.p).Dist (.one O) μ) :
      Hyp y.1 γ → μ.prob {o | ¬∃ s ∈ o, (task y.1).IsSolution (v y.1).x s} ≤ 0.49 := by
    rintro ⟨⟨β, serves, env, tells⟩, -⟩
    obtain ⟨O, good, law⟩ := law (by
      rintro (m | q | q | _) no
      exacts [(no trivial).elim, ⟨.pure none, fun β _ _ => (other _ β q no).symm⟩, ⟨.pure none, (absurd · no)⟩,
        (no trivial).elim])
    obtain ⟨δ, decodes, samples⟩ := good (.inr (.inr (.inr ()))) β env serves
    exact h.pr_levels hc env tells (fun m => good (.inl m)) (fun q => good (.inr (.inl q)) β env serves)
      (fun q hq => good (.inr (.inr (.inl q))) hq β env serves) decodes samples law
  let P i 𝓑 over : Printed _ :=
    fun _ _ _ => (v i).P.transfers (v i).a.k (v i).a.p (v i).B (v i).T (v i).p over (Q i 𝓑 over) (𝓣 i 𝓑)
  have runs : HDoes Δ (a ·.1) (o ·.1) (fun _ => 1) (fun y => (v y.1).a.count (v y.1).nb eLv)
      (fun y 𝓑 => P y.1 𝓑 (z y).over)
      fun y γ μ => Hyp y.1 γ → μ.prob {o | ¬∃ s ∈ o, (task y.1).IsSolution (v y.1).x s} ≤ 0.49 := by
    refine .text (.imp (.calling (ans := ⊤)
      (p := fun y => Lv.price (z y).1.n (nZero * (z y).1.a.count (z y).1.nb 18) (z y).1.callsShort)
      (Q := fun y 𝓑 q _ _ _ => Sum.rec (motive := fun q => Printed ((lvSig (z y).1.n).Answer q)) .toss
        (Sum.rec ((z y).1.P.onEmb (z y).1.a.k (z y).1.a.p (z y).1.B (z y).1.T (z y).1.p (z y).over)
          (Sum.rec ((z y).1.P.onTorus (z y).1.a.k (z y).1.a.p (z y).1.B (z y).1.T (z y).1.p (z y).over)
            fun _ => Q y.1 𝓑 (z y).over)) q (𝓣 y.1 𝓑))
      ?answers ?time ?asks ?count) analysis fun _ _ _ => trivial) fun _ _ _ _ => id
    case answers =>
      refine .add ?bits (.add emb (.add (.imp tor fun _ _ _ good _ => good) ?samples))
      case bits => exact .toss (@Poly.var _ _ (fun _ => ⟨InterfaceCode.q (S := coinSig)⟩) _)
      exact short.le Ctx.Le.refl.ext
    case time =>
      intro _ _ brief
      refine ((Cover.ctx hz).levels brief.inr.inl brief.inr.inr.inl brief.inr.inr.inr).mono ?_
      rintro _ (_ | _ | _ | _) _ given
      exacts [trivial, given, given, given]
    case asks => exact fun y => Lv.asks_levels y.2.2.1.1.toValid
    case count => exact fun y => Lv.total_levels.trans (Nat.cast_le.2 (y.2.2.1.1.calls_le y.2.2.1.1.rank.2))
  have whole := hc.opened hv proper (R := ⊤) (k := fun i => (v i).a.count (v i).nb eLv) (P := P) (fun _ => trivial)
    (G := fun i _ γ μ => Hyp i γ → μ.prob {o | ¬∃ y ∈ o, (task i).IsSolution (v i).x y} ≤ 0.49) runs
  have passes i γ (hyp : Hyp i γ) : c.ok (v i).W (v i).x := by
    obtain ⟨-, -, -, hA, hH⟩ := hyp.2
    obtain ⟨area_eq, height_eq⟩ := area_height_cols (v i).B (logb 2 (v i).T)
    exact hc.ok _ (proper i) (area_eq.trans_le (EReal.coe_le_coe_iff.1 hA))
      (height_eq.trans_le (EReal.coe_le_coe_iff.1 hH))
  have exact := whole.imp (G' := fun i γ μ => Hyp i γ → μ.prob {o | ¬∃ y ∈ o, (task i).IsSolution (v i).x y} ≤ 0.49)
    fun i γ _ fails hyp => fails (passes i γ hyp) hyp
  exact (exact.tolerant (H := Hyp)).imp fun _ _ _ wins hβ inst => wins ⟨hβ, inst⟩

/-- Theorem 16.3 for any computation of overlattices. -/
private theorem Cover.Good.transfers [Circuits.Built] [HSlot.Listed] [Fact HMode.allow] (hc : c.Good dom A H) {T}
    (printed : ∀ (v : LvIn) ⦃a o⦄ (𝓣 : Socket a o) s,
      Printed.calling (Lv.opening (c.ok v.W v.x) (c.text v.W v.x) v.params)
        (fun y => v.P.transfers v.a.k v.a.p v.B v.T v.p y.1 ((v.P.sampling v.B v.T).afterWriting [16, 3, 12]
          (decoding (v.P.decodes v.a.k v.a.p v.B v.T v.p y.1)) (Universal.OnFixed ·.steps))) 𝓣 s →
        T v.P v.a.k v.a.p v.a.q v.x 𝓣 s) : LweTransfers dom A H T := by
  obtain ⟨L, h⟩ := hc.exists_laws
  obtain ⟨U, decoder, fixed⟩ := h.exists_decoder
  let Γ := RedCtx fun z : Dom (LvRange dom) => TransQ.UpTo z.1.n
  let v (j : Γ.ι) : LvIn := ((j.1.1.1, j.1.2), j.2.1)
  have hw : Γ.Le (ParCtx _) (·.1) := Ctx.Le.refl.ext
  have hv : Poly Γ v := (hw.param.val.mk (hw.ins.mk hw.outs)).mk .var
  have short := (Cover.sampling.afterWriting [16, 3, 12] decoder
    (fun _ _ _ _ _ decodes emb x => by simpa only [law_boxDecoder, emb.law] using decodes x)
    (Universal.OnFixed ·.steps) fun z => (fixed z).template).calls fun _ => (mul_assoc ..).le
  have levels := h.levels hc hv (fun j => LvIn.proper_of j.1.1.2 j.2.2) .refl
    (Q := fun j _ over => ((v j).P.sampling (v j).B (v j).T).afterWriting [16, 3, 12]
      (decoding ((v j).P.decodes (v j).a.k (v j).a.p (v j).B (v j).T (v j).p over)) (Universal.OnFixed ·.steps))
    (.imp (.text (short.le (.call (Cover.poly_passing hv))) fun _ _ _ _ => id)
      fun _ _ _ ⟨δ, _, decodes, samples⟩ _ _ same => ⟨δ, same ▸ decodes, samples⟩)
  exact .of_does (poly_at_count Poly.self.val _) ((levels.text fun j _ _ _ => printed (v j) _ _).imp'
    fun _ β _ env _ wins hβ => wins ⟨β, rfl, env, hβ⟩) fun _ _ => TransQ.upTo_of_inst

omit [HMode] [Phase] [Among] [Circuits] in
/-- The tests `A_B(t) ≤ lg a` and `H_B(t) ≤ lg b` for rational numbers `a`, `b`. -/
private theorem poly_bounds {a b : {z : LvIn // z.Proper dom} → ℚ} (ha : Poly (.of _) a) (hb : Poly (.of _) b)
    (a0 : ∀ z, 0 < a z) (b0 : ∀ z, 0 < b z) : Poly (.of {z : LvIn // z.Proper dom}) fun z =>
      area (fam (cols z.1.B)) (logb 2 z.1.T) ≤ logb 2 (a z) ∧ height (fam (cols z.1.B)) (logb 2 z.1.T) ≤ logb 2 (b z) :=
  have g := LvIn.ctx (Poly.self (δ := {z : LvIn // z.Proper dom})).val (·.2)
  (poly_gsList g.cols (·.2.indep)).share fun lengths =>
    (Poly.area_le lengths g.hT.weaken ha.weaken (·.1.2.indep) (·.1.2.pos) (a0 ·.1)).and'
      (Poly.height_le lengths g.hT.weaken hb.weaken (·.1.2.indep) (·.1.2.pos) (b0 ·.1) (·.1.2.gridOk.ne))

end

/-! ## Powers of two -/

/-- The overlattice of Proposition 15.6. -/
@[expose] noncomputable def powCover : Cover where
  ok W x := area (fam (cols x.2.1)) (logb 2 x.2.2) ≤ W.a.k * W.a.lq - W.n ∧
    height (fam (cols x.2.1)) (logb 2 x.2.2) ≤ W.a.lq
  text W x := overText (min W.a.k x.1) W.a.q W.a.lq (cols x.2.1) x.2.2

private theorem overFits (z : {z // powCover.Passes LweArgs.Pow z}) :
    OverFits z.1.a.k z.1.a.q z.1.a.lq (cols z.1.B) z.1.T := by
  obtain ⟨z, h, hA, hH⟩ := z
  have len : (z.len : ℝ) ≤ z.nb := mod_cast h.gridOk.length_le
  exact ⟨h.range.mem.1, h.indep, h.pos, hH, .inr ((add_le_add hA len).trans_eq (sub_add_cancel ..))⟩

theorem good_powCover : powCover.Good LweArgs.Pow (fun a n => a.k * a.lq - n) fun a _ => a.lq := by
  have hv := (Poly.self (δ := {z // powCover.Passes LweArgs.Pow z})).val
  have hW := hv.fst.fst
  have g := LvIn.ctx hv (·.2.1)
  have hq := LweArgs.poly_q (LweAt.poly_a hW)
  have hl := (Poly.const 2).un_log hq
  have hk := (poly_at_k hW).un_min_left g.hn.toPoly
  have (z : {z // powCover.Passes LweArgs.Pow z}) : NeZero z.1.a.q := z.2.1.range.valid.neZero
  have rank (z : LvIn) : min z.a.k z.n = min z.a.k z.len := by rw [LvIn.len, length_cols]
  refine ⟨fun z h hA hH => ⟨hA, hH⟩, fun z hz => sure_overText.mono fun _ e => ?_, ?_,
    brisk_overText hk hq hl g.cols g.hT overFits (rank ·.1) g.hn⟩
  · exact e ▸ latL_cols z.B ▸ ((overFits ⟨z, hz⟩).spec (rank z)).1
  · have hW := (Poly.self (δ := {z : LvIn // z.Proper LweArgs.Pow})).val.fst.fst
    have hl := (Poly.const 2).un_log (LweArgs.poly_q (LweAt.poly_a hW))
    have hA := ((poly_at_k hW).un_mul hl).un_sub (LweAt.polyU_n hW)
    refine (poly_bounds ((QL.Poly.const 2).rat_pow hA) ((QL.Poly.const 2).rat_pow hl) (fun _ => by positivity)
      fun _ => by positivity).congr_iff fun z => ?_
    have lt : z.1.nb ≤ z.1.a.k * Nat.log 2 z.1.a.q := z.2.range.mem.2.le
    simp [powCover, logb_pow, LweArgs.lq, lt]

/-- P03 Theorem 16.3, with `C = cLv` in the factors and `nLv ≤ n̄`. -/
theorem levels_pow [HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow] :
    LweTransfers LweArgs.Pow (fun a n => a.k * a.lq - n) (fun a _ => a.lq)
      fun P k p₀ q x => P.forPowers k p₀ q x (Nat.log 2 q) :=
  good_powCover.transfers fun _ _ _ _ _ printed => by
    unfold LvIn.params LvIn.p at printed
    exact printed

/-! ## Arbitrary moduli -/

open GINX16 Module

variable {n k q : ℕ} {B : List (QVec n)} {T : ℚ}

/-- The hypotheses of Remark 18.7, for `T = 2^t`. -/
structure ModFits (k q : ℕ) (B : List (QVec n)) (T : ℚ) : Prop where
  indep : Indep B
  ne : B ≠ []
  pos : 0 < T
  q_pos : 0 < q
  height : height (fam B) (logb 2 T) ≤ logb 2 (q / B.length)
  area : B.length ≤ k ∨ area (fam B) (logb 2 T) ≤ k * logb 2 (q / B.length)

/-- The first `k` members of a basis are divided by `q`. -/
private theorem exists_over {r : ℕ} {b y : Fin r → Vec (Fin n)} (hb : LinearIndependent ℝ b) (hq : 0 < q)
    (e : ∀ i, y i = (if i.1 < k then (q : ℝ)⁻¹ else 1) • b i) : LinearIndependent ℝ y ∧
      ∃ (O : Over (spannedLattice b) k q) (e : O.k' = min k r), O.Y = spannedLattice y ∧
        ∀ x h i, O.lab ⟨latticePoint y x, h⟩ i = x ((i.cast e).castLE (min_le_right ..)) := by
  obtain ⟨hy, le, φ, surj, ker, lab⟩ :=
    exists_label (y := y) hb (min_le_right k r) (q := fun _ => q) (fun _ => hq) (by simpa using e)
  have span : ∀ v ∈ spannedLattice y, v ∈ linearSpan (spannedLattice b) := by
    refine (Submodule.span_le (p := (linearSpan (spannedLattice b)).restrictScalars ℤ)).2 ?_
    rintro _ ⟨i, rfl⟩
    rw [e]
    exact (linearSpan (spannedLattice b)).smul_mem
      _ (Submodule.subset_span (Submodule.subset_span (Set.mem_range_self i)))
  refine ⟨hy, ⟨spannedLattice y, min k r, φ, isLat_span hy, le, span, min_le_left .., surj, ker⟩, rfl,
    rfl, fun x h i => ?_⟩
  exact (congrArg (φ · i) (Subtype.ext (latticePoint_eq_sum_cast ℝ y x))).trans
    (lab x (latticePoint_eq_sum_cast ℝ y x ▸ h) i)

private theorem fam_divide (C : List (QVec n)) (i) : fam (divide (.replicate k q) C) i =
    (if i.1 < k then (q : ℝ)⁻¹ else 1) • fam C (i.cast List.length_mapIdx) := by
  refine (congrArg toSpace (List.getElem_mapIdx ..)).trans ((toSpace_smul ..).trans (congrArg (· • _) ?_))
  split_ifs with hi <;> simp [hi]

private theorem denOf_pos : (0 : ℚ) < denOf B T :=
  Nat.cast_pos.2 (Nat.mul_pos T.pos (List.prod_pos (List.forall_mem_map.2
    fun b _ => Finset.prod_pos fun i _ => (b i).pos)))

/-- Only the members of the basis are divided. -/
private theorem divide_replicate_min : divide (.replicate (min k B.length) q) B = divide (.replicate k q) B :=
  List.ext_getElem (by simp [divide]) fun i hi _ => by
    have lt : i < B.length := by simpa [divide] using hi
    simp [divide, List.getD_eq_getElem?_getD, List.getElem?_replicate, lt]

/-- The first `k` members of a basis `C` are divided by `q`; the map `𝖺` reads the first coefficients. -/
private theorem covers_divide {C : List (QVec n)} (indep : Indep C) (hq : 0 < q) {k' : ℕ} (rank : k' = min k C.length)
    (short : maxGramSchmidtNorm (fam (divide (.replicate k q) C)) ≤ T) : Covers (latL C) k q (divide (.replicate k q) C)
      (OverData.lab (divide (.replicate k q) C, List.ofFn fun i : Fin k' => Pi.single i 1)) T := by
  have len : (divide (.replicate k q) C).length = C.length := List.length_mapIdx
  obtain ⟨hy, O, e, hY, lab⟩ :=
    exists_over (k := k) (y :=
      fam (divide (.replicate k q) C)) ((linearIndependent_equiv (finCongr len)).2 indep) hq (fam_divide _)
  refine ⟨hy, short, ?_⟩
  rw [show latL C = _ from (spannedLattice_comp_of_surjective _ (finCongr len).surjective).symm]
  refine ⟨O, by rw [e, rank, len], hY, fun z hz i => ?_⟩
  generalize divide (.replicate k q) C = Y at *
  obtain ⟨x, rfl⟩ := mem_spanZ_iff.1 (mem_spanZ.2 (hY ▸ hz :))
  have point : toSpace (ratV x ᵥ* rowsOf Y) = latticePoint (fam Y) x := by
    simp [vecR_vecMul, latticePoint_eq_sum_cast ℝ]
  have lt : i.1 < Y.length := (i.2.trans_eq e).trans_le (min_le_right ..)
  simp only [point, OverData.lab, Indep.coords_eq hy]
  rw [lab, Finset.sum_apply, Finset.sum_eq_single ⟨i, lt⟩ (fun j _ ne => ?_) (by simp)]
  · simp [List.getD_eq_getElem?_getD, show i.1 < k' by omega, Pi.single_apply, Fin.ext_iff]
    rfl
  · by_cases hj : j.1 < k' <;> simp [List.getD_eq_getElem?_getD, hj, Pi.single_apply, Fin.ext_iff]
    exact fun e => (ne (Fin.ext e.symm)).elim

namespace ModFits

variable (h : ModFits k q B T)
include h

@[sign] private theorem one_le_length : (1 : ℝ) ≤ B.length := mod_cast List.length_pos_iff.2 h.ne

private theorem div_pos : (0 : ℝ) < q / B.length :=
  div_pos_iff_of_pos_left (Nat.cast_pos.2 h.q_pos) |>.2 (one_pos.trans_le h.one_le_length)

private theorem gsMax_div_le : maxGramSchmidtNorm (fam B) / T ≤ q / B.length :=
  (height_le_logb (h.indep.maxGramSchmidtNorm_pos h.ne) (mod_cast h.pos) h.div_pos).1 h.height

/-- The hypotheses of the second alternative of GINX16, Theorem 4.4, after the multiplication by `d`. -/
theorem fits (lt : ¬B.length ≤ k) {d : ℚ} (hd : 0 < d) : Fits (B.map (d • ·)) (d * T) (.replicate k q) := by
  have d0 : (0 : ℝ) < d := mod_cast hd
  have T0 : (0 : ℝ) < T := mod_cast h.pos
  refine fits_replicate (h.indep.scale hd.ne') (mul_pos hd h.pos) (by simpa using (not_le.1 lt).le)
    ?_ fun i hi => ?_
  · have defect : ∏ i, max 1 (‖gramSchmidt ℝ (fam B) i‖ / T) ≤ (q / B.length) ^ k :=
      (area_le_logb h.indep T0 (pow_pos h.div_pos k)).1 (by simpa only [logb_pow] using h.area.resolve_left lt)
    have scaled : ∏ i, max 1 (‖gramSchmidt ℝ (fam (B.map (d • ·))) i‖ / (d * T : ℚ)) ≤ ∏ i,
        max 1 (‖gramSchmidt ℝ (fam B) i‖ / T) := by
      rw [← (finCongr (List.length_map (as := B) (d • ·))).prod_comp]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => max_le_max_left _ ?_
      grw [Rat.cast_mul, norm_gs_scale_le hd.le, mul_div_mul_left _ _ d0.ne', finCongr_apply]
    grw [scaled, defect, List.length_map, B.length.descFactorial_le_pow, div_pow, Nat.cast_pow,
      mul_div_cancel₀ _ (by positivity)]
  · have rest : (0 : ℝ) < (B.length - i : ℕ) := mod_cast (by omega)
    grw [Rat.cast_mul, gsMax_scale_le hd.le, mul_div_mul_left _ _ d0.ne', h.gsMax_div_le, List.length_map]
    gcongr
    exact Nat.sub_le ..

/-- For `n ≤ k` the whole basis is divided by `q`. -/
private theorem gsMax_divide (le : B.length ≤ k) : maxGramSchmidtNorm (fam (divide (.replicate k q) B)) ≤ T := by
  have q0 : (0 : ℝ) < q := mod_cast h.q_pos
  have T0 : (0 : ℝ) < T := mod_cast h.pos
  have scaled : divide (.replicate k q) B = B.map ((q : ℚ)⁻¹ • ·) :=
    List.ext_getElem (by simp [divide]) fun i _ hi => by
      simp [divide, List.getD_eq_getElem?_getD, (List.length_map _ ▸ hi : i < B.length).trans_le le]
  have bound : maxGramSchmidtNorm (fam B) ≤ q * T := by
    grw [← div_le_iff₀ T0, h.gsMax_div_le, div_le_self q0.le h.one_le_length]
  grw [scaled, gsMax_scale_le (by positivity), bound, Rat.cast_inv, Rat.cast_natCast,
    inv_mul_cancel_left₀ q0.ne']

/-- P03 Remark 18.7, the overlattice; the running time is `brisk_modText`. -/
theorem spec {k' : ℕ} (rank : k' = min k B.length) {S : Interface} {ans : AllowedAnswers S} :
    (modText k k' q B T).Sure ans fun o => Covers (latL B) k q o.1 o.lab T := by
  unfold modText
  split
  · rw [rank, divide_replicate_min]
    exact .step (covers_divide h.indep h.q_pos rfl (h.gsMax_divide ‹_›))
  · obtain rfl : k = k' := (rank.trans (min_eq_left (not_le.1 ‹_›).le)).symm
    have pos := denOf_pos (B := B) (T := T)
    refine .step_bind (((h.fits ‹_› pos).meets_structuralText (ok := ⊤)).sure.bind ?_)
    rintro _ ⟨C, hC, rfl⟩
    refine .step ?_
    generalize (denOf B T : ℚ) = d at *
    have back : latL (C.map (d⁻¹ • ·)) = latL B := by
      rw [latL_scale, hC.latL_eq, ← latL_scale]
      simp [Function.comp_def, smul_smul, pos.ne']
    have commutes : divide (.replicate k q) (C.map (d⁻¹ • ·)) = (divide (.replicate k q) C).map (d⁻¹ • ·) :=
      List.ext_getElem (by simp [divide]) fun _ _ _ => by simp [divide, smul_comm d⁻¹]
    rw [← commutes]
    refine back ▸ covers_divide (hC.indep.scale (inv_pos.2 pos).ne') h.q_pos (by simpa [hC.length_eq] using rank) ?_
    grw [commutes, gsMax_scale_le (inv_pos.2 pos).le, hC.gsMax_divide_le, ← Rat.cast_mul, inv_mul_cancel_left₀ pos.ne']

end ModFits

/-- P03 Remark 18.7, the running time for the overlattice. -/
theorem brisk_modText {Γ : Ctx} {n k q k' : Γ.ι → ℕ} {B : ∀ i, List (QVec (n i))} {T : Γ.ι → ℚ} {S : Γ.ι → Interface}
    [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} (hn : PolyU Γ n) (hk : Poly Γ k) (hk' : PolyU Γ k')
    (hq : Poly Γ q) (hB : Poly Γ B) (hT : Poly Γ T) (h : ∀ i, ModFits (k i) (q i) (B i) (T i))
    (rank : ∀ i, k' i = min (k i) (B i).length) : Brisk Γ ans fun i => modText (k i) (k' i) (q i) (B i) (T i) := by
  have hl := QL.Poly.list_replicate hk' hq
  have fits i (lt : ¬(B i).length ≤ k i) : Fits ((B i).map (((denOf (B i) (T i) : ℕ) : ℚ) • ·))
      (denOf (B i) (T i) * T i) (.replicate (k' i) (q i)) := by
    rw [rank, min_eq_left (not_le.1 lt).le]
    exact (h i).fits lt denOf_pos
  have units : Poly Γ fun i => List.ofFn fun j : Fin (k' i) => (Pi.single j 1 : Fin (k' i) → ZMod (q i)) := by poly
  refine .ite (hB.list_length.nat_le hk) (.step _ ((divide.poly hl hB).mk units).weakenSub) ?_
  refine Feas.step_share (by poly [denOf]) fun den => .bind (feas_structuralText (by poly) (by poly) (by poly)
    (fun i => fits i.1.1 i.1.2) hn.weakenSub.weaken) (.step _ (by poly))

/-- The overlattice of Remark 18.7. -/
@[expose] noncomputable def modCover : Cover where
  ok W x := area (fam (cols x.2.1)) (logb 2 x.2.2) ≤ W.a.k * logb 2 (W.a.q / W.n) ∧
    height (fam (cols x.2.1)) (logb 2 x.2.2) ≤ logb 2 (W.a.q / W.n)
  text W x := modText W.a.k _ W.a.q (cols x.2.1) x.2.2

private theorem modFits (z : {z // modCover.Passes (fun a n => n < a.q) z}) :
    ModFits z.1.a.k z.1.a.q (cols z.1.B) z.1.T := by
  obtain ⟨z, h, hA, hH⟩ := z
  have q0 : 0 < z.a.q := Nat.zero_lt_of_lt h.range.mem
  have nb0 : 0 < z.nb := h.rank.1.trans h.rank.2
  have len0 : 0 < z.len := List.length_pos_iff.2 h.gridOk.ne
  have lg_le : logb 2 (z.a.q / z.nb) ≤ logb 2 (z.a.q / z.len) := by
    refine logb_le_logb_of_le one_lt_two (by positivity) ?_
    gcongr
    exact h.gridOk.length_le
  exact ⟨h.indep, h.gridOk.ne, h.pos, q0, hH.trans lg_le,
    .inr (hA.trans (mul_le_mul_of_nonneg_left lg_le (Nat.cast_nonneg _)))⟩

private theorem good_modCover :
    modCover.Good (fun a n => n < a.q) (fun a n => a.k * logb 2 (a.q / n)) fun a n => logb 2 (a.q / n) := by
  have hv := (Poly.self (δ := {z // modCover.Passes (fun a n => n < a.q) z})).val
  have g := LvIn.ctx hv (·.2.1)
  have hk := poly_at_k hv.fst.fst
  have hq := LweArgs.poly_q (LweAt.poly_a hv.fst.fst)
  refine ⟨fun z _ hA hH => ⟨hA, hH⟩, fun z hz => latL_cols z.B ▸ (modFits ⟨z, hz⟩).spec (by rw [length_cols]), ?_,
    brisk_modText g.hn hk.toPoly (hk.un_min_left g.hn.toPoly) hq g.cols g.hT modFits fun _ => by
      rw [length_cols]⟩
  · have hW := (Poly.self (δ := {z : LvIn // z.Proper fun a n => n < a.q})).val.fst.fst
    have ratio := (LweArgs.poly_q (LweAt.poly_a hW)).rat_natCast.rat_div (LweAt.polyU_n hW).toPoly.rat_natCast
    have pos (z : {z : LvIn // z.Proper fun a n => n < a.q}) : (0 : ℚ) < z.1.a.q / z.1.nb :=
      div_pos (Nat.cast_pos.2 (Nat.zero_lt_of_lt z.2.range.mem)) (Nat.cast_pos.2 (z.2.rank.1.trans z.2.rank.2))
    refine (poly_bounds (ratio.rat_pow (poly_at_k hW)) ratio (fun z => pow_pos (pos z) _) pos).congr_iff fun z => ?_
    simp [modCover, logb_pow]

/-- The first part of Remark 18.7: Theorem 16.3 for all moduli `q > n̄`, with the bounds `A = k lg (q/n̄)` and
`H = lg (q/n̄)`. -/
theorem levels_moduli [HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow] :
    LweTransfers (fun a n => n < a.q) (fun a n => a.k * logb 2 (a.q / n)) (fun a n => logb 2 (a.q / n)) Lv.forModuli :=
  good_modCover.transfers fun _ _ _ _ _ printed => by
    unfold LvIn.params LvIn.p at printed
    exact printed

end QL.P03
