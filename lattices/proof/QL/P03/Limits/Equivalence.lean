/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Ranks.Theorem
import QL.P02.AverageCvp
import QL.P03.Quick
import QL.Prob.Test.Solvers
import QL.Num.Logs.Basic

/-! # Paper 3: claims in the introduction to Part 2, and the algorithms of Section 14.1 -/

public section

namespace QL.P03

namespace Prelim

open Real Matrix

/-- PAPER. P03 Section 14: `2^(ϑ N) q^(k/N)` is minimal for `N = N_*`, and `2^(ϑ N_*) = α^(-1/2)`: `q^(k/N) ≤ α^(-1/2)`
for `N = ⌈N_*⌉`. -/
theorem rankStar_spec {k q : ℕ} {α : ℝ} (hk : 1 ≤ k) (hq : 2 ≤ q) (hα : 0 < α) (hα' : α < 1) :
    IsMinOn (fun N : ℝ => 2 ^ (slope k q α * N) * (q : ℝ) ^ (k / N)) (Set.Ioi 0) (rankStar k q α) ∧
      (2 : ℝ) ^ (slope k q α * rankStar k q α) = α ^ (-1 / 2 : ℝ) ∧
      (q : ℝ) ^ (k / ⌈rankStar k q α⌉₊ : ℝ) ≤ α ^ (-1 / 2 : ℝ) := by
  have lg_pos : 0 < lgInv α := by positivity
  refine ⟨fun N (hN : 0 < N) => ?_, by logs [slope, rankStar, lgInv], ?_⟩
  · have gap : slope k q α * N + logb 2 q * (k / N) -
        (slope k q α * rankStar k q α + logb 2 q * (k / rankStar k q α)) =
        (lgInv α * N - 2 * k * logb 2 q) ^ 2 / (4 * k * logb 2 q * N) := by
      unfold slope rankStar
      field
    have gap_nonneg := gap.ge.trans' (by positivity)
    rw [Set.mem_ofPred_eq]
    logs
  · have exponent : logb 2 q * (k / ⌈rankStar k q α⌉₊) ≤ lgInv α / 2 := by logs [rankStar]
    logs [lgInv]

/-- PAPER. P03 Section 14: if numbers `pᵢ` with mean `0` are at least `-ℓ/2`, then `A = ∑ max {0, pᵢ + ℓ/2}` is `n
ℓ/2`. -/
theorem defect_eq {n : ℕ} {p : Fin n → ℝ} {l : ℝ} (h : ∑ i, p i = 0) (h' : ∀ i, -l / 2 ≤ p i) :
    ∑ i, max 0 (p i + l / 2) = n * l / 2 := by
  rw [Finset.sum_congr rfl fun i _ => max_eq_right (by linarith [h' i]), Finset.sum_add_distrib, h]
  simp [mul_div_assoc]

end Prelim

open QL.Common Real

/-! ## Search SVP from LWE -/

private theorem InMinima.two_le {a : LweArgs} {n : ℕ} (h : InMinima a n) : 2 ≤ n :=
  have ⟨_, large, _⟩ := h
  le_trans (by norm_num [nLv]) large

/-- The algorithm of Proposition 16.5, followed by the choice of a shortest vector. -/
private theorem exists_shortest [HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed]
    [Fact HMode.allow] : FindsFrom (O := RatVector) LweArgs.By InMinima
    (fun a n => (SVP n (cMin * n ^ (3 / 2 : ℝ) * a.ell n / a.α)).IsSolution) eMin fun a n B =>
      (a.minima cLv n B).within fun t => t.bind fun o => .pure (o.bind fun v => shortest (.ofFn v)) := by
  refine exists_minima.map (f := fun _ _ o => o.bind fun v => shortest (.ofFn v)) ?_ ?_
  · have hn := LweAt.polyU_n
      (red_par (I := fun z : Dom InMinima => RatMatrix z.1.n z.1.n) (P := fun _ => HasIndependentColumns)).param.val
    poly
  · rintro ⟨⟨a, n⟩, range⟩ W W' hW law B hB
    rw [law B hB]
    refine (hW B hB).trans ((PMF.pr_mono _ ?_).trans_eq (PMF.pr_map ..).symm)
    rintro _ ⟨v, rfl, hv⟩
    exact P02.sol_shortest (one_le_two.trans range.two_le) hB hv

variable (G : Type) [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Gates.Turned G]

/-- P03 Section 14: the algorithm of Proposition 16.5, then the choice of a shortest vector, solves search SVP. -/
theorem exists_svpFromLWE :
    ∃ᵈ (s : MadeA) (s' : MadeM) (d : ℕ), SVPFromLWE G nLv cMin (2 * eMin) (.made s s' d) := by
  obtain ⟨τ₀, words⟩ := exists_words G
  obtain ⟨s, s', d, solves⟩ := FindsFrom.exists_both G words exists_shortest fun _ _ range => ⟨range.1, range.two_le⟩
  exact ⟨s, s', d, inferInstance, cLv, LevelMeans.quick, by norm_num [cMin, cLv], fun φ => ⟨Form.quickTurns words,
    fun a l n V valid hq hn noise rank broken => solves φ _ a n V le_rfl ⟨valid, hn, l, hq, noise, rank⟩ broken⟩⟩

/-! ## The equivalence of LWE and SIVP -/

variable {κ C k m q n : ℕ} {K : ℝ} {α : ℚ}

/-- The clauses of `InEquivalence` by name. -/
private structure Clauses (K : ℝ) (C k m q : ℕ) (α : ℚ) (n : ℕ) : Prop where
  dim : 1 ≤ k
  α_pos : 0 < α
  α_lt : α < 1
  power : ∃ l : ℕ, q = 2 ^ l
  noise : C * logb 2 k ≤ lgInv α
  le_modulus : lgInv α + C * logb 2 k ≤ logb 2 q
  modulus_le : logb 2 q ≤ (k : ℝ) ^ K
  le_samples : rankStar k q α ≤ m
  samples_le : m ≤ (k : ℝ) ^ (K + 1)
  le_rank : rankStar k q α / K ≤ n
  rank_le : n ≤ K * rankStar k q α

namespace InEquivalence

variable (H : InEquivalence K C k m q α n)
include H

private theorem clauses : Clauses K C k m q α n := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := H
  constructor <;> assumption

private theorem lgInv_pos : 0 < lgInv α := P03.lgInv_pos (mod_cast H.clauses.α_pos) (mod_cast H.clauses.α_lt)

private theorem lgInv_le : lgInv α ≤ logb 2 q := by
  have : 0 ≤ C * logb 2 k := mul_nonneg C.cast_nonneg (logb_nonneg one_lt_two (mod_cast H.clauses.dim))
  linarith [H.clauses.le_modulus]

private theorem le_rankStar : 2 * k ≤ rankStar k q α := two_mul_le_rankStar H.lgInv_pos H.lgInv_le

private theorem two_le_dim : 2 ≤ k := by
  by_contra! lt
  obtain rfl : k = 1 := le_antisymm (Nat.le_of_lt_succ lt) H.clauses.dim
  have two_le_one := H.le_rankStar.trans (H.clauses.le_samples.trans H.clauses.samples_le)
  norm_num at two_le_one

private theorem two_le_modulus : 2 ≤ q := by
  by_contra! lt
  have lg_pos : 0 < logb 2 q := H.lgInv_pos.trans_le H.lgInv_le
  interval_cases q <;> simp at lg_pos

private theorem ceil_le : ⌈rankStar k q α⌉₊ ≤ m := Nat.ceil_le.2 H.clauses.le_samples

theorem ceilStar_eq : ceilStar k m q α = ⌈rankStar k q α⌉₊ :=
  P03.ceilStar_eq (two_pos.trans_le H.two_le_modulus) H.clauses.α_pos H.clauses.α_lt H.ceil_le

omit H in
/-- PAPER. P03 Section 14: a success probability or advantage `≥ k^(-K)` has a rational lower bound
`δ ∈ [k^(-K-1), k^(-K)]`. -/
theorem exists_rat {K : ℝ} {C k m q n : ℕ} {α : ℚ} (H : InEquivalence K C k m q α n) (hK : 1 ≤ K) :
    ∃ δ : ℚ, (k : ℝ) ^ (-(K + 1)) ≤ δ ∧ δ ≤ (k : ℝ) ^ (-K) ∧ δ ≤ 1 := by
  have one_lt : (1 : ℝ) < k := mod_cast H.two_le_dim
  obtain ⟨δ, lower, upper⟩ := exists_rat_btwn (rpow_lt_rpow_of_exponent_lt one_lt (by linarith : -(K + 1) < -K))
  exact ⟨δ, lower.le, upper.le, by logs⟩

end InEquivalence

/-- The hypotheses of Theorem 20.1 hold with `K + 1` in place of `K`. -/
theorem InEquivalence.inRanks {a : LweArgs} (H : InEquivalence K C a.k a.m a.q a.α n) (hK : 1 ≤ K)
    (hδ : (a.k : ℝ) ^ (-(K + 1)) ≤ a.δ) (hδ' : a.δ ≤ 1) : a.InRanks (K + 1) C n := by
  have c := H.clauses
  have two_le : (2 : ℝ) ≤ a.k := mod_cast H.two_le_dim
  have rank := H.le_rankStar
  have δ_pos : (0 : ℝ) < a.δ := lt_of_lt_of_le (by positivity) hδ
  have m_pos : (1 : ℝ) ≤ a.m := by linarith [c.le_samples]
  refine { c with
    valid := ⟨c.dim, mod_cast m_pos, H.two_le_modulus, c.α_pos, c.α_lt, mod_cast δ_pos, hδ'⟩
    dim := H.two_le_dim
    samples := c.samples_le
    success := hδ
    modulus_le := c.modulus_le.trans (rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    le_rank := le_trans ?_ c.le_rank
    rank_le := c.rank_le.trans ?_ }
  all_goals
    gcongr <;> linarith

theorem poly_take {Γ : Ctx} {k m m' : Γ.ι → ℕ} {R T : Γ.ι → Type} [∀ i, Enc (R i)] [∀ i, Enc (T i)]
    {x : ∀ i, Samples (R i) (T i) (m i) (k i)} (hm : PolyU Γ m') (hx : Poly Γ x) (le : ∀ i, m' i ≤ m i) :
    Poly Γ fun i => (x i).take (.castLE (le i)) := by
  have index : Poly (Γ.all fun i => Fin (m' i)) fun p => p.2.1.castLE (le p.1) := Poly.var.fin_castLE
  exact .mk (.submatrix_rows (.fin hm) hx.fst index) (.fun_comp (.fin hm) (hx.snd.weaken.app index))

/-- A solver that takes `m` samples is run on the first `m` of `m'` samples. -/
theorem ToLwe.drop [HMode] [Phase] [Among] {ι : Type} [Enc ι] {Hyp : Cond ι} {k m m' q p c : ι → ℕ} [∀ i, NeZero (q i)]
    {α : ι → ℝ} {P} (h : ToLwe Hyp k m q p α c P) (hm : PolyU (.of ι) m) (le : ∀ i, m i ≤ m' i) :
    ToLwe Hyp k m' q p α c fun i x => P i (x.take (.castLE (le i))) := by
  obtain ⟨hc, _, h, reached⟩ := h
  obtain ⟨L, good, h⟩ := h.exists_laws
  have par : (RedCtx (I := SamplesAt k m' q p) fun _ _ => True).Le (ParCtx ι) (·.1) := red_par
  have first := poly_take (hm.le (.call par.param)) Poly.var fun z => le z.1.1
  refine ⟨hc, _, h.le (le_red par first fun _ => trivial), fun w β W env hβ law => ?_⟩
  have solver := reached w β (fun x => L ⟨w, x, trivial⟩ β) env hβ fun x _ => (good ⟨w, x, trivial⟩ β env).1
  obtain rfl : W = fun x => L ⟨w, x.take (.castLE (le w.1)), trivial⟩ β := funext fun x => law x trivial
  refine solver.trans_eq ?_
  simp only [RandomFunction.finds, ← lweTorusAt_map_take (Fin.castLE_injective (le w.1)), PMF.bind_map,
    Function.comp_def]

/-- The situations of the first claim: those of Theorem 20.1 (a) with `δ = k^(-κ)`. -/
private abbrev RedLeast (κ : ℕ) : Type := {z : RedAt G κ // z.a.δ = 1 / z.a.k ^ κ}

private theorem exists_redLeast {τ₀} (words : Words G τ₀) (hκ : 2 ≤ κ) : ∃ᵈ (s : MadeA) (s' : MadeM) (e : ℕ),
    ∀ _ : Form, let _ := Form.circuits G τ₀
    ∀ z : RedLeast G κ, let a := z.1.a; let given := ((a.k, a.m, a.q, a.p, a.α, a.solver), z.1.n)
    (∀ Q : ℝ, (a.k ^ cRed κ : ℕ) ≤ Q → Both.Solves (.made s s' e) a.k given z.1.V Q
      (SIVP z.1.n (2 ^ ((1 + 1 / κ) * slope a.k a.q a.α * z.1.n))) (1 - 2⁻¹ ^ z.1.n)) ∧
    ∀ L, HasIndependentColumns L → Both.Follows (.made s s' e) a.k (given, L) z.1.V
      (stored [14, 1, 0] a.δ fun δ => (toRank (ranksSetup κ) cB κ (1 / κ) { a with δ } z.1.n).text L) := by
  let Γ := told (ι := Σ i : RedLeast G κ, {B : RatMatrix i.1.n i.1.n // HasIndependentColumns B}) (·.1.1.a.k)
    fun j => ((((j.1.1.a.k, j.1.1.a.m, j.1.1.a.q, j.1.1.a.p, j.1.1.a.α, j.1.1.a.solver), j.1.1.n), j.2.1),
      unary j.1.1.V.inputQubits, unary j.1.1.V.outputQubits)
  have input : Poly Γ _ := .given
  have numbers := input.snd.fst.fst.fst
  have hk : Poly Γ fun j => j.1.1.a.k := numbers.fst
  have least : Poly Γ fun j => j.1.1.a.δ :=
    (by poly : Poly Γ fun j => (1 / j.1.1.a.k ^ κ : ℚ)).congr (·.1.2.symm)
  have args : Poly Γ fun j => j.1.1.a := LweArgs.poly_of hk numbers.snd.fst numbers.snd.snd.fst
    numbers.snd.snd.snd.fst numbers.snd.snd.snd.snd.fst least numbers.snd.snd.snd.snd.snd
  have par := poly_at_ranks hκ input.fst args (·.1.1.range) input.snd.fst.snd.enum_of_matrix.un input.snd.snd.fst
    (·.1.1.broken)
  have given : Poly (.of (RedLeast G κ)) fun z => LweAt.mk z.1.a z.1.n := Poly.self.of_enc fun _ => rfl
  have red [HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow] :
      ToSivp (ι := RedLeast G κ) (fun w β => w.1.1.a.By β) (·.1.n)
        (fun z => (1 + 1 / κ) * slope z.1.a.k z.1.a.q z.1.a.α * z.1.n) (fun z => z.1.a.k ^ cRed κ) fun z L =>
          stored [14, 1, 0] z.1.a.δ fun δ => (toRank (ranksSetup κ) cB κ (1 / κ) { z.1.a with δ } z.1.n).text L :=
    .stored (v := fun z : RedLeast G κ => z.1.a.δ)
      (Q := fun z δ => (toRank (ranksSetup κ) cB κ (1 / κ) { z.1.a with δ } z.1.n).text) [14, 1, 0]
      (LweArgs.poly_δ (LweAt.poly_a given))
      ((sivpBy_red hκ (given.le Recorded.le) (.un_const 0) (·.1.1.1.range.big hκ)).text.mono (fun _ _ h => h)
        (fun _ => le_rfl) (((poly_at_k given).un_pow (cRed κ)).le Recorded.le)
        fun z => Nat.pow_le_pow_right z.1.1.1.range.valid.1 (kRed_le_cRed hκ))
  exact ToSivp.exists_both words red (u := (·.1.a.k))
    (g := fun z => ((z.1.a.k, z.1.a.m, z.1.a.q, z.1.a.p, z.1.a.α, z.1.a.solver), z.1.n)) (V := (·.1.V))
    (·.1.broken.wf) (fun z E => z.1.broken.by E) (par.of_enc fun _ => rfl) (·.fst.fst) (·.1.range.valid.1)

omit [Gates.Lawful G] [Enc G] [Gates.Turned G] in
variable {G} in
/-- A smaller lower bound for the success probability or advantage. -/
private theorem LweArgs.Broken.of_le {a : LweArgs} {V : QuantumCircuit G} (h : a.Broken V) {δ : ℚ} (le : δ ≤ a.δ) :
    LweArgs.Broken { a with δ } V := by
  obtain ⟨_, wf, wins⟩ := h
  refine ⟨‹_›, wf, ?_⟩
  revert wins
  cases a.solver <;> exact (Rat.cast_le.2 le).trans

/-- The situations of the second claim: those of Theorem 20.1 (b) with `m ≥ ⌈N_*⌉`. -/
private structure AttMore (κ : ℕ) : Type extends AttAt G κ where
  ceil : ceilStar a.k a.m a.q a.α = N
  enough : N ≤ a.m

private instance : Enc (AttMore G κ) :=
  ⟨fun z => enc (UnaryNumber.mk z.a.k, UnaryNumber.mk z.a.m, z.a.q, z.a.α, UnaryNumber.mk z.n)⟩

omit [Gates.Lawful G] [Enc G] [Gates.Turned G] in
/-- The number `⌈N_*⌉` is recorded, and the algorithm of Theorem 20.1 (b) is run on that many samples. -/
private theorem AttMore.toLwe [HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow]
    (hκ : 2 ≤ κ) : ToLwe (ι := AttMore G κ)
      (BySivp (·.n) (fun z => (1 - 1 / κ) * slope z.a.k z.a.q z.a.α * z.n) fun z => z.a.k ^ cRed κ)
      (·.a.k) (·.a.m) (·.a.q) (·.p) (·.a.α) (fun z => z.a.k ^ cRed κ) fun z x => stored [14, 1, 1] z.N fun N _ _ 𝓢 s =>
        ∃ h : N ≤ z.a.m, fromRank (ranksSetup κ) cB κ (1 / κ) z.a z.n N z.p (x.take (.castLE h)) 𝓢 s := by
  have given :
      Poly (.of (AttMore G κ)) fun z => (UnaryNumber.mk z.a.k, UnaryNumber.mk z.a.m, z.a.q, z.a.α,
        UnaryNumber.mk z.n) :=
    Poly.self.of_enc fun _ => rfl
  have hk : PolyU (.of (AttMore G κ)) (·.a.k) := given.fst
  have hm : PolyU (.of (AttMore G κ)) (·.a.m) := given.snd.fst
  have hN := (polyU_ceilStar hk hm given.snd.snd.fst given.snd.snd.snd.fst).toPoly.congr
    (a' := fun z : AttMore G κ => z.N) (·.ceil)
  let N (z : AttMore G κ) := z.N
  have par := Recorded.le (v := N)
  have read : PolyU (.of (Recorded N)) (·.1.1.N) := .of_bd Recorded.read ((hm.bd.le par).of_le fun z => z.1.1.enough)
  have numbers := given.le par
  have params : Poly (.of (Recorded N)) (·.1.1.toAttAt) := (numbers.fst.mk (numbers.snd.snd.fst.mk
    (numbers.snd.snd.snd.fst.mk (numbers.snd.snd.snd.snd.mk read)))).of_enc fun _ => rfl
  have att : ToLwe (ι := Recorded N) _ _ _ _ _ _ _ _ := (AttAt.toLwe G hκ).comp params (fun _ _ h => h)
    (fun _ _ h => h) (fun _ _ _ solver same => funext (same · trivial) ▸ solver) ((hk.un_pow _).le par) fun _ => le_rfl
  exact .stored (v := N) [14, 1, 1] hN
    ((att.drop read (·.1.1.enough)).text fun z _ _ _ _ _ printed => ⟨z.1.1.enough, printed⟩)

private theorem exists_attMore {τ₀} (words : Words G τ₀) (hκ : 2 ≤ κ) : ∃ᵈ (s : MadeA) (s' : MadeM) (e : ℕ), ∀ _ : Form,
    let _ := Form.circuits G τ₀
    ∀ z : AttMore G κ, (∀ Q : ℝ, (z.a.k ^ cRed κ : ℕ) ≤ Q →
    Both.HalfSolves (.made s s' e) z.a.k (z.a.k, z.a.q, z.a.α, z.n) z.V Q z.a.k z.a.m z.a.q z.p z.a.α) ∧
      ∀ x : Samples _ _ z.a.m z.a.k, Both.Follows (.made s s' e) z.a.k ((z.a.k, z.a.q, z.a.α, z.n), x) z.V
        (stored [14, 1, 1] z.N fun N _ _ 𝓢 s =>
          ∃ h : N ≤ z.a.m, fromRank (ranksSetup κ) cB κ (1 / κ) z.a z.n N z.p (x.take (.castLE h)) 𝓢 s) := by
  let Γ := told (ι := Σ z : AttMore G κ, Samples (ZMod z.a.q) (ZMod (2 ^ z.p)) z.a.m z.a.k) (·.1.a.k)
    fun j => (((j.1.a.k, j.1.a.q, j.1.a.α, j.1.n), j.2), unary j.1.V.inputQubits, unary j.1.V.outputQubits)
  have input : Poly Γ _ := .given
  have numbers : Poly Γ fun j => (j.1.a.q, j.1.a.α, j.1.n) := input.snd.fst.fst.snd
  have hk : PolyU Γ fun j => j.1.a.k := input.fst
  have hm : PolyU Γ fun j => j.1.a.m := input.snd.fst.snd.snd.enum_of_fun.un
  have hn : PolyU Γ fun j => j.1.n :=
    .of_bd numbers.snd.snd ((hk.bd.pow (κ + 3)).of_le fun j => (j.1.range.big hκ).rank_le_pow)
  exact ToLwe.exists_both words (AttMore.toLwe G hκ) (u := (·.a.k)) (g := fun z => (z.a.k, z.a.q, z.a.α, z.n))
    (V := (·.V)) (·.solves.1) (fun z E => z.solves.solver E)
    ((hk.mk (hm.mk (numbers.fst.mk (numbers.snd.fst.mk hn)))).of_enc fun _ => rfl) (·.fst) (·.range.valid.1)

/-- Section 14.1, for `K + 1 ≤ κ` and `ε ≥ 1/κ`: Theorem 20.1 with `K + 1` in place of `K`; the algorithm for SIVP
takes `δ = k^(-κ)`, and the solver for LWE drops the samples beyond `⌈N_*⌉`. -/
theorem exists_equivalence (hκ : 2 ≤ κ) : ∃ᵈ (s₁ : MadeA) (s₁' : MadeM) (e₁ : ℕ) (s₂ : MadeA) (s₂' : MadeM) (e₂ : ℕ),
    ∀ K ε : ℝ, 1 ≤ K → K + 1 ≤ κ → 1 / κ ≤ ε →
      RanksEquivalent G 256 K ε (cRed κ) (.made s₁ s₁' e₁) (.made s₂ s₂' e₂) := by
  obtain ⟨τ₀, words⟩ := exists_words G
  obtain ⟨s₁, s₁', e₁, red⟩ := exists_redLeast G words hκ
  obtain ⟨s₂, s₂', e₂, att⟩ := exists_attMore G words hκ
  refine ⟨s₁, s₁', e₁, s₂, s₂', e₂, fun K ε hK le hε => .of_ranks hκ le hε fun φ => ⟨Form.quickTurns words,
    fun a n V H δ_ge δ_le broken => ?_, fun k m q α n V H solves p _ hp => ?_⟩⟩
  · have range : a.InRanks κ (cRed κ) n := (H.inRanks hK δ_ge δ_le).mono (by linarith) le le_rfl
    have k_pos : (0 : ℝ) < a.k := mod_cast H.clauses.dim
    have power : (a.k : ℝ) ^ (-κ : ℝ) = (1 / a.k ^ κ : ℚ) := by simp [rpow_neg k_pos.le]
    have least : (1 / a.k ^ κ : ℚ) ≤ a.δ := Rat.cast_le.1 (power.ge.trans range.success)
    have range' : LweArgs.InRanks { a with δ := 1 / a.k ^ κ } κ (cRed κ) n :=
      have ⟨hk, hm, hq, α_pos, α_lt, _⟩ := range.valid
      { range with
        valid := ⟨hk, hm, hq, α_pos, α_lt, by positivity, least.trans δ_le⟩
        success := power.le }
    have red := red φ ⟨⟨_, n, V, range', broken.of_le least⟩, rfl⟩
    rw [Nat.ceil_natCast]
    refine ⟨fun B hB => (red.1 _ (Nat.cast_pow ..).le B hB).mono fun μ wins => wins.trans ?_, red.2⟩
    exact sivp_wins_mono (rpow_le_rpow_of_exponent_le one_le_two (by gcongr)) ..
  · have α_pos : (0 : ℝ) < α := mod_cast H.clauses.α_pos
    have k_pos : (1 : ℝ) ≤ k := mod_cast H.clauses.dim
    have N_pos : 0 < ⌈rankStar k q α⌉₊ := Nat.ceil_pos.2 (by linarith [H.le_rankStar])
    have N_le := H.ceil_le
    have δ_ge : (k : ℝ) ^ (-(K + 1)) ≤ (1 : ℚ) := by logs
    have range : LweArgs.InRanks ⟨k, m, q, p, α, 1, true⟩ κ (cRed κ) n :=
      (InEquivalence.inRanks (a := ⟨k, m, q, p, α, 1, true⟩) H hK δ_ge le_rfl).mono (by linarith) le le_rfl
    have digits : logb 2 (2 ^ 8 * ⌈rankStar k q α⌉₊ / α) ≤ p := by logs
    have solves' : SolvesUpTo V (SIVP n (2 ^ ((1 - 1 / κ) * slope k q α * n))) (k ^ cRed κ) :=
      ⟨solves.1, fun B hB small => (solves.2 B hB small).trans
        (sivp_wins_mono (rpow_le_rpow_of_exponent_le one_le_two (by gcongr)) ..)⟩
    have att := att φ ⟨⟨_, n, _, p, V, range, rfl, digits, solves'⟩, H.ceilStar_eq, N_le⟩
    exact ⟨att.2, att.1 _ (Nat.cast_pow ..).le⟩

end QL.P03
