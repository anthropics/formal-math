/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.PartThree.Problem
public import QLStatement.P02.Side.EndsProblem
import QL.Run.Texts.OnTape
import QL.Text.Alg.Law.Chance
import QL.P02.Iterate.Coins
import QL.P02.PartThree.Main
import QL.P02.PartThree.Classical
import QL.Num.Logs.Basic
public import QL.Crypto.Wires

/-! # Paper 2, after Problem 23.2: an algorithm for the problem replaces the quantum step

`Rounding.Fast` says that the choices of Appendix B.2 are allowed and are computed in polynomial time. -/

public section

namespace QL.P02

open Alg Real Euclid Common End Matrix Submodule

variable {n k m q p r l c : ℕ}

/-! ## Classical randomized circuits -/

section
variable {Γ : Ctx} {X : Γ.ι → Type} [∀ i, Enc (X i)] {D : Γ.ι → Coined}

theorem Coined.poly_coins (h : Poly Γ D) : PolyU Γ fun i => (D i).coins :=
  Poly.fst (h.of_enc (b := fun i => (UnaryNumber.mk (D i).coins, (D i).C)) fun _ => rfl)

theorem Coined.poly_circuit (h : Poly Γ D) : Poly Γ fun i => (D i).C := by poly

/-- A run of the circuit takes polynomial time. -/
theorem Coined.brisk_test (h : Poly Γ D) {x : ∀ i, X i} (hx : Poly Γ x) :
    Brisk Γ (fun _ => ⊤) fun i => (D i).test (x i) := by
  have coins := Coined.poly_coins h
  have circuit := Coined.poly_circuit h
  refine .bind (.coin coins) (.step_let (hx.weaken.mk ?_) (.pure (.snd .var)))
  poly [Coined.value, Coined.input]

end

theorem Coined.dist_test {X : Type} [Enc X] (D : Coined) (x : X) : (D.test x).Dist .fair (D.orc List.head? x) :=
  fun f => (Law.ask (S := coinSig) (q := D.coins) (L := .fair) rfl).map (fun u => D.value List.head? x (.ofFn u)) f

/-- The first `n` bits, with zeros after the end. -/
private def padded (n : ℕ) (l : List Bool) : List Bool := .ofFn fun i : Fin n => l.getD i false

private theorem prefix_padded {n : ℕ} {l : List Bool} (h : l.length ≤ n) : l <+: padded n l :=
  List.prefix_iff_getElem.2 ⟨by simpa [padded], fun i hi => by simp [padded, hi]⟩

private derive_poly padded

/-- A probabilistic polynomial-time algorithm on inputs of bounded size is computed by a randomized circuit, which is
written in polynomial time. -/
theorem Coined.exists_computes {Γ : Ctx} {X γ : Γ.ι → Type} [∀ i, Enc (X i)] [∀ i, Dec (X i)] [∀ i, Enc (γ i)]
    [∀ i, Enc.Injective (γ i)] {t : ∀ i, X i → Alg coinSig (γ i)} (hΓ : (QCtx.of Γ).Ok)
    (small : Small Γ X fun _ _ => True) (hX : PolyDec Γ X) (fast : Brisk (Γ.all X) (fun _ => ⊤) fun p => t p.1 p.2.1)
    (ends : ∀ i x, ∃ μ, (t i x).Dist .fair μ) : ∃ D : Γ.ι → Coined, Poly Γ D ∧
      ∀ i, (D i).Computes (t i) ∧ ∀ x μ, (t i x).Dist .fair μ → (D i).orc reading x = μ.map some := by
  obtain ⟨_, tosses, enough⟩ := fast.exists_coins
  obtain ⟨ρ, hρ, le_ρ⟩ := exists_unary hΓ tosses small
  obtain ⟨a, ha, le_a⟩ := exists_unary hΓ (PBd.length Poly.var.bitsOf) small
  let Δ := Γ.ext (fun _ => List Bool) fun i l => l.length = a i + ρ i
  have bits : Small Γ (fun _ => List Bool) fun i l => l.length = a i + ρ i :=
    .of_le (((PBd.const 2).mul (ha.un_add hρ).bd).add (.const 1)) fun _ l e => e ▸ leafCount_bits_le l
  let run (i) (l : List Bool) := (t i (dec (BinaryTree.parse (l.take (a i))))).hosted tape (l.drop (a i))
  have brisk : Brisk Δ (fun _ => ⊤) fun p => run p.1 p.2.1 := Brisk.hosted_tape (fast.le (Ctx.Le.refl.ext.cut
    (hX.weaken.app (Poly.list_take_un ha.weaken .var).val_parse) fun _ => trivial)) (.list_drop_un ha.weaken .var)
  let word (i) (z : Option (γ i × List Bool)) : List Bool := z.elim [] fun y => true :: bitsOf y.1
  have shown := brisk.poly_shown (out := fun p : Δ.ι => word p.1) (fun _ => sure_val _)
    (Poly.var.option_elim .nil ((Poly.const true).cons Poly.var.fst.bitsOf))
  obtain ⟨o, ho, le_o⟩ := exists_unary hΓ (PBd.length shown.snd) bits
  obtain ⟨C, hC, spec⟩ := Poly.exists_recording (s := fun _ l => l) (r := fun i l => (((run i l).unfold ⊤).upTo []).1)
    (f := fun i l => padded (o i) (word i (run i l).val)) ⟨.inp, hΓ.inp⟩ hΓ.unary (ha.un_add hρ) ho (fun _ _ => rfl)
    (shown.share fun shown => shown.fst.mk (padded.poly ho.weaken⁺ shown.snd)) fun _ _ h => ⟨h, by simp [padded]⟩
  let D (i) : Coined := ⟨ρ i, C i⟩
  have input i (x : X i) u : (D i).input x u = padded (a i) (bitsOf x) ++ u := by
    simp [Coined.input, D, padded, (spec i).1.inputs]
  have length i (x : X i) (u : List Bool) (len : u.length = ρ i) : ((D i).input x u).length = a i + ρ i := by
    simp [input, padded, len]
  have runs i x u : run i ((D i).input x u) = (t i x).hosted tape u := by
    have left : (padded (a i) (bitsOf x)).length = a i := List.length_ofFn
    have parsed : BinaryTree.parse (padded (a i) (bitsOf x)) = enc x :=
      BinaryTree.parse_eq_of_prefix (prefix_padded (le_a i x trivial))
    simp only [run, input, List.take_left' left, List.drop_left' left, parsed, dec_enc]
  have computes i x (u : List Bool) (len : u.length = ρ i) :
      ∃ y, (t i x).onTape u = some y ∧ (D i).value reading x u = some y := by
    obtain ⟨has, -, eval, -⟩ := spec i
    obtain ⟨μ, hμ⟩ := ends i x
    have succeeds := hμ.isSome_onTape (ω := u) ((enough ⟨i, x, trivial⟩).trans (mod_cast len ▸ le_ρ i x trivial))
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ succeeds : ((t i x).hosted tape u).val.isSome)
    refine ⟨y.1, congrArg (Option.map Prod.fst) e, ?_⟩
    have room := le_o i _ (length i x u len)
    rw [Coined.value, ite_eq_left (by simpa [D, has.inputs] using le_a i x trivial), eval _ (length i x u len),
      reading_eq_some]
    simp only [runs, e] at room ⊢
    exact prefix_padded room
  refine ⟨D, (hρ.mk hC).of_enc fun _ => rfl,
    fun i => ⟨⟨(spec i).1.wellFormed, BoolCircuit.Records.runsAlg ?_ fun p len => ?_,
    computes i⟩, fun x μ hμ => ?_⟩⟩
  · exact ((spec i).2.2.2.comp (fun p : X i × List Bool => (D i).input p.1 p.2) fun p => length i p.1 p.2).congr
      fun p len => ⟨len, rfl, by rw [runs]⟩
  · exact runs i p.1 p.2 ▸ brisk.unfolds_silent ⟨i, _, length i p.1 p.2 len⟩
  · rw [← hμ.onTape ((enough ⟨i, x, trivial⟩).trans (mod_cast le_ρ i x trivial)), Cryptography.coins_eq_uniform,
      PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun u => ?_)
    obtain ⟨y, taped, value⟩ := computes i x (.ofFn u) List.length_ofFn
    exact value.trans taped.symm

/-! ## Attempts -/

instance : HasCoins (finSig n k m q p r) where
  event _ := trivial
  events _ _ := (Laws.fn_le_const fun _ _ => le_rfl).trans (add_zero _).le

theorem Correct.mono {ε γ γ' : ℝ} {B : List (QVec n)} {d : ℚ} (le : γ ≤ γ') (h₀ : 0 ≤ integerSmoothing ε * d) :
    ∀ {a}, Correct ε γ B d a → Correct ε γ' B d a
  | some (.inl _), h => ⟨fun u hu => ⟨(h.1 u hu).1, (h.1 u hu).2.trans (mul_le_mul_of_nonneg_right le h₀)⟩, h.2⟩
  | some (.inr _), h => h

section
variable {T : Test k m q p} {I : Iter ℚ n} {η : ℝ} (hI : I.Good k m q η)
include hI

/-- The grid is fine enough for Problem 23.2 at the width `s(ϱ)` of the last round. -/
private theorem Iter.Good.fine_problem (j) :
    6 * √I.B.length * ‖dualFamily (fam I.B) j‖ / ((I.setup q).s I.ϱ : ℚ) ≤ 2 ^ I.lgR q := by
  have s_pos : (0 : ℝ) < ((I.setup q).s I.ϱ : ℚ) := hI.s_pos hI.ϱ_pos
  have ϱ_le : 9 * re I.ϱ ≤ re I.rhoUp :=
    le_trans (by logs [hI.ϱ0, hI.len_pos, re_le_re.2 (hI.le_rho 0), maxGramSchmidtNorm_nonneg (fam I.B)]) hI.le_rhoUp.1
  have width_le : 2 * (√2 / re ((I.setup q).s I.ϱ)) ≤ q * re I.rhoUp := by
    nlinarith [hI.sqrt_two_div_s_le hI.ϱ_pos, hI.q0, hI.ϱ0]
  refine le_trans ?_ (hI.fine width_le j)
  grw [hI.indep.length_le, re_rat]
  logs [1 ≤ √2]

/-- An accepted decoder is an instance of Problem 23.2. -/
private theorem Iter.Good.decodes {ω} (accepted : (I.setup q).failure T (I.lgR q) I.ϱ ω ≤ re I.f₀) :
    End.Decodes (rowsOf I.B)ᵀ ((I.setup q).s I.ϱ) (I.lgR q) fun x => ((I.setup q).decLaw T _ I.ϱ ω x).map some := by
  have failure_le : 1 - decodingProbability (fam I.B) (I.lgR q) ((I.setup q).s I.ϱ : ℚ) ((I.setup q).decLaw T _ I.ϱ ω) ≤
      re I.f₀ := accepted
  exact P02.decodes hI.indep (re_pos.1 (hI.s_pos hI.ϱ_pos)) hI.fine_problem
    (by linarith [Iter.Good.f₀_le (I := I), hI.ε_small])

/-- The attempts fail with probability at most `ε₀`. -/
private theorem Iter.Good.third_pow_le : (1 / 3 : ℝ) ^ I.runs ≤ re (I.ε₀ q) := by
  obtain ⟨ε₀_pos, ε₀_le⟩ := hI.ε₀_mem
  have pos : 0 < re (I.ε₀ q) := re_pos.2 ε₀_pos
  have runs_ge : log (1 / re (I.ε₀ q)) ≤ I.runs := by
    linarith [hI.runs.le, I.B.length.cast_nonneg (α := ℝ)]
  logs

end

/-- Vectors that pass the test are a correct answer with the factor `6 c n / α`. -/
private theorem correct_of_passes [Rounding] {P : Par} (ok : P.Ok n) {x : List (QVec n) × ℚ} (hx : PairOk x) {η : ℝ}
    (hI : (P.step x).iter.Good P.k P.m P.q η) {v} (passes : (P.step x).Passes c v) :
    Correct P.ε (6 * c * n / P.α) x.1 x.2 (some (.inl (.ofFn v))) := by
  obtain ⟨indep, short⟩ := passes
  set s : ℚ := (P.step x).setup.s (P.step x).ϱ
  have s_pos : (0 : ℝ) < s := hI.s_pos hI.ϱ_pos
  have inv_s_le : 1 / (s : ℝ) ≤ √(2 * n) * stepRho P.ε x.2 / P.α := hI.inv_s_le hI.ϱ_pos
  have α_pos : (0 : ℝ) < P.α := ok.α_pos
  have rank_le : (x.1.length : ℝ) ≤ n := mod_cast hI.indep.length_le
  refine ⟨fun u hu => ⟨mem_spanZ.1 (short u hu).1, ?_⟩, ?_⟩
  · have sq_le : ‖toSpace u‖ ^ 2 ≤ c ^ 2 * x.1.length / s ^ 2 := by
      rw [norm_vecR_sq]
      exact_mod_cast (short u hu).2
    calc ‖toSpace u‖ ≤ √(c ^ 2 * n / s ^ 2) := le_sqrt_of_sq_le (sq_le.trans (by gcongr))
      _ = c * √n * (1 / s) := by logs
      _ ≤ c * √n * (√(2 * n) * (3 * (integerSmoothing P.ε * x.2)) / P.α) := by grw [inv_s_le, (ok.rho_mem hx.2).2]
      _ ≤ _ := by logs [ok.eta_mul_pos hx.2]
  · refine eq_of_le_of_finrank_eq (spanL_le.2 fun u hu => sp_latL x.1 ▸ subset_span (mem_spanZ.1 (short u hu).1)) ?_
    rw [indep.finrank_spanL, hx.1.indep.finrank_spanL, List.length_ofFn]

section
variable [Rounding] {run : Handing}

/-- A solution passes the test. -/
private theorem Job.passes_of_solves {J : Job n} {v} (h : ShortWithin (rowsOf J.B)ᵀ (J.setup.s J.ϱ) c v) :
    J.Passes c v := by
  obtain ⟨full, short⟩ := h
  refine ⟨(indep_cols (B := (of v)ᵀ)).2 full.2, List.forall_mem_ofFn_iff.2 fun i => ⟨mem_spanZ.2 ?_, ?_⟩⟩
  · have mem := full.1 i
    rwa [lat_eq_latL, cols_rowsOf] at mem
  · rw [← Rat.cast_le (K := ℝ), ← norm_vecR_sq]
    refine (pow_le_pow_left₀ (norm_nonneg _) (short i) 2).trans_eq ?_
    rw [div_pow, mul_pow, sq_sqrt (Nat.cast_nonneg _)]
    simp

/-- If the decoder with the test `T` is an instance of Problem 23.2, the attempts are made with a procedure that solves
it. -/
private def Handing.Solves (run : Handing) (c : ℕ) (J : Job n) (T : Test J.k J.m J.q J.p) : Prop := ∀ ω O,
  (End.Decodes (rowsOf J.B)ᵀ (J.setup.s J.ϱ) (J.iter.lgR J.q) fun x => (J.setup.decLaw T _ J.ϱ ω x).map some) →
    ∃ t μ, Likely (2 / 3) (ShortWithin (rowsOf J.B)ᵀ (J.setup.s J.ϱ) c) μ ∧ t.Dist (finLaws T O) μ ∧
      ∀ P, (run J ω c).prob (finLaws T O) P = (J.attempts t c).prob (finLaws T O) P

private theorem prob_attempts {J : Job n} {T O μ t} (dist : Dist (finLaws T O) t μ)
    (solved : Likely (2 / 3) (ShortWithin (rowsOf J.B)ᵀ (J.setup.s J.ϱ) c) μ) :
    (J.attempts t c).prob (finLaws T O) (· = none) ≤ .ofReal (1 / 3) ^ J.iter.runs := by
  refine prob_tries (((dist.map_step _).prob _).trans_le ?_)
  rw [PMF.pr_map]
  refine ENNReal.ofReal_le_ofReal
    (le_trans (PMF.pr_mono _ ?_) ((PMF.pr_compl ..).trans_le (sub_le_comm.1 (le_trans (by norm_num) solved))))
  rintro _ rejected ⟨v, rfl, solves⟩
  simp [Job.passes_of_solves solves] at rejected

private theorem prob_shortWith [Rounding.Allowed] {P : Par} {T : Test P.k P.m P.q P.p} (ok : P.Ok n)
    (hq : √2 ^ n ≤ P.q) (hc : 1 ≤ c) (hT : IsDist T P.α P.δ) {x : List (QVec n) × ℚ} (hx : PairOk x)
    (solves : run.Solves c (P.step x) T) (O : ∀ y, PMF ((P.step x).Step.Answer y)) :
    ((P.step x).shortWith run c).prob (finLaws T O) (¬Correct P.ε (6 * c * n / P.α) x.1 x.2 ·) ≤
      .ofReal (3 / 4 * P.ε₁) := by
  obtain ⟨η, ready⟩ := (ok.step hx).ready T O (write := fun _ _ _ => .nil)
  have hI := ready.toGood
  have right {y} (hy : (P.step x).iter.Right y) : Correct P.ε (6 * c * n / P.α) x.1 x.2 y := by
    have α_pos : (0 : ℝ) < P.α := ok.α_pos
    have c_ge : (1 : ℝ) ≤ c := mod_cast hc
    exact (ok.correct hx hy).mono (by gcongr; linarith) (ok.eta_mul_pos hx.2).le
  have one_round : (P.step x).iter.rounds P.q = 1 := hI.rounds_eq (ok.one_round hq hx)
  refine wp_whether.trans_le ?_
  split_ifs with large
  · refine ready.pr_iterateWith large hT (fun lt => absurd (one_round ▸ lt) (lt_irrefl 1))
      (fun _ => right) fun ω accepted => ?_
    obtain ⟨t, μ, solved, dist, attempted⟩ := solves ω O (hI.decodes accepted)
    refine (attempted _).trans_le ((prob_mono fun y out => not_imp_comm.1 fun found => ?_).trans
      ((prob_attempts dist solved).trans ?_))
    · obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 found
      obtain ⟨_ | v, -, tested⟩ := out_tries out
      · cases out_step.1 tested
      obtain ⟨passes, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 (out_step.1 tested).symm
      exact correct_of_passes ok hx hI passes
    · rw [← ENNReal.ofReal_pow (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hI.third_pow_le
  · exact (prob_eq_zero (hI.right_small.mono fun _ h => not_not.2 (right h))).trans_le zero_le

/-- The conclusion of the classical Theorem C fails with probability at most `3/4 · 2^(-n)`. -/
private theorem prob_solving [Rounding.Allowed] {I : Lwe} {B : RatMatrix n n} (h : I.Numbers n) (hq : √2 ^ n ≤ I.q)
    (hB : Common.HasIndependentColumns B) (hc : 1 ≤ c) {T} (hT : I.Distinguishes T)
    (solves : ∀ x : List (QVec n) × ℚ, PairOk x → run.Solves c ((I.par n (failure 9 4 n)).step x) T) {O}
    (answers : (I.par n (failure 9 4 n)).RunsAsk (n := n) (Job.shortWith run c) T O) :
    ((scalesOn B).prob (.one O) fun o => ¬∃ v ∈ o, SpansWithin I constC (constC * c) B v) ≤
      .ofReal (3 / 4 * 2⁻¹ ^ n) := by
  have ok := h.ok (failure_mem (c := 9) (k := 4) h.two_le (by norm_num))
  exact total_failure h.two_le ▸ prob_spans h hB fun x hx =>
    answers x hx _ (by positivity [ok.ε₁_pos]) (prob_shortWith ok hq hc hT hx (solves x hx) _)

/-- If `q ≥ 2^(n/2)`, the quantum step is not called, unless `run` calls it. -/
private theorem asks_shortWith [Rounding.Allowed] {I : Lwe} (h : I.Numbers n) (hq : √2 ^ n ≤ I.q)
    (classical : ∀ (J : Job n) ω, (run J ω c).Asks ⊤ (·.isLeft)) (x : List (QVec n) × ℚ) (hx : PairOk x) :
    (((I.par n (failure 9 4 n)).step x).shortWith run c).Asks ⊤ (·.isLeft) :=
  have ok := h.ok (failure_mem (c := 9) (k := 4) h.two_le (by norm_num))
  (ok.step hx).asks_ending (ok.one_round hq hx) (classical _)

private theorem asks_attempts {J : Job n} {t : Alg J.Sig _} (classical : t.Asks ⊤ (·.isLeft)) :
    (J.attempts t c).Asks ⊤ (·.isLeft) :=
  .tries (.bind classical fun _ _ => .step)

private theorem Job.dist_decoder (J : Job n) (T : Test J.k J.m J.q J.p) (ω x) :
    (J.decoder ω x).Dist (.one T.law) (J.setup.decLaw T _ J.ϱ ω x) :=
  have ⟨_, dist, _, law⟩ := J.setup.dist_decode T (J.iter.lgR J.q) J.ϱ ω x
  law ▸ dist.map _

end

/-- The input of the algorithm for Problem 23.2. -/
private noncomputable abbrev Job.problem [Rounding] (J : Job n) : ℕ × ℕ × RatMatrix n J.B.length × ℚ × ℕ :=
  (n, J.B.length, (rowsOf J.B)ᵀ, J.setup.s J.ϱ, 2 ^ J.iter.lgR J.q)

section
variable [Rounding] [Rounding.Fast] {Γ : Ctx} {n : Γ.ι → ℕ} {J : ∀ i, Job (n i)} (hJ : Job.Given Γ J)
include hJ

omit hJ in
private theorem Job.Known.attempts (hJ : Job.Known Γ J) {t} (c : ℕ) (fast : Brisk Γ (fun _ => finAns) t) :
    Brisk Γ (fun _ => finAns) fun i => (J i).attempts (t i) c := by
  have bound : Poly Γ fun i => (c : ℚ) ^ 2 * (J i).B.length / (J i).setup.s (J i).ϱ ^ 2 := by poly
  poly [Job.attempts, Job.Passes]

private theorem Job.Given.shortWith {run : Γ.ι → Handing} (c : ℕ)
    (fast : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι} {ω}, Δ.Le Γ φ → (Job.Noted Δ fun x => J (φ x)) → Poly Δ ω →
      Brisk Δ (fun _ => finAns) fun x => run (φ x) (J (φ x)) (ω x) c) :
    Brisk Γ (fun _ => finAns) fun i => (J i).shortWith (run i) c :=
  hJ.whether_large fun le known => known.iterateWith .blank fun le' => fast (le'.trans le)

private theorem Job.Given.problem (hl : PolyU Γ fun i => (J i).iter.lgR (J i).q) : Poly Γ fun i => (J i).problem := by
  poly

omit [Rounding] [Rounding.Fast] in
private theorem Job.Given.solutions : PolyDec Γ fun i => Fin (J i).B.length → QVec (n i) := by
  poly [PolyDec.rat, PolyDec.pi]

end

private theorem quick_fin {Γ : Ctx} {n k m q p r : Γ.ι → ℕ} :
    QuickCoins Γ fun i => (finAns : AllowedAnswers (finSig (n i) (k i) (m i) (q i) (p i) (r i))) :=
  .ask ((PolyT.const _).cons ((PolyT.const _).cons Poly.var))
    ((Small.pi (PolyEnum.fin .var) .all_bool).mono fun _ _ _ _ => trivial)

/-! ## Oracles -/

/-- The program `R` as a text. -/
private noncomputable def oracleSolver (R : PolyOracleProgram) : ShortSolver where
  bd {d r} B s l := R.wide 0 (d, r, B, s, 2 ^ l)
  text {d r} B s l := R.stepwise (Fin r → QVec d) (fun _ : Coset r l => Coefficients r) 0 (d, r, B, s, 2 ^ l)

private theorem plays_oracleSolver (R : PolyOracleProgram) : (oracleSolver R).Plays R := fun _ _ _ _ _ 𝒪 _ runs => by
  refine ⟨R.runAs_stepwise runs.halts, _, runs.law, Law.distributed ?_⟩
  convert PolyOracleProgram.dist_stepwise (P := R) (𝒪 := 𝒪) fun _ => le_rfl using 1
  · rw [Cryptography.laws_spec]
    funext x
    cases x <;> rfl
  · rfl

private theorem solves_oracleSolver [Rounding] {R : PolyOracleProgram} (hR : SolvesShort R c) (J : Job n) (T) :
    (oracleSolver R).handing.Solves c J T := fun ω O decodes =>
  ⟨_, _, (hR _ _ _ _ _ _ decodes).law, (PolyOracleProgram.dist_stepwise (P := R) (bd := fun _ => R.wide 0 J.problem)
    fun _ => le_rfl).via (L' := finLaws T O) (fun _ => .ask rfl) fun x _ => ((J.dist_decoder T ω x).map _).inr.inl,
    fun _ => rfl⟩

private theorem Job.Noted.oracleSolver [Rounding] [Rounding.Fast] {Γ : Ctx} {n : Γ.ι → ℕ} {J : ∀ i, Job (n i)}
    (hJ : Job.Noted Γ J) (R : PolyOracleProgram) {ω : ∀ i, Omega ℚ (n i) (J i).k (J i).m (J i).q} (hω : Poly Γ ω) :
    Brisk Γ (fun _ => finAns) fun i => (oracleSolver R).handing (J i) (ω i) c := by
  have rank := hJ.hB.un_length
  have input := hJ.problem hJ.lgR
  have run := R.fast_stepwise (O := fun i (_ : Coset (J i).B.length ((J i).iter.lgR (J i).q)) =>
    Coefficients (J i).B.length)
    (bd := fun i _ => R.wide 0 (J i).problem) (.un_const 0) input
    (.pi (.fin rank) (.zmod ((Poly.const 2).nat_pow hJ.lgR))) hJ.solutions
    ⟨(R.poly_wide (.un_const 0) input).weaken, .pi (.fin rank.weaken) .int⟩
  refine hJ.attempts c (run.brisk_via quick_fin (.inl (.inr (.bind ?_ (.pure (.some .var))))))
  exact .bind (hJ.weaken.decode hJ.hϱ.weaken hω.weaken hJ.lgR.weaken .var) (.pure (.fst .var))

/-- P02, after Problem 23.2, with oracles: the classical version of Theorem C, if the program `R` solves the problem for
`g = c √r`. -/
theorem exists_classicalC [Rounding] [Rounding.Fast] (R : PolyOracleProgram) (hc : 1 ≤ c) :
    ∃ᵈ s : MadeAfter, ClassicalC R s.oalg c constC := by
  obtain ⟨hB, hI⟩ := InstAsk.given
  obtain ⟨s, closed⟩ := hI.exists_oalg 9 4 (by norm_num) (caller_scalesOn hB (·.num.two_le) (·.basis))
    (s := Job.shortWith (oracleSolver R).handing c)
    (fun hJ => hJ.shortWith (run := fun _ => (oracleSolver R).handing) c fun _ noted => noted.oracleSolver R)
    (fun z => asks_shortWith z.num z.wide fun _ _ =>
      asks_attempts (.via (fun _ => .ask rfl) fun _ _ => .inl fun _ _ => rfl)) fun h => Lwe.poly_bound h.fst
  refine ⟨s, fun hR => ⟨rfl, _, inferInstance, _, Picks.allowed_bits, plays_oracleSolver R, fun n I B h hq hB => ?_⟩⟩
  refine (closed ⟨n, I, B, h, hq, hB⟩).imp_right fun runs T hT => runs T _ _ (by positivity) fun O answers => ?_
  exact prob_solving h hq hB hc hT (fun _ _ => solves_oracleSolver hR _ _) answers

/-! ## Circuits -/

/-- The program `R` as a text. -/
private noncomputable def circuitSolver (R : PolyOracleProgram) : CircuitSolver := fun d r B s l D =>
  R.alone (Fin r → QVec d) 0 (d, r, B, s, 2 ^ l, D)

private theorem plays_circuitSolver (R : PolyOracleProgram) : (circuitSolver R).Plays R := fun _ _ _ _ _ _ _ returns =>
  ⟨PolyOracleProgram.runAlone_alone returns.halts, returns.dist_alone.imp fun _ h => ⟨h.1, h.2.distributed⟩⟩

section
variable [Rounding]

private theorem Job.dist_decoderOn (J : Job n) (ω) (C : Coined) (x) :
    (J.decoderOn ω C x).Dist .fair (J.setup.decLaw (p := J.p) (C.orc List.head?) (J.iter.lgR J.q) J.ϱ ω x) :=
  (J.dist_decoder _ ω x).subst fun y _ => (C.dist_test y).map _

/-- The circuits that are written have the laws of the decoder. -/
private def Writer.Lawful (write : Writer) : Prop := ∀ {n} (J : Job n) (ω C), J.Ok → ∀ x,
  (write J ω C).orc reading x = (J.setup.decLaw (p := J.p) (C.orc List.head?) (J.iter.lgR J.q) J.ϱ ω x).map some

private theorem solves_circuitSolver {R : PolyOracleProgram} (hR : SolvesShortFrom R c) {write : Writer}
    (decodes : write.Decodes) (lawful : write.Lawful) {J : Job n} (ok : J.Ok) (C : Coined) :
    ((circuitSolver R).handing write C).Solves c J (C.orc List.head?) := fun ω O inst =>
  have ⟨μ, solved, dist⟩ := (hR _ _ _ _ _ _ (decodes J ω C ok).1 (funext (lawful J ω C ok) ▸ inst)).dist_alone
  ⟨_, μ, solved, dist.coined (L := finLaws _ O) fun _ => .ask rfl, fun _ => prob_step_bind ..⟩

/-- An input of the method that writes the circuit. -/
private structure Order : Type where
  {n : ℕ}
  J : Job n
  ok : J.Ok
  ω : Omega ℚ n J.k J.m J.q
  C : Coined

/-- The circuit of the decoder is written in polynomial time; the writer is handed the dual basis and the numbers. -/
private theorem exists_writer [Rounding.Fast] : ∃ write : Writer, write.Decodes ∧ write.Lawful ∧
    ∀ {Γ : Ctx} {n : Γ.ι → ℕ} {J : ∀ i, Job (n i)} {ω C}, Job.Noted Γ J → Poly Γ ω → Poly Γ C →
      Poly Γ fun i => write (J i) (ω i) (C i) := by
  classical
  let x (z : Order) := (unary z.J.told, z.J.written, z.ω, z.C, unary (z.J.iter.lgR z.J.q), enc z.J.fixed)
  let Γ := Ctx.given x
  have input : Poly Γ x := .given
  have hl := PolyU.of_unary input.snd.snd.snd.snd.fst
  have hJ : Job.Known Γ Order.J := (Job.Given.of_written (.of_unary input.fst) (fun _ => le_rfl) input.snd.fst
    (·.ok)).known_fixed (input.snd.snd.snd.snd.snd.of_enc fun _ => rfl)
  have rank := hJ.hB.un_length
  have circuit : Poly Γ Order.C := input.snd.snd.snd.fst
  have fast : Brisk (Γ.all fun z : Order => Coset z.J.B.length (z.J.iter.lgR z.J.q)) (fun _ => ⊤) fun x =>
      x.1.J.decoderOn x.1.ω x.1.C x.2.1 :=
    .subst (.bind (hJ.weaken.decode hJ.hϱ.weaken input.snd.snd.fst.weaken hl.weaken .var) (.pure (.fst .var)))
      (by poly [Coined.brisk_test]) (fun _ _ _ _ _ => trivial) fun _ _ => trivial
  obtain ⟨D, hD, spec⟩ := Coined.exists_computes (t := fun z : Order => z.J.decoderOn z.ω z.C)
    (.of (Poly.un_leafCount input) .sz) (small_cos rank hl)
    (.pi (.fin rank) (.zmod ((Poly.const 2).nat_pow hl))) fast fun z x => ⟨_, z.J.dist_decoderOn z.ω z.C x⟩
  refine ⟨fun _ J ω C => if ok : J.Ok then D ⟨J, ok, ω, C⟩ else C, fun J ω C ok => ?_, fun J ω C ok x => ?_,
    fun {_ _ J ω C} hJ hω hC => ?_⟩
  · simpa only [dite_eq_left ok] using (spec ⟨J, ok, ω, C⟩).1
  · simpa only [dite_eq_left ok] using (spec ⟨J, ok, ω, C⟩).2 x _ (J.dist_decoderOn ω C x)
  · exact (hD.le (Poly.le_given (φ := fun i => (⟨J i, hJ.ok i, ω i, C i⟩ : Order))
      ((Poly.unary hJ.told).mk (hJ.written.mk (hω.mk (hC.mk ((Poly.unary hJ.lgR).mk hJ.known.fixed.enc))))))).congr
        fun i => by simp [hJ.ok i]

private theorem Job.Noted.circuitSolver [Rounding.Fast] {Γ : Ctx} {n : Γ.ι → ℕ} {J : ∀ i, Job (n i)}
    (hJ : Job.Noted Γ J) (R : PolyOracleProgram) {write : Writer} {ω : ∀ i, Omega ℚ (n i) (J i).k (J i).m (J i).q}
    {C : Γ.ι → Coined} (written : Poly Γ fun i => write (J i) (ω i) (C i)) :
    Brisk Γ (fun _ => finAns) fun i => (circuitSolver R).handing write (C i) (J i) (ω i) c := by
  exact .step_let written
    (hJ.weaken.attempts c ((R.brisk_alone (.un_const 0) (by poly) hJ.solutions.weaken).coined quick_fin))

end

private theorem starts_subst {S S' : Interface} {E : Type} {D : Display S E} {h : ∀ q : S'.Query, Alg S (S'.Answer q)}
    (starts : D.Starts) : (D.withCalls fun q => (h q).Shown D).Starts := ⟨fun _ => Shown.start starts _, starts.2⟩

/-- P02, after Problem 23.2: the same with circuits. -/
theorem exists_classicalCircuits [Rounding] [Rounding.Fast] (R : PolyOracleProgram) (hc : 1 ≤ c) :
    ∃ᵈ s : MadeAfter, ClassicalCircuits R s.oalg c constC := by
  obtain ⟨write, decodes, lawful, written⟩ := exists_writer
  let Γ := told (fun z : InstAsk × Coined => z.1.I.ratio + z.1.I.k + z.1.I.p) fun z => (z.1.I.numbers, z.1.B, z.2)
  have input : Poly Γ fun z : InstAsk × Coined => (z.1.I.numbers, z.1.B, z.2) := Poly.given.snd (Γ := Γ)
  have hB := input.snd.fst
  have hC := input.snd.snd
  have given := (lweCtx_told (·.1.num) hB.un_dim input.fst).par (poly_failure hB.un_dim 9 4) fun z =>
    failure_mem z.1.num.two_le (by norm_num)
  have caller := caller_scalesOn hB (·.1.num.two_le) (·.1.basis)
  have attempts := (given.step (·.1.num.le_k)).shortWith (run := fun x => (circuitSolver R).handing write x.1.1.2) c
    fun le noted hω => noted.circuitSolver R (written noted hω (hC.weaken.weaken.le le))
  obtain ⟨fast, laws⟩ := caller.withAsk (Γ := Γ) given
    (s := fun z => Job.shortWith ((circuitSolver R).handing write z.2) c) attempts fun z =>
      asks_shortWith z.1.num z.1.wide fun _ _ => .step_bind (asks_attempts (.coined fun _ => .ask rfl))
  obtain ⟨s, closed⟩ := exists_drawsUntold ((Fast.of_brisk fast (P := fun _ _ => True) ⟨.un_const 8, .bool⟩).coin_via
    (s := fun z : InstAsk × Coined => z.2.test) (Coined.brisk_test hC.weaken .var))
    (of_input fun h => Lwe.poly_bound h.fst)
  refine ⟨s, fun hR => ⟨rfl, _, inferInstance, _, write, Picks.allowed_bits, plays_circuitSolver R, decodes,
    fun n I B C h hq hB => ?_⟩⟩
  let z : InstAsk × Coined := (⟨n, I, B, h, hq, hB⟩, C)
  obtain ⟨executes, returns⟩ := closed z
  refine ⟨fun κ input given => (executes κ input given).mono fun l y _ run out => ⟨y, Behavior.to_loose ?_, out⟩,
    fun hT => returns _ fun μ below => likely_of_pr_le ?_⟩
  · beta_reduce
    rw [Alg.inl, shown_subst, Alg.via, shown_subst] at run ⊢
    exact Par.shown_classical (starts_subst (starts_subst (Display.starts_ask ..))) run
  · obtain ⟨O, answers, le⟩ := laws z (C.orc List.head?)
    have ok := h.ok (failure_mem (c := 9) (k := 4) h.two_le (by norm_num))
    replace below := Plugs.below (L := (C.orc List.head?).spec)
      ⟨fair_coin, fun y _ => .of_dist (C.dist_test y) rfl⟩ below
    have wrong := (le _).trans (prob_solving h hq hB hc hT
      (fun x hx => solves_circuitSolver hR decodes lawful (ok.step hx) C) answers)
    exact (below.pr_le (by positivity) wrong).trans (by linarith [pow_pos (inv_pos.2 (two_pos (α := ℝ))) n])

end QL.P02
