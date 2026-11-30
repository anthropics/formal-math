/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Close.Party.Next
public import QL.P04.End.Text
public import QL.Close.Words.Long
public import QL.Given.Interp.Course
import QL.Lattice.Smoothing.Smooth
import QL.Algo.Lattice.Basis.Solve
import QL.Prob.Uniform.Coins
import QL.Close.Short.ToPoly
import QL.Prob.Test.Planted
import QL.P04.Prelim.Lattice
import QL.Prob.Test.Solvers
public import QL.Run.Texts.Compose
public import QL.Close.Words.Shapes
import QL.Algo.Lattice.Basis.Poly
import QL.Lattice.Filtration.Polygon
import QL.Data.Real.Fun
import QL.P04.Prelim.Reverse

/-! # Paper 4: the main theorems on the trusted machine

Not vacuous: `QL/P04/Witness.lean`. (Large rank) forces `n ≥ 2^35` (`Par.Ok.pow_le_n`); where it fails, the programs of
Theorems 1.2 and 1.3, Remark 7.16 and Corollary 8.4 only run the algorithm of Lemma 2.5, as in the printed proofs. -/

public section

namespace QL.P04

open Real Common End End.Numbers Euclid
open scoped ENNReal NNReal

namespace End

/-! ## Texts that decide -/

section
variable {S : Interface} {L : Laws S} {I : Type}

theorem accepts_map_some (A : I → PMF Bool) (ν : PMF I) :
    RandomFunction.accepts (fun x => (A x).map some) ν = Cryptography.acceptProbability (ν.bind A) := by
  rw [RandomFunction.accepts, ← PMF.map_bind, PMF.pr_map, Cryptography.acceptProbability]
  congr 1 with b
  simp

/-- A text errs no more often if its oracle is carried out by texts `s y` with the laws of the answers. -/
theorem prob_via_le [HasCoins S] {t : Alg (Ask I fun _ => Bool) Bool} {s : I → Alg S (Option Bool)}
    {𝒪 : RandomFunction I fun _ => Bool} (fair : Fair L) (law : ∀ y, (s y).Dist L (𝒪 y)) (b : Bool) :
    ((t.via (fun _ => 8) s).bind fun b => .pure (some b)).prob L (· ≠ some b) ≤
      t.prob (askLaws (fun _ => 8) 𝒪.spec) (· ≠ b) := by
  have plugs : Plugs (fun _ => 8) t s L 𝒪.spec := ⟨fair, fun y _ => .of_dist (law y) rfl⟩
  simpa using plugs.prob_le (· ≠ b)

theorem GapAnswered.mono {n : ℕ} {γ γ' : ℝ} {y : RatMatrix n n × ℚ} {μ} (h : GapAnswered γ y μ) (le : γ ≤ γ')
    (pos : 0 < y.2) : GapAnswered γ' y μ :=
  h.imp_right fun no far => no ((mul_le_mul_of_nonneg_right le (mod_cast pos.le)).trans_lt far)

/-- A text that errs with probability at most `1/3` solves GapSVP. -/
theorem gapAnswered {t : Alg S (Option Bool)} {n : ℕ} {γ : ℝ} {y : RatMatrix n n × ℚ} {μ}
    (yes : successiveMinimum (latticeOf y.1) 1 ≤ y.2 → t.prob L (· ≠ some true) ≤ .ofReal (1 - 2 / 3))
    (no : γ * y.2 < successiveMinimum (latticeOf y.1) 1 → t.prob L (· ≠ some false) ≤ .ofReal (1 - 2 / 3))
    (hμ : Alg.Below t L μ) : GapAnswered γ y μ :=
  ⟨fun near => hμ.le_pr (by norm_num) (yes near), fun far => hμ.le_pr (by norm_num) (no far)⟩

private theorem le_pr_some {t : Alg S Bool} {μ b} {r : ℝ} (hμ : Alg.Below (t.bind fun b => .pure (some b)) L μ)
    (hr : r ≤ 1) (errs : t.prob L (· ≠ b) ≤ .ofReal (1 - r)) : r ≤ μ.prob {o | o = some b} :=
  hμ.le_pr hr (by simpa using errs)

end

/-! ## From texts to programs -/

/-- An input of GapSVP: a rank, a basis and a positive number. -/
structure Gap : Type where
  n : ℕ
  y : RatMatrix n n × ℚ
  basis : HasIndependentColumns y.1
  pos : 0 < y.2

namespace Gap

/-- The program is given the basis and the number. -/
abbrev ctx : Ctx := told (ι := Gap) (fun _ => 0) (·.y)

theorem poly_input : Poly ctx (·.y) := poly_told.2

theorem polyU_rank : PolyU ctx (·.n) := poly_input.fst.enum_of_matrix.un

end Gap

section
variable {κ : Type} {x : κ → Numbers} {u : κ → ℕ}

/-- The numbers, a basis and a positive number. -/
private structure Posed (x : κ → Numbers) : Type where
  key : κ
  B : RatMatrix (x key).n (x key).n
  d : ℚ
  basis : HasIndependentColumns B
  pos : 0 < d

private abbrev ctx (x : κ → Numbers) (u : κ → ℕ) : Ctx :=
  untoldCtx (ι := Posed x) (fun i => u i.key) fun i => ((x i.key).data, i.B, i.d)

private theorem poly_ctx : PBd (ctx x u) (fun i => u i.key) ∧ Poly (ctx x u) (fun i => (x i.key).data) ∧
    Poly (ctx x u) (·.B) ∧ Poly (ctx x u) (·.d) :=
  have input : Poly (ctx x u) fun i => ((x i.key).data, i.B, i.d) := poly_untold
  ⟨pbd_untold, input.fst, input.snd.fst, input.snd.snd⟩

private theorem leafCount_indices_le (m : ℕ) : leafCount (Enumeration.list : List (Fin m)) ≤ m * (2 * m + 1) + 1 :=
  leafCount_finRange_le_mul fun j => leafCount_nat_le_of_lt (j.2.trans m.lt_two_pow_self)

private theorem leafCount_samples_le {q m N : ℕ} [NeZero q] (y : Samples (ZMod q) (ZMod q) m N) :
    leafCount y ≤ 32 * (m + N + q.size + 2) ^ 3 := by
  have entry (z : ZMod q) : leafCount z ≤ 6 * q.size + 5 := by
    have := leafCount_zmod_le z
    have := leafCount_nat_le q
    omega
  have matrix := leafCount_matrix_le_of_le (A := y.1) fun _ _ => entry _
  have vector := leafCount_fun_le y.2 fun _ => entry _
  have rows := leafCount_indices_le m
  have columns := Nat.mul_le_mul_left m (leafCount_indices_le N)
  simp only [Enumeration.card_fin] at matrix vector
  calc leafCount y.1 + leafCount y.2
      ≤ 2 * (m * (2 * m + 1) + 1) + m * (N * (2 * N + 1) + 1) + (m * N + m) * (6 * q.size + 5) := by linarith
    _ ≤ _ := by
      ring_nf
      omega

/-- Every query fits into `x.words` words. -/
theorem Numbers.fits_words (x : Numbers) (y : x.Asked) : 2 * leafCount y ≤ 64 * x.words := by
  have := leafCount_samples_le y
  unfold words
  omega

/-- The number of words is computed from the numbers. -/
theorem Numbers.poly_words {Γ : Ctx} {x : Γ.ι → Numbers} (hx : Poly Γ fun i => (x i).data) :
    Poly Γ fun i => (x i).words :=
  have ⟨rank, modulus, levels, samples, _⟩ := poly_of_data hx
  Poly.nat_pow (n := fun _ => 3)
    (((samples.nat_add (levels.nat_mul rank)).nat_add modulus.nat_size).nat_add (.const 2)) (.un_const 3)

/-- Given the numbers, a basis and a positive number, `P` carries out the text `t` in time polynomial in `v`. -/
private def Numbers.Carried (x : Numbers) (P : BitwiseOracleProgram) (v : ℝ)
    (t : RatMatrix x.n x.n → ℚ → Alg x.Sig Bool) : Prop :=
  ∀ ⦃B d⦄, HasIndependentColumns B → 0 < d → P.Carries v (x.data, B, d) x.words (fun _ => 8) (t B d)

private theorem exists_carried {t : ∀ k, RatMatrix (x k).n (x k).n → ℚ → Alg (x k).Sig Bool}
    (ht : Brisk (ctx x u) (fun _ => askAns fun _ => 8) fun i => t i.key i.B i.d) :
    ∃ᵈ s : Tape.Source × ℕ, ∀ k (v : ℝ), 1 ≤ v → u k ≤ v + 1 → (x k).Carried (asker s) v (t k) := by
  have word k : 64 ≤ 64 * (x k).words := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  have words : Poly (ctx x u) fun i => (x i.key).words := Numbers.poly_words poly_ctx.2.1
  let Γ := Tape.shown (fun i : Posed x => ((x i.key).data, i.B, i.d)) fun i =>
    u i.key + leafCount ((x i.key).data, i.B, i.d) + (x i.key).words
  have le : Γ.Le (ctx x u) fun i => i := .of_sz .inp (PBd.sz.of_le fun _ => Nat.le_add_right ..)
  have unary : PolyU Γ fun i => (x i.key).words := .of_bd (words.le le) (PBd.sz.of_le fun _ => Nat.le_add_left ..)
  obtain ⟨s, hs⟩ := (Fast.of_brisk (P := fun _ _ => True) ht ⟨.un_const 8, .bool⟩).exists_asker unary
    fun i => ⟨fun y _ => (x i.key).fits_words y, fun _ _ => le_trans (by decide) (word i.key),
      fun b _ => ((by decide : ∀ b : Bool, bitSize b < 64) b).trans_le (word i.key)⟩
  exact ⟨s, fun k v one near B d hB hd => hs ⟨k, B, d, hB, hd⟩ v one near⟩

private theorem Numbers.Carried.follows {x : Numbers} {P v t} (carried : x.Carried P v t) : x.Follows P t :=
  fun _ _ hB hd => (carried hB hd).executes

private theorem Numbers.Carried.decides {x : Numbers} {P u t yes no} {r₁ r₂ : ℝ} (carried : x.Carried P u t)
    (accepts : ∀ (𝒪 : x.Test) {B} {d : ℚ}, HasIndependentColumns B → 0 < d → yes (latticeOf B) d →
      (t B d).prob (askLaws (fun _ => 8) 𝒪.spec) (· ≠ true) ≤ .ofReal (1 - r₁))
    (rejects : ∀ {𝒪 : x.Test} {B} {d : ℚ}, HasIndependentColumns B → 0 < d → no (latticeOf B) d → x.Good 𝒪 →
      (t B d).prob (askLaws (fun _ => 8) 𝒪.spec) (· ≠ false) ≤ .ofReal (1 - r₂))
    (h₁ : r₁ ≤ 1 := by norm_num) (h₂ : r₂ ≤ 1 := by norm_num) : x.Decides P u yes no r₁ r₂ :=
  fun 𝒪 _ _ hB hd => (carried hB hd).runs _ _ fun _ hμ => ⟨fun near => le_pr_some hμ h₁ (accepts 𝒪 hB hd near),
    fun far good => le_pr_some hμ h₂ (rejects hB hd far good)⟩

/-- If the output of the text has the law of the output of the algorithm `t'`, the program stands in place of `t'`. -/
private theorem Numbers.Carried.inPlaceOf {x : Numbers} {P u t B} {d : ℚ} {𝒪 : x.Test} {S} {t' : Alg S Bool}
    {allowed N} (carried : x.Carried P u t) (hB : HasIndependentColumns B) (hd : 0 < d)
    (law : ∃ K, AnsweredAs t' K allowed ∧ AtMost t' (.fresh K) N ∧
      ∃ μ, (t B d).Dist (askLaws (fun _ => 8) 𝒪.spec) μ ∧ ∀ A, t'.chance (.fresh K) A = μ.prob A) :
    x.InPlaceOf P u B d 𝒪 t' allowed N := by
  obtain ⟨K, answered, few, ν, hν, same⟩ := law
  refine ⟨K, answered, few, (carried hB hd).runs _ _ fun μ possible b => ?_⟩
  rw [possible.eq_of_dist (hν.map some), same, PMF.pr_map]
  congr 1 with b'
  simp

section
variable {x : Numbers} {h : x.Basic} {P : BitwiseOracleProgram} {u : ℝ} {t : RatMatrix x.n x.n → ℚ → Alg x.Sig Bool}
  {lg : ℕ} {b : Bool} {C T₀ : ℝ}

/-- A program whose text has the law of the first machine stands in place of Algorithm 6.2. -/
private theorem Numbers.Carried.inPlaceOfFine (carried : x.Carried P u t) (ok : (x.par h lg b).Ok)
    (kind : (x.par h lg b).Fine)
    (same : ∀ {B d L μ}, (fineHat (x.par h lg b) x.a B.transpose d (x.bits B d)).Dist L μ → (t B d).Dist L μ) :
    x.InPlaceOfFine h P u lg b := fun _ _ hB hd =>
  have ⟨pick, law⟩ := fineHat_inPlace (posed hB hd ok) kind
  ⟨_, pick, ratChoices_fine, fun 𝒪 =>
    have ⟨K, answered, few, μ, dist, equal⟩ := law 𝒪
    carried.inPlaceOf hB hd ⟨K, answered, few, μ, same dist, equal⟩⟩

/-- The same for the second machine and Algorithm 7.14. -/
private theorem Numbers.Carried.inPlaceOfCoarse (carried : x.Carried P u t) (ok : (x.par h lg b).Ok)
    (kind : (x.par h lg b).Coarse)
    (same : ∀ {B d L μ}, (coarseHat (x.par h lg b) x.a B.transpose d (x.bits B d)).Dist L μ → (t B d).Dist L μ) :
    x.InPlaceOfCoarse h P u lg b := fun _ _ hB hd =>
  have ⟨pick, third, law⟩ := coarseHat_inPlace (posed hB hd ok) kind
  ⟨_, pick, third, ratChoices_coarse, fun 𝒪 =>
    have ⟨K, answered, few, μ, dist, equal⟩ := law 𝒪
    carried.inPlaceOf hB hd ⟨K, answered, few, μ, same dist, equal⟩⟩

/-- A program whose text errs no more often than the first machine satisfies (a) and (b) of Theorem 6.3. -/
private theorem Numbers.Carried.decidesFine (carried : x.Carried P u t) (ok : (x.par h lg b).Ok)
    (kind : (x.par h lg b).Fine)
    (errs : ∀ {B d L A}, (t B d).prob L A ≤ (fineHat (x.par h lg b) x.a B.transpose d (x.bits B d)).prob L A) :
    x.Decides P u (fun L d => minNormalizedDet L ≤ d) (fun L d => (x.par h lg b).γ * d < minNormalizedDet L) 0.9
      0.9 := by
  have machine (𝒪 : x.Test) {B d} hB hd := implementation_fine.1 𝒪 (posed (B := B) (d := d) hB hd ok) kind
  refine carried.decides (fun 𝒪 _ _ hB hd near => errs.trans ?_) fun hB hd far g => errs.trans ?_
  · exact ((machine 𝒪 hB hd).1 near).trans_eq tenth_eq
  · exact ((machine _ hB hd).2 far (good g)).trans_eq tenth_eq

/-- The same for the second machine, Theorem 7.15 and Remark 7.17. -/
private theorem Numbers.Carried.decidesCoarse (carried : x.Carried P u t) (ok : (x.par h lg b).Ok)
    (kind : (x.par h lg b).Coarse)
    (errs : ∀ {B d L A}, (t B d).prob L A ≤ (coarseHat (x.par h lg b) x.a B.transpose d (x.bits B d)).prob L A) :
    x.Decides P u (fun L d => successiveMinimum L 1 ≤ d) (fun L d => (x.par h lg b).γ * d < minNormalizedDet L) 0.9
      0.8 ∧
    (BostMultiplicativity → x.Decides P u (fun L d => minNormalizedDet L ≤ d)
      (fun L d => (x.par h lg b).γ * d < minNormalizedDet L) 0.9 0.8) := by
  have machine (𝒪 : x.Test) {B d} hB hd := implementation_coarse.1 𝒪 (posed (B := B) (d := d) hB hd ok) kind
  refine ⟨carried.decides (fun 𝒪 _ _ hB hd near => errs.trans ?_) fun hB hd far g => errs.trans ?_,
    fun BQ => carried.decides (fun 𝒪 _ _ hB hd near => errs.trans ?_) fun hB hd far g => errs.trans ?_⟩
  · exact ((machine 𝒪 hB hd).1 near).trans_eq tenth_eq
  · exact ((machine _ hB hd).2 far (good g)).trans_eq fifth_eq
  · exact (coarseHat_dense (posed hB hd ok) BQ kind near).trans_eq tenth_eq
  · exact ((machine _ hB hd).2 far (good g)).trans_eq fifth_eq

private theorem prob_whether_le {S : Interface} {L : Laws S} {line} {c : Prop} {t t' : Alg S Bool} {A} (H : c) :
    (Alg.whether line c t t').prob L A ≤ t.prob L A := by
  classical
  unfold Alg.whether
  rw [decide_eq_true H]
  exact le_rfl

private theorem dist_whether {S : Interface} {L : Laws S} {line} {c : Prop} {t t' : Alg S Bool} {μ} (H : c)
    (dist : t.Dist L μ) : (Alg.whether line c t t').Dist L μ := by
  classical
  unfold Alg.whether
  rw [decide_eq_true H]
  exact dist

private theorem Numbers.Carried.byFine (carried : x.Carried P u (easyText b x h))
    (factor : (x.fine h b).γ ≤ C * x.factor T₀) : x.ByFine h P u C T₀ b := by
  intro lg _ kind rank
  obtain rfl : lg = 22 * x.k * (x.par h 0).lgM := kind
  exact ⟨factor, carried.decidesFine (ok_fine rank) fine_fine (prob_whether_le rank),
    carried.inPlaceOfFine (ok_fine rank) fine_fine (dist_whether rank)⟩

private theorem Numbers.Carried.byCoarse (carried : x.Carried P u (mainText b x h))
    (factor : √x.n * (x.coarse h b).γ ≤ C * √x.n * x.factor T₀) : x.ByCoarse h P u C T₀ b := by
  intro lg _ kind rank
  obtain rfl : lg = 20 * (x.par h 0).lgM + 2 * x.k * (x.par h 0).lgW := kind
  have ⟨decides, dense⟩ := carried.decidesCoarse (ok_coarse rank) coarse_coarse (prob_whether_le rank)
  exact ⟨factor, decides, dense, carried.inPlaceOfCoarse (ok_coarse rank) coarse_coarse (dist_whether rank)⟩

end

/-- Numbers in `K` and a natural number that is at least `bound`. -/
private structure Request (K : Numbers → Prop) (bound : Numbers → ℝ) : Type where
  x : Numbers
  u : ℕ
  basic : x.Basic
  mem : K x
  le : bound x ≤ u

/-- A program for a text that decides. -/
private theorem Decider.exists_program {t : Texts} {K bound yes no} (H : Decider t K bound yes no)
    (one : ∀ x : Numbers, x.Basic → 1 ≤ bound x) : ∃ᵈ s : Tape.Source × ℕ, ∀ (x : Numbers) (h : x.Basic), K x →
      x.Decides (asker s) (bound x) (yes x) (no x) (2 / 3) (2 / 3) ∧ x.Carried (asker s) (bound x) (t x h) := by
  obtain ⟨hu, hx, hB, hd⟩ := poly_ctx (x := Request.x (K := K) (bound := bound)) (u := Request.u)
  obtain ⟨s, hs⟩ := exists_carried (t := fun p : Request K bound => t p.x p.basic)
    (H.time (Γ := ctx Request.x Request.u) (·.key.basic) (·.key.mem) hu (·.key.le) hx hB hd (·.basis) (·.pos))
  refine ⟨s, fun x h hK => ?_⟩
  have carried : x.Carried (asker s) (bound x) (t x h) := hs ⟨x, _, h, hK, Nat.le_ceil _⟩ _ (one x h)
    (Nat.ceil_lt_add_one (zero_le_one.trans (one x h))).le
  exact ⟨carried.decides (H.accepts h hK) (H.rejects h hK), carried⟩

private abbrev toldCtx (x : κ → Numbers) (u : κ → ℕ) : Ctx :=
  told (ι := Posed x) (fun i => u i.key) fun i => ((x i.key).data, i.B, i.d)

private theorem exists_told {t : ∀ k, RatMatrix (x k).n (x k).n → ℚ → Alg (x k).Sig Bool}
    (ht : Brisk (toldCtx x u) (fun _ => askAns fun _ => 8) fun i => t i.key i.B i.d) :
    ∃ᵈ s : Made, ∀ k ⦃B d⦄, HasIndependentColumns B → 0 < d →
      Carries s.oalg (u k) ((x k).data, B, d) (fun _ => 8) ((t k B d).bind fun b => .pure (some b)) :=
  have ⟨s, hs⟩ := (Fast.of_brisk (P := fun _ _ => True)
    (ht.bind (k := fun _ b => .pure (some b)) (.pure Poly.var.some)) ⟨.un_const 8, .bool⟩).exists_oalg
  ⟨s, fun k B d hB hd => hs ⟨k, B, d, hB, hd⟩⟩

/-- A program for a text that decides, told a number `u` that is at least `bound`. -/
private theorem Decider.exists_told {t : Texts} {K bound yes no} (H : Decider t K bound yes no) (u : Numbers → ℕ)
    (le : ∀ x : Numbers, x.Basic → bound x ≤ u x) :
    ∃ᵈ s : Made, ∀ (x : Numbers) (h : x.Basic), K x → x.DecidesTold s.oalg (u x) (yes x) (no x) ∧
      ∀ B d, HasIndependentColumns B → 0 < d → x.ExecutesTold s.oalg (u x) B d (t x h B d) := by
  obtain ⟨hu, input⟩ := poly_told (u := fun i : Posed (Request.x (K := K) (bound := bound)) => i.key.u)
    (x := fun i => (i.key.x.data, i.B, i.d))
  obtain ⟨s, hs⟩ := End.exists_told (t := fun p : Request K bound => t p.x p.basic)
    (H.time (Γ := toldCtx Request.x Request.u) (·.key.basic) (·.key.mem) hu.bd (·.key.le) input.fst input.snd.fst
      input.snd.snd (·.basis) (·.pos))
  exact ⟨s, fun x h hK => ⟨fun B d hB hd 𝒪 good => (hs ⟨x, u x, h, hK, le x h⟩ hB hd).law fun _ hμ =>
    ⟨fun near => le_pr_some hμ (by norm_num) (H.accepts h hK 𝒪 hB hd near),
      fun far => le_pr_some hμ (by norm_num) (H.rejects h hK hB hd far good)⟩,
    fun _ _ hB hd => (hs ⟨x, u x, h, hK, le x h⟩ hB hd).executes⟩⟩

end

/-! ## Calls of a given probabilistic algorithm -/

section
variable {I : ℕ → Type} [∀ n, Enc (I n)] {A : ∀ n, I n → PMF Bool} {V t r}
  (hA : Cryptography.PPTBy V t r (ι := Σ n, I n) (fun p => (unary p.1, p.2)) fun p => A p.1 p.2)

open Classical in
private theorem decide_maps {α : Type} [Enc α] {x : α} {b : Bool} (h : Maps V t x b) :
    decide (Maps V t x true) = b := by
  cases b
  · exact decide_eq_false fun h' => nomatch (h _ _ (gives_wordsOf x)).2.unique (h' _ _ (gives_wordsOf x)).2
  · exact decide_eq_true h

include hA

/-- The answer of a call has the law of the output of the given algorithm. -/
theorem dist_callText (n states v) : (callText V t r n states v).Dist .fair ((A n v).map some) := by
  obtain ⟨f, runs, law⟩ := hA
  refine Alg.Law.congr (.step_bind ((fair_coin _).bind fun _ _ => .step_bind (.step _))) ?_
  rw [PMF.bind_pure_fun, show A n v = _ from law ⟨n, v⟩, Cryptography.coins_eq_uniform, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun tape => congrArg some (decide_maps (runs.2 ⟨⟨n, v⟩, _, List.length_ofFn⟩)))

theorem tabulates_course {α : Type} [Enc α] : Tabulates V (course V (α := α)) := hA.elim fun _ h => h.1.1.tabulates

omit hA in
open Classical in
/-- One run of the given program gives the states and the bit. -/
private theorem brisk_run {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {y : ∀ i, α i} {b : Γ.ι → Bool}
    (time : PolyTime V t) (hy : Poly Γ y) (maps : ∀ i, Maps V t (y i) (b i)) :
    Brisk Γ (S := fun _ => coinSig) (fun _ => ⊤) fun i => (Alg.step [1, 4, 3] (course V (y i))).bind fun _ =>
      .step [1, 4, 2] (some (decide (Maps V t (y i) true))) := by
  refine .step_share (time.poly_course hy) fun states => ?_
  exact (Feas.step _ (time.of_course (fun p : (Γ.ext _ _).ι => maps p.1) hy.weaken states).some).congr
    fun p => by rw [decide_maps (maps p.1)]

private theorem brisk_callText {Γ : Ctx} {n : Γ.ι → ℕ} {v : ∀ i, I (n i)} (hn : PolyU Γ n) (hv : Poly Γ v) :
    Brisk Γ (fun _ => ⊤) fun i => callText V t r (n i) (course V) (v i) :=
  have ⟨_, runs, _⟩ := hA
  .step_share (hn.un_units.mk hv) fun input => .bind (.coin (polyU_polyIn input r))
    (brisk_run runs.1 (input.weaken.mk Poly.var.ofFn_fun) fun p => runs.2 ⟨⟨_, _⟩, .ofFn p.2.1, List.length_ofFn⟩)

/-- The given algorithm is run in place of the oracle: time. -/
theorem brisk_called {Γ : Ctx} {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {n : Γ.ι → ℕ} (hn : PolyU Γ n)
    {s : ∀ i, Alg (Ask (I (n i)) fun _ => Bool) (Option (γ i))} (hs : Fast Γ (fun _ _ => 8) s) :
    Brisk Γ (fun _ => ⊤) fun i => (s i).via (fun _ => 8) (callText V t r (n i) (course V)) := by
  poly [Fast.coin_via, brisk_callText]

/-- The given algorithm is run in place of the oracle: law. -/
theorem below_called {γ : Type} {n states} {s : Alg (Ask (I n) fun _ => Bool) γ} {μ}
    (h : Alg.Below (s.via (fun _ => 8) (callText V t r n states)) .fair μ) :
    Alg.Below s (askLaws (fun _ => 8) (RandomFunction.spec fun v => (A n v).map some)) μ :=
  have plug : Plugs (fun _ => 8) s (callText V t r n states) .fair (RandomFunction.spec fun v => (A n v).map some) :=
    ⟨fair_coin, fun v _ => .of_dist (dist_callText hA n states v) rfl⟩
  plug.below h

end

/-! ## Non-vacuity -/

/-- PAPER. Witness: the hypotheses on the numbers in P04 Theorem 1.2 and Theorem 1.3 can be satisfied for `c = 1`, the
least value, with `k = 1` and a rank `n` at which the time `n^j` is below `2^n`. With an oracle that has the advantage,
for `c = 3`: `End.Numbers.exists_witness`. -/
theorem Numbers.exists_basic (j : ℕ) :
    ∃ x : Numbers, x.Basic ∧ x.Bounded (1 : ℕ) ∧ x.k = 1 ∧ x.n ^ j < 2 ^ x.n := by
  obtain ⟨n, pow_le, hn⟩ : ∃ n, n ^ (j + 1) ≤ 2 ^ n ∧ 3 ≤ n :=
    ⟨max 36 _, pow_le_two_pow (le_max_left ..) (le_max_right ..), le_max_of_le_left (by norm_num)⟩
  let x : Numbers := ⟨n, 2 ^ n, 1, 1, 1, 1 / 4, Nat.le_self_pow (by omega) 2⟩
  have rate : x.α = 1 / 2 := by rw [α, sqrt_eq_iff_mul_self_eq] <;> norm_num [x]
  have modulus : (2 : ℝ) ^ (n / 2 : ℝ) ≤ 1 / 2 * (2 ^ n : ℕ) :=
    modulus_of_inv_le one_half_pos ((one_div_one_div 2).trans_le (self_le_rpow_of_one_le one_le_two (by num)))
  refine ⟨x, ⟨hn, le_rfl, le_rfl, le_rfl, ?_, ?_, rate ▸ modulus⟩, ?_, rfl, ?_⟩
  · norm_num [rate]
  · norm_num [rate]
  · norm_num [Bounded, rate, x]
    exact ⟨by omega, by num⟩
  · exact (Nat.pow_lt_pow_right (show 1 < n by omega) j.lt_succ_self).trans_le pow_le

end End

/-! ## Lemma 2.5, Proposition A.1, Theorems 1.2 and 1.3 -/

/-- P04 Lemma 2.5, on the machine. Nothing is assumed. -/
theorem lem_short : ∃ᵈ (s : Tape.Source) (c : ℕ), LemShort s.det c := by
  let ι := Σ n : {n : ℕ // 1 ≤ n}, {B : RatMatrix n n // HasIndependentColumns B}
  obtain ⟨s, c, run⟩ := Feas.exists_expTime
    (lem_short_text.2 (Poly.untold (n := fun i : ι => i.1.1) (x := fun i => i.2.1)) (·.2.2) .untold)
  refine ⟨s, c, fun n hn B hB => ?_⟩
  obtain ⟨executes, time⟩ := run ⟨⟨n, hn⟩, B, hB⟩
  exact ⟨time c le_rfl _ (lem_short_text.1 hn hB).1, executes⟩

/-- Numbers for which (Large rank) holds, with the parameters `par`. -/
private structure Ranked (par : ∀ x : Numbers, x.Basic → Par) : Type where
  x : Numbers
  basic : x.Basic
  rank : (par x basic).LargeRank

private theorem one_le_budget (P : Par) : (1 : ℝ) ≤ P.ms + 2 ^ P.lg :=
  le_add_of_nonneg_of_le P.ms.cast_nonneg (one_le_pow₀ one_le_two)

/-- P04 Proposition A.1 on the machine, for Theorem 6.3. Nothing is assumed. Not vacuous: `End.Numbers.exists_witness`,
`End.exists_no`, `RandomFunction.exists_obeys`; (Large rank) forces `n ≥ 2^35`. -/
theorem implements_fine : ∃ᵈ s : Tape.Source × ℕ, ImplementsFine (asker s) := by
  let u (p : Ranked (·.fine ·)) := (p.x.fine p.basic).ms + 2 ^ (p.x.fine p.basic).lg
  obtain ⟨hu, hx, hB, hd⟩ := poly_ctx (x := Ranked.x) (u := u)
  obtain ⟨w, prepared, down, told⟩ := told_fine (Γ := ctx Ranked.x u) (h := (·.key.basic)) hx hB false
    (hu.of_le fun _ => max_le_add_of_nonneg zero_le zero_le)
  obtain ⟨s, hs⟩ := exists_carried (u := u)
    (t := fun (p : Ranked _) B d => fineHat (p.x.fine p.basic) p.x.a B.transpose d (p.x.bits B d))
    (.le (brisk_fineHat told (hB.le down) (hd.le down) (·.basis) (·.pos)
      (fun i => ok_fine i.key.rank) fun _ => fine_fine) prepared)
  refine ⟨s, fun x h lg hF rank => ?_⟩
  obtain rfl : lg = 22 * x.k * (x.par h 0).lgM := hF
  have carried := hs ⟨x, h, rank⟩ _ (one_le_budget (x.fine h)) (by simp [u])
  exact ⟨carried.decidesFine (ok_fine rank) fine_fine le_rfl, carried.follows,
    fun _ _ hB hd => fineCount (posed hB hd (ok_fine rank)) fine_fine,
    carried.inPlaceOfFine (ok_fine rank) fine_fine id⟩

/-- P04 Proposition A.1 on the machine, for Theorem 7.15, and Remark 7.17 for this machine. Remark 7.17 assumes that
`nd_min` is multiplicative (`BostMultiplicativity`, an open question); nothing else is assumed. Not vacuous: as
`implements_fine`. -/
theorem implements_coarse : ∃ᵈ s : Tape.Source × ℕ, ImplementsCoarse (asker s) ∧ ImplementsDense (asker s) := by
  let u (p : Ranked (·.coarse ·)) := (p.x.coarse p.basic).ms + 2 ^ (p.x.coarse p.basic).lg
  obtain ⟨hu, hx, hB, hd⟩ := poly_ctx (x := Ranked.x) (u := u)
  obtain ⟨w, prepared, down, told⟩ := told_coarse (Γ := ctx Ranked.x u) (h := (·.key.basic)) hx hB false
    (hu.of_le fun _ => max_le_add_of_nonneg zero_le zero_le)
  obtain ⟨s, hs⟩ := exists_carried (u := u)
    (t := fun (p : Ranked _) B d => coarseHat (p.x.coarse p.basic) p.x.a B.transpose d (p.x.bits B d))
    (.le (brisk_coarseHat told (hB.le down) (hd.le down) (·.basis) (·.pos)
      (fun i => ok_coarse i.key.rank) fun _ => coarse_coarse) prepared)
  have carried x h (rank : (x.coarse h).LargeRank) := hs ⟨x, h, rank⟩ _ (one_le_budget (x.coarse h)) (by simp [u])
  have decides x h rank := (carried x h rank).decidesCoarse (ok_coarse rank) coarse_coarse le_rfl
  refine ⟨s, fun x h lg hC rank => ?_, fun BQ x h lg hC rank => ?_⟩ <;>
    obtain rfl : lg = 20 * (x.par h 0).lgM + 2 * x.k * (x.par h 0).lgW := hC
  · exact ⟨(decides x h rank).1, (carried x h rank).follows,
      fun _ _ hB hd => coarseCount (posed hB hd (ok_coarse rank)) coarse_coarse,
      (carried x h rank).inPlaceOfCoarse (ok_coarse rank) coarse_coarse id⟩
  · exact (decides x h rank).2 BQ

/-- P04 Remark 7.16 for Theorem 1.2, on the machine. Nothing is assumed. Not vacuous: as `thm_main`. -/
theorem general_main : ∃ᵈ (s : Tape.Source × ℕ) (C : ℕ), GeneralMain (asker s) C :=
  have ⟨s, hs⟩ := decider_general_main.exists_program fun _ h => one_le_exp (zero_le_one.trans (one_le_lamCoarse h))
  ⟨s, _, fun x h => (hs x h trivial).imp_right fun carried => ⟨carried.follows,
    carried.byCoarse (sqrt_mul_γ_le (by norm_num) (by positivity) (T_general_main h))⟩⟩

/-- P04 Remark 7.16 for Theorem 1.3, on the machine. Nothing is assumed. Not vacuous: as `thm_easy`. -/
theorem general_easy : ∃ᵈ (s : Tape.Source × ℕ) (C : ℕ), GeneralEasy (asker s) C :=
  have ⟨s, hs⟩ := decider_general_easy.exists_program fun _ h => one_le_exp (zero_le_one.trans (one_le_lamFine h))
  ⟨s, _, fun x h => (hs x h trivial).imp_right fun carried => ⟨carried.follows,
    carried.byFine (γ_le (by norm_num) (by positivity) (T_general_easy h))⟩⟩

/-- P04 Theorem 1.2 and Remark 1.5, on the machine. Nothing is assumed. Not vacuous: `End.Numbers.exists_witness`
(`c = 3`), `End.exists_no`, `RandomFunction.exists_obeys`. For `n < 2^35` the program only runs Lemma 2.5
(`Par.Ok.pow_le_n`). `C` is the number in the factor; one number for the factor and the time:
`End.ThmMain.oneNumber`. -/
theorem thm_main (c : ℕ) (b : Bool) :
    ∃ᵈ (s : Tape.Source × ℕ) (C : ℕ), ∀ c' : ℝ, c' ≤ c → ThmMain (asker s) c' C b :=
  have ⟨s, hs⟩ := (decider_main c b).exists_program fun _ h => one_le_mul_of_one_le_of_one_le
    (Nat.one_le_cast.2 h.one_le_n) (one_le_pow₀ (one_le_log (Nat.ofNat_le_cast.2 h.n)))
  ⟨s, _, fun _ le x h H => (hs x h (H.mono h le)).imp_right fun carried => ⟨carried.follows, carried.byCoarse
    (sqrt_mul_γ_le (by unfold cMain; omega) (zero_le_one.trans (one_le_add h _ b)) (T_main (H.mono h le) b))⟩⟩

private theorem one_le_pow_level {x : Numbers} (h : x.Basic) : (1 : ℝ) ≤ x.n ^ x.k :=
  one_le_pow₀ (Nat.one_le_cast.2 h.one_le_n)

private theorem exists_thm_easy (c : ℕ) (b : Bool) :
    ∃ᵈ s : Tape.Source × ℕ, ∀ c' : ℝ, c' ≤ c → ThmEasy (asker s) c' (10 ^ 4 * cEasy c ^ 2 : ℕ) b :=
  have ⟨s, hs⟩ := (decider_easy c b).exists_program fun _ => one_le_pow_level
  ⟨s, fun _ le x h H => (hs x h (H.mono h le)).imp_right fun carried => ⟨carried.follows, carried.byFine
    (γ_le (by unfold cEasy; omega) (zero_le_one.trans (one_le_add h _ b)) (T_easy (H.mono h le) b))⟩⟩

/-- P04 Theorem 1.3 and Remark 1.5, on the machine. Nothing is assumed. Not vacuous, and range: as `thm_main`. One
number for the factor and the time: `End.ThmEasy.oneNumber`. -/
theorem thm_easy (c : ℕ) (b : Bool) :
    ∃ᵈ (s : Tape.Source × ℕ) (C : ℕ), ∀ c' : ℝ, c' ≤ c → ThmEasy (asker s) c' C b :=
  have ⟨s, hs⟩ := exists_thm_easy c b
  ⟨s, _, hs⟩

theorem le_told (n k : ℕ) : n * log n ^ k ≤ (n * Nat.clog 2 n ^ k : ℕ) := by
  obtain rfl | pos := n.eq_zero_or_pos
  · simp
  have : log n ≤ Nat.clog 2 n := by logs [Nat.le_pow_clog one_lt_two n]
  push_cast
  gcongr

/-- The text of `thm_main`, carried out by a program that is told `n ⌈log₂ n⌉^k`; it also decides the problem of the
second reduction. -/
theorem told_main (c : ℕ) : ∃ᵈ (s : Made) (C : ℕ), ToldMain s.oalg c C ∧ ToldSecond s.oalg c C :=
  have ⟨s, hs⟩ := (decider_second c false).exists_told _ fun _ _ => le_told ..
  ⟨s, _, fun x h H => (hs x h H).imp_left fun decides B d hB hd 𝒪 good => (decides B d hB hd 𝒪 good).imp fun _ =>
    And.imp_right fun no far => no (lt_dmin_of_lt_lam hB h.one_le_n (far.trans_le' (le_of_eq (by ring!)))), hs⟩

/-- The text of `thm_easy`, carried out by a program that is told `n^k`. -/
theorem told_easy (c : ℕ) : ∃ᵈ (s : Made) (C : ℕ), ToldEasy s.oalg c C :=
  have ⟨s, hs⟩ := (decider_easy c false).exists_told (fun x => x.n ^ x.k) fun _ _ => by simp
  ⟨s, _, hs⟩

/-- PAPER. P04, after Theorem 1.3: it gives the assertion of Theorem 1.2 with the number `T₀` and the running time of
Theorem 1.3. Nothing is assumed. -/
theorem decidesMin_of_easy [Draw.Reals] [HasApp (2 * π)] {P : BitwiseOracleProgram} {c C : ℝ} (H : ThmEasy P c C)
    (x : Numbers) (h : x.Basic) (hc : x.Bounded c) : x.DecidesMin P (x.n ^ x.k) C (log x.n + √(x.k * log x.n)) := by
  intro 𝒪 B d hB hd
  refine ((H x h hc).1 𝒪 B d hB hd).imp (fun _ ⟨yes, no⟩ =>
    ⟨fun near => yes ((lam_le_dmin hB h.one_le_n).2.trans near), fun far => no ?_⟩) (by positivity) le_rfl
  refine lt_dmin_of_lt_lam hB h.one_le_n (lt_of_eq_of_lt ?_ far)
  rw [lnLead, Bool.cond_false]
  ring

/-! ## Section 8.3: the smoothing parameter -/

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L : Submodule ℤ F}
  {ε γ s d : ℝ} (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
include h h0 hε hε'

/-- The upper bound for `η_ε(L) nd_min(L^*)` in the proof of Corollary 8.4, by Fact 2.3. -/
theorem eta_mul_dmin_dual_le {r : ℕ} (hr : latticeRank L ≤ r) :
    smoothingParameter ε L * minNormalizedDet (Euclid.dual L) ≤ 10 * (log r + 2) + √(log (1 / ε)) := by
  have minNormalizedDet_pos := h.isLat_dual.minNormalizedDet_pos (h.dual_ne_bot h0)
  exact (le_div_iff₀ minNormalizedDet_pos).1 (fact_rm h h0 hr hε hε' (div_mul_cancel₀ _ minNormalizedDet_pos.ne').ge)

/-- The lower bound for `η_ε(L) nd_min(L^*)` in the proof of Corollary 8.4. -/
theorem div_eta_lt_dmin : 2 / (3 * smoothingParameter ε L) < minNormalizedDet (Euclid.dual L) := by
  obtain ⟨U, ⟨le, -⟩, hU0, densest⟩ := h.isLat_dual.exists_nd_eq_dmin (h.dual_ne_bot h0)
  have hU : IsDiscreteLattice U := h.isLat_dual.mono le
  have eta_pos : 0 < smoothingParameter ε L := eta_pos h h0 hε
  have nd_pos : 0 < normalizedDet U := hU.nd_pos
  have one_lt_mass : 1 < gaussianMass (smoothingParameter ε L) (Euclid.dual U : Set F) := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hU.dual_ne_bot hU0)
    have term_le :
        gaussianWeight (smoothingParameter ε L) w ≤
          gaussianMass (smoothingParameter ε L) ((Euclid.dual U : Set F) \ {0}) :=
      gaussianWeight_le_gaussianMass hU.isLat_dual eta_pos Set.sdiff_subset ⟨hw, hw0⟩
    linarith [gaussianMass_diff_zero hU.isLat_dual eta_pos, gaussianWeight_pos (smoothingParameter ε L) w]
  have poisson : (smoothingParameter ε L * normalizedDet U)⁻¹ ^ latticeRank U < (1 + ε) ^ latticeRank U :=
    calc (smoothingParameter ε L * normalizedDet U)⁻¹ ^ latticeRank U <
      gaussianMass (smoothingParameter ε L)⁻¹ (U : Set F) := by
          rw [gaussianMass_eq_dual hU (inv_pos.2 eta_pos), inv_inv, ← hU.nd_pow, ← div_pow, div_eq_mul_inv, ← mul_inv]
          exact lt_mul_of_one_lt_right (by positivity) one_lt_mass
      _ ≤ gaussianMass (smoothingParameter ε L)⁻¹ (Euclid.dual L : Set F) :=
        gaussianMass_mono h.isLat_dual (inv_pos.2 eta_pos) le subset_rfl
      _ ≤ 1 + ε := by linarith [(flatness_le_iff h eta_pos hε).2 le_rfl, flatness_eq_sub_one h eta_pos]
      _ ≤ (1 + ε) ^ latticeRank U := le_self_pow₀ (by linarith) (hU.rk_eq_zero_iff.not.2 hU0)
  have one_lt : 1 < (1 + ε) * (smoothingParameter ε L * normalizedDet U) :=
    (inv_lt_iff_one_lt_mul₀ (by positivity)).1 (lt_of_pow_lt_pow_left₀ _ (by positivity) poisson)
  calc 2 / (3 * smoothingParameter ε L) = 1 / ((1 + 1 / 2) * smoothingParameter ε L) := by field
    _ ≤ 1 / ((1 + ε) * smoothingParameter ε L) := by gcongr
    _ < normalizedDet U := by rwa [div_lt_iff₀' (by positivity), mul_assoc]
    _ = minNormalizedDet (Euclid.dual L) := densest

/-- The first case of Corollary 8.4. -/
private theorem lt_dmin_of_eta_le (hγ : 0 < γ) (hd : d ≤ 2 / (3 * γ * s)) (small : smoothingParameter ε L ≤ s) :
    γ * d < minNormalizedDet (Euclid.dual L) :=
  calc γ * d ≤ γ * (2 / (3 * γ * s)) := by gcongr
    _ = 2 / (3 * s) := by field_simp
    _ ≤ 2 / (3 * smoothingParameter ε L) := by gcongr
    _ < minNormalizedDet (Euclid.dual L) := div_eta_lt_dmin h h0 hε hε'

/-- The second case of Corollary 8.4. -/
private theorem dmin_lt_of_lt_eta (hγ : 0 < γ) (hs : 0 < s) (hd : 1 / (2 * γ * s) ≤ d)
    (large : 2 * γ * (10 * (log (latticeRank L) + 2) + √(log (1 / ε))) * s < smoothingParameter ε L) :
    minNormalizedDet (Euclid.dual L) < d := by
  have minNormalizedDet_pos := h.isLat_dual.minNormalizedDet_pos (h.dual_ne_bot h0)
  have bound_pos : 0 < 10 * (log (latticeRank L) + 2) + √(log (1 / ε)) := by positivity
  calc minNormalizedDet (Euclid.dual L) ≤ (10 * (log (latticeRank L) + 2) + √(log (1 / ε))) /
    smoothingParameter ε L :=
        (le_div_iff₀' (eta_pos h h0 hε)).2 (eta_mul_dmin_dual_le h h0 hε hε' le_rfl)
    _ < (10 * (log (latticeRank L) + 2) + √(log (1 / ε))) /
          (2 * γ * (10 * (log (latticeRank L) + 2) + √(log (1 / ε))) * s) := by gcongr
    _ = 1 / (2 * γ * s) := by field
    _ ≤ d := hd

end

namespace End.Numbers

variable {x : Numbers} {C : ℕ}

/-- The approximation factor `γ` of Theorem 1.3 with the number `C`. -/
private noncomputable def easyFactor (x : Numbers) (C : ℕ) : ℝ := C * x.factor (log x.n + √(x.k * log x.n))

/-- The same to four binary digits. -/
private noncomputable def roughFactor (x : Numbers) (C : ℕ) : ℚ :=
  app (C * (√(x.k * x.n) * (log x.n + √(x.k * log x.n)) * ((log x.n + √(x.k * log x.n)) / √x.a) ^ (1 / x.k : ℝ))) 4

/-- The rational number `d` in the proof of Corollary 8.4. -/
private noncomputable def sppDist (x : Numbers) (C : ℕ) (s : ℚ) : ℚ := 7 / (12 * x.roughFactor C * s)

@[sign] private theorem one_le_easyFactor (h : x.Basic) (hC : 1 ≤ C) : 1 ≤ x.easyFactor C :=
  one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 hC) (one_le_factor h (one_le_add h _))

private theorem sppDist_mem (h : x.Basic) (hC : 1 ≤ C) {s : ℚ} (hs : 0 < s) :
    1 / (2 * x.easyFactor C * s) ≤ x.sppDist C s ∧ x.sppDist C s ≤ 2 / (3 * x.easyFactor C * s) := by
  have one_le : 1 ≤ x.easyFactor C := one_le_easyFactor h hC
  have near : |x.roughFactor C - x.easyFactor C| ≤ 2⁻¹ ^ 4 := app_spec _ 4
  rw [abs_le] at near
  have rough_pos : (0 : ℝ) < x.roughFactor C := by linarith [near.1]
  have s_pos : (0 : ℝ) < s := mod_cast hs
  rw [sppDist]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> nlinarith [near.1, near.2]

private theorem sppDist_pos (h : x.Basic) (hC : 1 ≤ C) {s : ℚ} (hs : 0 < s) : 0 < x.sppDist C s :=
  Rat.cast_pos.1 (lt_of_lt_of_le (by positivity) (sppDist_mem h hC hs).1)

variable {K : Numbers → Prop} {bound : Numbers → ℝ}

private theorem sppText_wins (easy : DeciderDet (easyText false) K bound C fun x => log x.n + √(x.k * log x.n))
    (hC : 1 ≤ C) (h : x.Basic) (hK : K x) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {𝒪 : x.Test} (good : x.Good 𝒪) {B s μ}
    (inst : (GapSPP x.n (2 * x.easyFactor C * (10 * (log x.n + 2) + √(log (1 / ε)))) ε).IsInstance (B, s))
    (hμ : Alg.Below ((sppText x h B (x.sppDist C s)).bind fun b => .pure (some b)) (askLaws (fun _ => 8) 𝒪.spec) μ) :
    2 / 3 ≤ (GapSPP x.n (2 * x.easyFactor C * (10 * (log x.n + 2) + √(log (1 / ε)))) ε).wins (B, s) μ := by
  have one_le : 1 ≤ x.easyFactor C := one_le_easyFactor h hC
  have factor_pos : 0 < x.easyFactor C := zero_lt_one.trans_le one_le
  have ne_bot (hB : HasIndependentColumns B) : latticeOf B ≠ ⊥ := hB.latP_ne_bot h.one_le_n
  have negated (b : Bool) : (sppText x h B (x.sppDist C s)).prob (askLaws (fun _ => 8) 𝒪.spec) (· ≠ b) =
      (easyText false x h (dualOf B) (x.sppDist C s)).prob (askLaws (fun _ => 8) 𝒪.spec) (· ≠ !b) := by
    refine congrArg (Alg.prob _ (easyText false x h (dualOf B) (x.sppDist C s))) (funext fun a => ?_)
    cases a <;> cases b <;> simp
  refine Search.le_wins_promise (total_GapSPP ?_) inst ?_ ?_
  · nlinarith [log_natCast_nonneg x.n, sqrt_nonneg (log (1 / ε))]
  · intro ⟨hB, hs, small⟩
    refine le_pr_some hμ (by norm_num) ((negated true).trans_le ?_)
    refine easy.rejects h hK hB.isBasis_dualOf (sppDist_pos h hC hs) ?_ good
    rw [hB.lat_dualOf]
    exact lt_dmin_of_eta_le (isLat_latP B) (ne_bot hB) hε hε' factor_pos (sppDist_mem h hC hs).2 small
  · intro ⟨hB, hs, large⟩
    refine le_pr_some hμ (by norm_num) ((negated false).trans_le ?_)
    refine easy.accepts h hK 𝒪 hB.isBasis_dualOf (sppDist_pos h hC hs) (le_of_lt ?_)
    rw [hB.lat_dualOf]
    refine dmin_lt_of_lt_eta (isLat_latP B) (ne_bot hB) hε hε' factor_pos (mod_cast hs) (sppDist_mem h hC hs).1 ?_
    rwa [hB.rk_latP]

variable {Γ : Ctx} {x : Γ.ι → Numbers} {B : ∀ i, RatMatrix (x i).n (x i).n} {d : Γ.ι → ℚ} (h : ∀ i, (x i).Basic)
include h

private theorem poly_sppDist (hx : Poly Γ fun i => (x i).data) (hd : Poly Γ d) (C : ℕ) :
    Poly Γ fun i => (x i).sppDist C (d i) := by
  obtain ⟨hn, -, hk, -, -, ha⟩ := poly_of_data hx
  have lead := (PolyA.logNat hn).add ((PolyA.natCast hk).mul (.logNat hn)).sqrt
  have ratio := lead.div ((PolyA.sqrtRat ha).inv (f := fun i => √(x i).a) (fun i =>
    (h i).pos.ne') (PLog.ratCast ha).sqrt)
  have one_le i : 1 ≤ (log (x i).n + √((x i).k * log (x i).n)) / √(x i).a :=
    (one_le_div (h i).pos).2 ((h i).lt.le.trans (one_le_add (h i) _))
  have pos i := zero_lt_one.trans_le (one_le i)
  have log_bounded := PLog.of_one_le ratio fun i => (one_le i).trans (le_abs_self _)
  have power := PolyA.rpow (ratio.log (fun i => (pos i).ne') log_bounded) (PolyA.one.div (.invNat hk)) pos log_bounded
    PBdR.one.div_natCast
  have root := ((PolyA.natCast hk).mul (.natCast hn)).sqrt
  have factor : Poly Γ fun i => (x i).roughFactor C := by poly [roughFactor]
  poly [sppDist]

private theorem brisk_sppText {T₀} (easy : DeciderDet (easyText false) K bound C T₀) {u : Γ.ι → ℕ} (hK : ∀ i, K (x i))
    (hu : PBd Γ u) (le : ∀ i, bound (x i) ≤ u i) (hx : Poly Γ fun i => (x i).data) (hB : Poly Γ B) (hd : Poly Γ d)
    (basis : ∀ i, HasIndependentColumns (B i)) (pos : ∀ i, 0 < d i) :
    Brisk Γ (fun _ => askAns fun _ => 8) fun i => sppText (x i) (h i) (B i) (d i) := by
  refine .step_let (dualOf.poly (.of_isBasis hB basis) hB) (.step_bind hd.weaken (.bind ?_ (by poly)))
  exact easy.time (Γ := Γ.ext _ fun i D => D = dualOf (B i)) (fun p => h p.1) (fun p => hK p.1) hu.weaken
    (fun p => le p.1) hx.weaken .var hd.weaken (fun p => p.2.2 ▸ (basis p.1).isBasis_dualOf) fun p => pos p.1

end End.Numbers

/-- P04 Corollary 8.4; `C` is the number in the factor of Theorem 1.3. Nothing is assumed. Not vacuous: as
`thm_easy`. -/
theorem cor_spp (c : ℕ) : ∃ᵈ (s : Tape.Source × ℕ) (s' : Tape.Source × ℕ) (C : ℕ),
    ∀ c' : ℝ, c' ≤ c → ThmEasy (asker s) c' C ∧ CorSpp (asker s') c' C := by
  obtain ⟨s, hs⟩ := exists_thm_easy c false
  let C := 10 ^ 4 * cEasy c ^ 2
  have hC : 1 ≤ C := Nat.pos_of_ne_zero (by unfold C cEasy; positivity)
  have easy : DeciderDet (easyText false) _ _ C fun x => log x.n + √(x.k * log x.n) := decider_easy c false
  let T := Request (·.Bounded c) fun x => x.n ^ x.k
  obtain ⟨hu, hx, hB, hd⟩ := poly_ctx (κ := T) (x := Request.x) (u := Request.u)
  have dist := poly_sppDist (Γ := ctx (κ := T) Request.x Request.u) (·.key.basic) hx hd C
  have time := brisk_sppText (Γ := ctx (κ := T) Request.x Request.u) (·.key.basic) easy (·.key.mem) hu (·.key.le) hx
    hB dist (·.basis)
    fun i => sppDist_pos i.key.basic hC i.pos
  obtain ⟨s', hs'⟩ := exists_carried (t := fun (p : T) B r => sppText p.x p.basic B (p.x.sppDist C r)) time
  refine ⟨s, s', C, fun c' le => ⟨hs c' le, fun x h bounded => ?_⟩⟩
  have carried : x.Carried (asker s') (x.n ^ x.k) fun B r => sppText x h B (x.sppDist C r) :=
    hs' ⟨x, x.n ^ x.k, h, bounded.mono h le, by simp⟩ _ (one_le_pow_level h) (by simp)
  refine ⟨fun B r hB hr => ⟨(carried hB hr).halts, _, (sppDist_mem h hC hr).1, (sppDist_mem h hC hr).2,
    (carried hB hr).executes⟩, fun ε hε hε' 𝒪 good ⟨B, r⟩ inst => ?_⟩
  obtain ⟨hB, hr, -⟩ | ⟨hB, hr, -⟩ := id inst <;>
    exact (carried hB hr).runs _ _ fun _ => sppText_wins easy hC h (bounded.mono h le) hε hε' good inst

/-- The same text, carried out by a program that is told `n^k`. -/
theorem told_spp (c : ℕ) : ∃ᵈ (s : Made) (C : ℕ), ToldSpp s.oalg c C := by
  let C := 10 ^ 4 * cEasy c ^ 2
  have hC : 1 ≤ C := Nat.pos_of_ne_zero (by unfold C cEasy; positivity)
  have easy : DeciderDet (easyText false) _ _ C fun x => log x.n + √(x.k * log x.n) := decider_easy c false
  let T := Request (·.Bounded c) fun x => x.n ^ x.k
  obtain ⟨hu, input⟩ := poly_told (u := fun i : Posed (κ := T) Request.x => i.key.u)
    (x := fun i => (i.key.x.data, i.B, i.d))
  have dist := poly_sppDist (Γ := toldCtx (κ := T) Request.x Request.u) (·.key.basic) input.fst input.snd.snd C
  obtain ⟨s, hs⟩ := exists_told (t := fun (p : T) B r => sppText p.x p.basic B (p.x.sppDist C r))
    (brisk_sppText (Γ := toldCtx (κ := T) Request.x Request.u) (·.key.basic) easy (·.key.mem) hu.bd (·.key.le)
      input.fst input.snd.fst dist (·.basis) fun i => sppDist_pos i.key.basic hC i.pos)
  refine ⟨s, C, fun x h bounded => ⟨fun ε hε hε' B r hB hr 𝒪 good =>
    (hs ⟨x, x.n ^ x.k, h, bounded, by simp⟩ hB hr).law fun μ hμ => ⟨fun small => ?_, fun large => ?_⟩,
    fun B r hB hr => ⟨_, (sppDist_mem h hC hr).1, (sppDist_mem h hC hr).2,
      (hs ⟨x, x.n ^ x.k, h, bounded, by simp⟩ hB hr).executes⟩⟩⟩
  · refine (sppText_wins easy hC h bounded hε hε' good (.inl ⟨hB, hr, small⟩) hμ).trans (PMF.pr_mono _ ?_)
    rintro _ ⟨b, rfl, answer⟩
    exact congrArg some (answer.1 ⟨hB, hr, small⟩)
  · refine (sppText_wins easy hC h bounded hε hε' good (.inr ⟨hB, hr, large⟩) hμ).trans (PMF.pr_mono _ ?_)
    rintro _ ⟨b, rfl, answer⟩
    exact congrArg some (answer.2 ⟨hB, hr, large⟩)

end QL.P04
