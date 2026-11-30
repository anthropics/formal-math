/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.MM11.Fourier
public import QL.Cited.MM11.Dual
public import QL.Run.Texts.Compose
public import QL.Close.Words.Shapes
import QL.Close.Short.Quick
import QL.Prob.Test.Solvers
import QL.Lattice.Lwe.Basic
import QL.Data.Matrix.Elim
import QL.Data.ZModule.Subgroup
public import QL.Text.Alg.Course.Meets
public import QLStatement.Base.Model.Unreadable

/-! # [MM11] Proposition 3.9, Lemma 3.4 and Proposition 4.10 (ii): the predictor and the inverter -/

public section

namespace QL.MM11

open Common Alg PMF Finset Matrix

section
variable {q n m k p : ℕ} [Fact q.Prime]

/-! ## The bias -/

/-- The real part of `ω_q^j`. -/
@[expose] noncomputable def wave (j : ZMod q) : ℝ := (ZMod.stdAddChar j).re

theorem abs_wave_le (j : ZMod q) : |wave j| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (AddChar.norm_apply ..)

private theorem sum_wave : ∑ j : ZMod q, wave j = 0 := by
  simpa [wave] using congrArg Complex.re (ZMod.sum_stdAddChar q)

/-- Definition 3.3: the law of `-k` for the error `k` of the predictor `P`, for instances and inputs of the joint
law `J`. -/
@[expose] noncomputable def errorLaw (P : Knapsack q k m → (Fin m → ZMod q) → PMF (ZMod q))
    (J : PMF (Knapsack q k m × (Fin m → ZMod q))) : PMF (ZMod q) :=
  J.bind fun z => (uniformLaw _).bind fun r => (P z.1 r).map (· - z.2 ⬝ᵥ r)

theorem tv_errorLaw_le {P P' : Knapsack q k m → (Fin m → ZMod q) → PMF (ZMod q)} {J J'} {ε ε' : ℝ}
    (h : J.totalVariation J' ≤ ε) (h' : ∀ y r, (P y r).totalVariation (P' y r) ≤ ε') :
    (errorLaw P J).totalVariation (errorLaw P' J') ≤ ε + ε' :=
  tv_bind_bind_le h fun _ _ => tv_bind_le_of_forall fun _ _ => (tv_map_le ..).trans (h' ..)

/-! ## Proposition 3.9 -/

/-- Lines 5 to 9 of Algorithm 2. -/
@[expose] noncomputable def guessLaw (c : ZMod q) (o : Option Bool) : PMF (ZMod q) :=
  if o = some true then .pure c else (uniformBelow (q - 1)).map fun u : ℕ => c + 1 + u

/-- The law of Algorithm 2 with the distinguisher `𝒟`, for exact uniform choices. -/
@[expose]
noncomputable def predictLaw (𝒟 : RandomFunction (Knapsack q k m) fun _ => Bool) (y : Knapsack q k m)
    (r : Fin m → ZMod q) :
    PMF (ZMod q) :=
  (uniformLaw _).bind fun c => (uniformLaw _).bind fun g => (𝒟 (y.1 - vecMulVec g r, y.2 - c • g)).bind (guessLaw c)

private theorem map_guessLaw (c v : ZMod q) (o) : (guessLaw c o).map (· - v) = guessLaw (c - v) o := by
  unfold guessLaw
  split_ifs
  · exact pure_map ..
  · simp only [pmf, add_sub_right_comm]

private theorem ex_guessLaw (c : ZMod q) (o) :
    (guessLaw c o).expectation wave = wave c * if o = some true then 1 else -(q - 1 : ℝ)⁻¹ := by
  unfold guessLaw
  split_ifs
  · simp
  have two_le := (Fact.out : q.Prime).two_le
  obtain ⟨l, rfl⟩ : ∃ l, q = l + 2 := ⟨q - 2, by omega⟩
  have all : ∑ u : Fin (l + 2), wave (c + (u.val : ZMod (l + 2))) = 0 := by
    rw [← sum_wave (q := l + 2), ← Equiv.sum_comp (Equiv.addLeft c)]
    exact sum_congr rfl fun u _ => congrArg (fun x => wave (c + x)) (ZMod.natCast_zmod_val (n := l + 2) u)
  rw [Fin.sum_univ_succ] at all
  simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one] at all
  rw [uniformBelow, PMF.map_map, ex_map_eq, ex_uniform_eq_div]
  simp only [add_assoc, add_comm (1 : ZMod (l + 2))]
  have rest : ∑ u : Fin (l + 1), wave (c + ((u.val : ZMod (l + 2)) + 1)) = -wave c := eq_neg_of_add_eq_zero_right all
  refine (congrArg (· / _) rest).trans ?_
  simp only [Fintype.card_fin, Nat.add_succ_sub_one]
  push_cast
  rw [show (l + 2 - 1 : ℝ) = l + 1 by ring]
  ring

variable (𝒟 : RandomFunction (Knapsack q k m) fun _ => Bool) (χ : PMF (Fin m → ZMod q))

/-- The input of the distinguisher if the first guess is wrong by `d`. -/
private noncomputable def probeLaw (k : ℕ) (d : ZMod q) : PMF (Knapsack q k m) :=
  (uniformLaw _).bind fun G => χ.bind fun e => (uniformLaw _).map fun g => (G, G *ᵥ e - d • g)

private theorem probeLaw_zero : probeLaw χ k 0 = (planted χ k).map Prod.fst := by simp [probeLaw, planted, pmf]

private theorem probeLaw_of_ne_zero {d : ZMod q} (hd : d ≠ 0) : probeLaw χ k d = uniformLaw _ := by
  have masked (v : Fin k → ZMod q) : ((uniformLaw (Fin k → ZMod q)).map fun g => v - d • g) = uniformLaw _ :=
    PMF.map_uniform_equiv ((MulAction.toPerm (Units.mk0 d hd)).trans (Equiv.subLeft v))
  rw [probeLaw, PMF.uniform_prod]
  refine bind_ext fun G => (bind_ext fun e => ?_).trans (bind_const ..)
  conv_rhs => rw [← masked (G *ᵥ e), PMF.map_map]

private theorem errorLaw_predictLaw : errorLaw (predictLaw 𝒟) (planted χ k) =
    (uniformLaw _).bind fun d => ((probeLaw χ k d).bind 𝒟).bind (guessLaw d) := by
  have shifted (e r : Fin m → ZMod q) : ((uniformLaw (Matrix (Fin k) (Fin m) (ZMod q))).bind fun G =>
      (predictLaw 𝒟 (G, G *ᵥ e) r).map (· - e ⬝ᵥ r)) = (uniformLaw _).bind fun d => (uniformLaw _).bind fun G =>
        (uniformLaw _).bind fun g => (𝒟 (G, G *ᵥ e - d • g)).bind (guessLaw d) := by
    simp only [predictLaw, PMF.map_bind, map_guessLaw]
    rw [PMF.bind_comm]
    conv_lhs => rw [← PMF.map_add_right_uniform (e ⬝ᵥ r), bind_map']
    refine bind_ext fun d => ?_
    rw [PMF.bind_comm, PMF.bind_comm (uniformLaw (Matrix _ _ _))]
    refine bind_ext fun g => ?_
    conv_lhs => rw [← PMF.map_add_right_uniform (vecMulVec g r), bind_map']
    refine bind_ext fun G => ?_
    have input : (G + vecMulVec g r) *ᵥ e - (d + e ⬝ᵥ r) • g = G *ᵥ e - d • g := by
      simp [add_mulVec, vecMulVec_mulVec, add_smul, dotProduct_comm r]
    rw [input, add_sub_cancel_right, add_sub_cancel_right]
  simp only [errorLaw, planted, probeLaw, PMF.bind_bind, bind_map']
  rw [PMF.bind_comm]
  simp only [PMF.bind_comm (uniformLaw (Matrix _ _ _)) (uniformLaw (Fin m → ZMod q)), shifted, bind_const]
  same_draws

/-- [MM11] Proposition 3.9 for `d* = q`: the sum in (13), which is real, has only the term `k = 0`. -/
theorem ex_errorLaw_predictLaw :
    (errorLaw (predictLaw 𝒟) (planted χ k)).expectation wave =
      𝒟.signedAdvantage ((planted χ k).map Prod.fst) (uniformLaw _) / (q - 1) := by
  have one_lt : (1 : ℝ) < q := mod_cast (Fact.out : q.Prime).one_lt
  have term (d : ZMod q) (ν : PMF (Knapsack q k m)) : ((ν.bind 𝒟).bind (guessLaw d)).expectation wave =
      wave d * (𝒟.accepts ν * (q / (q - 1)) - (q - 1 : ℝ)⁻¹) := by
    have affine (o : Option Bool) : (if o = some true then 1 else -(q - 1 : ℝ)⁻¹) =
        (if o = some true then 1 else 0) * (q / (q - 1)) - (q - 1 : ℝ)⁻¹ := by
      split_ifs
      · field_simp [(sub_pos.2 one_lt).ne']
      · simp
    rw [HasEx.ex_bind]
    simp only [ex_guessLaw, ex_const_mul, affine]
    rw [HasEx.ex_sub, ex_mul_const, ex_boole, ex_const, RandomFunction.accepts]
  have others : ∑ d ∈ univ.erase (0 : ZMod q), wave d = -1 := by
    have split := add_sum_erase univ wave (mem_univ (0 : ZMod q))
    rw [sum_wave, wave, AddChar.map_zero_eq_one, Complex.one_re] at split
    linarith
  rw [errorLaw_predictLaw, HasEx.ex_bind, ex_uniform_eq_div, ← add_sum_erase _ _ (mem_univ 0),
    sum_congr rfl fun d hd => by rw [probeLaw_of_ne_zero χ (ne_of_mem_erase hd), term], ← sum_mul, others, term,
    probeLaw_zero, wave, AddChar.map_zero_eq_one, Complex.one_re, ZMod.card, RandomFunction.signedAdvantage]
  field [(sub_pos.2 one_lt).ne']

variable (𝒪 : RandomFunction (Samples (ZMod q) (ZMod q) m n) fun _ => Bool)

/-- The distinguisher for knapsacks of Lemma 4.9. -/
@[expose] noncomputable def viaLWE [Kernels q] : RandomFunction (Knapsack q k m) fun _ => Bool :=
  fun y => (toLWELaw n y).bind 𝒪

/-- Algorithm 2 with random bits. -/
theorem close_predict [Kernels q] (y : Knapsack q k m) (r : Fin m → ZMod q) :
    Close (askLaws (fun _ => 2) 𝒪.spec) (predict p n y r) (predictLaw (viaLWE 𝒪) y r)
      ((4 * n ^ 2 + n + k + 3) * 2⁻¹ ^ p) := by
  have asked (x) : (query x).Dist (askLaws (fun _ => 2) 𝒪.spec) (𝒪 x) := (dist_query x).congr <|
    (congrArg (PMF.map · _) (funext (by decide) : clip (α := Bool) 2 = id)).trans (PMF.map_id _)
  have guess (c : ZMod q) (o : Option Bool) : Close (askLaws (fun _ => 2) 𝒪.spec)
      (if o = some true then .step [1111, 2, 6] c
        else (Draw.unif (q - 1) p).inl.bind fun u : ℕ => .step [1111, 2, 8] (c + 1 + u))
      (guessLaw c o) (2⁻¹ ^ p) := by
    have other : Close .fair (Draw.unif (q - 1) p) (uniformBelow (q - 1)) (2⁻¹ ^ p) :=
      ⟨_, Draw.dist_unif _ p, Draw.tv_unifApx (Nat.le_sub_one_of_lt (Fact.out : q.Prime).one_lt) p⟩
    unfold guessLaw
    split_ifs
    exacts [(Close.of_dist (.step c)).mono (by positivity), other.inl.bind_pure fun _ => .step _]
  refine ((close_unifMod.inl.bind fun c _ => .step (close_vector.inl.bind fun g _ => .step (.step (.step
    ((close_toLWE _).inl.bind fun x _ => (Close.of_dist (asked x)).bind fun o _ => guess c o))))).congr ?_).mono
      (le_of_eq (by ring))
  simp only [predictLaw, viaLWE, PMF.bind_bind]

/-! ## Lemma 3.4 -/

private theorem norm_coeff_le_one (h : (Fin m → ZMod q) → ZMod q) (α) : ‖coeff h α‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  simp only [AddChar.norm_apply, expect_const univ_nonempty, le_refl]

/-- [MM11] Lemma 3.4, the steps by Jensen's and Markov's inequalities, for a real bias: with probability `ε / 2` the
input is an `ε² / 4`-heavy coefficient of the function by which the queries are answered. -/
theorem le_ex_heavy {P : Knapsack q k m → (Fin m → ZMod q) → PMF (ZMod q)} {J} {ε : ℝ} (hε : 0 ≤ ε)
    (biased : ε ≤ |(errorLaw P J).expectation wave|) :
    ε / 2 ≤ J.expectation fun z => (PMF.pi (P z.1)).prob {h | (ε / 2) ^ 2 ≤ ‖coeff h z.2‖ ^ 2} := by
  have re_coeff (h : (Fin m → ZMod q) → ZMod q) (α) :
      (coeff h α).re = (uniformLaw _).expectation fun r => wave (h r - α ⬝ᵥ r) := by
    simp only [coeff, ex_uniform, wave, expect_eq_sum_div_card, Complex.div_natCast_re, Complex.re_sum]
  let W := J.bind fun z => (PMF.pi (P z.1)).map (·, z.2)
  have norm_le (w : _ × (Fin m → ZMod q)) : |‖coeff w.1 w.2‖| ≤ 1 := (abs_norm _).trans_le (norm_coeff_le_one ..)
  have mean : (errorLaw P J).expectation wave = W.expectation fun w => (coeff w.1 w.2).re := by
    rw [errorLaw, HasEx.ex_bind, HasEx.ex_bind]
    refine ex_congr fun z _ => ?_
    simp only [ex_map_eq, re_coeff]
    rw [HasEx.ex_bind, Bdd.ex_comm]
    exact ex_congr fun r _ => (ex_map_eq ..).trans (ex_pi_apply _ r fun g => wave (g - z.2 ⬝ᵥ r)).symm
  have jensen : |(errorLaw P J).expectation wave| ≤ W.expectation fun w => ‖coeff w.1 w.2‖ :=
    mean ▸ abs_ex_le_ex fun w _ => Complex.abs_re_le_norm _
  calc ε / 2 ≤ W.expectation (fun w => ‖coeff w.1 w.2‖) - ε / 2 := by linarith
    _ ≤ W.prob {w | ε / 2 ≤ ‖coeff w.1 w.2‖} := ex_sub_le_pr W norm_le (by positivity)
    _ = _ := by simp [W, pr_bind, sq_le_sq₀ (show 0 ≤ ε / 2 by positivity)]

variable [SFT] {τ : ℚ}

/-- The members of the list that pass the test, if the queries are answered by `h`. -/
@[expose] def passing (τ : ℚ) (y : Knapsack q k m) (R : Matrix (Fin (SFT.draws m q τ)) (Fin m) (ZMod q))
    (h : (Fin m → ZMod q) → ZMod q) : List (Fin m → ZMod q) :=
  (SFT.list m τ ((SFT.queries τ R).map h)).filter (y.1 *ᵥ · = y.2)

/-- The law of `inverter`, if `ρ` is the law of the drawn members and `P r` the law of the prediction. -/
@[expose] noncomputable def inverterLaw (p : ℕ) (τ : ℚ) (ρ : PMF (Matrix (Fin (SFT.draws m q τ)) (Fin m) (ZMod q)))
    (y : Knapsack q k m) (P : (Fin m → ZMod q) → PMF (ZMod q)) : PMF (Option (Fin m → ZMod q)) :=
  (PMF.pi P).bind fun h => ρ.bind fun R => (Draw.unifApx (passing τ y R h).length p).map ((passing τ y R h)[·]?)

/-- The queries are answered according to a function, whose values are independent. -/
theorem dist_inverter [Kernels q] {L} {ρ} {y : Knapsack q k m} {P} (hρ : (matrix q p _ m).Dist .fair ρ)
    (hP : ∀ r, (predict p n y r).Dist (Laws.fair.add L) (P r)) :
    (inverter p n τ y).Dist (Laws.fair.add L) (inverterLaw p τ ρ y P) := by
  have table {l : List (Fin m → ZMod q)} (nodup : l.Nodup) :
      (l.mapM fun r => (P r).map (r, ·) : PMF _) = (PMF.pi P).map fun h => l.map fun r => (r, h r) := by
    have restricted := map_pi_injective P (List.nodup_iff_injective_getElem.1 nodup)
    rw [mapM_eq_pi, ← map_pi, ← show _ = PMF.pi fun i : Fin l.length => P l[i] from restricted]
    simp only [PMF.map_map]
    exact congrArg (PMF.map · _) (funext fun h => List.ext_getElem (by simp) (by simp))
  have looked (h : (Fin m → ZMod q) → ZMod q) (l : List (Fin m → ZMod q)) :
      (l.map fun r => ((l.dedup.map fun r => (r, h r)).lookup r).getD 0) = l.map h :=
    List.map_congr_left fun r hr => by rw [List.lookup_graph h (List.mem_dedup.2 hr), Option.getD_some]
  refine (hρ.inl.bind fun R _ => (Law.step _).bind fun Q _ => (Law.mapA fun r _ => (hP r).map _).bind fun h _ =>
    (Law.step _).bind fun L _ => (Law.step _).bind fun L' _ => (Draw.dist_unif _ p).inl.bind fun i _ =>
      .step _).congr ?_
  rw [inverterLaw, PMF.bind_comm]
  simp only [PMF.pure_bind, table (List.nodup_dedup _), bind_map', looked, passing]
  rfl

/-- [MM11] Lemma 3.4, the last step: a heavy coefficient that passes the test is in the list with probability
`2/3 - 1/6`, and is then selected. -/
theorem le_real_inverterLaw {ρ} {y : Knapsack q k m} {P e} {len : ℝ} (hτ : 0 < τ)
    (near : ρ.totalVariation (uniformLaw _) ≤ 1 / 6) (short : ∀ a : List (ZMod q), (SFT.list m τ a).length ≤ len)
    (precise : 2 * len ≤ 2 ^ p) (passes : y.1 *ᵥ e = y.2) :
    1 / (4 * len) * (PMF.pi P).prob {h | τ ≤ ‖coeff h e‖ ^ 2} ≤ (inverterLaw p τ ρ y P).real (some e) := by
  rw [← pr_singleton]
  refine mul_pr_le_pr_bind fun h _ heavy => ?_
  have listed : 1 / 2 ≤ ρ.prob {R | e ∈ passing τ y R h} := by
    have found := (SFT.finds h Fact.out hτ).trans (pr_le_add_tv _ ρ _)
    rw [tv_comm] at found
    have mem := (sub_le_iff_le_add.2 found).trans (pr_mono ρ (B := {R | e ∈ passing τ y R h}) fun R all => by
      simpa [passing, passes] using all e heavy)
    linarith
  have selected (l : List (Fin m → ZMod q)) (mem : e ∈ l) (le : l.length ≤ len) :
      1 / (2 * len) ≤ ((Draw.unifApx l.length p).map (l[·]?)).prob {some e} := by
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
    have one_le : 1 ≤ l.length := by omega
    have pos : (0 : ℝ) < l.length := mod_cast one_le
    have exact := pr_le_add_tv (uniformBelow l.length) (Draw.unifApx l.length p) {i}
    rw [pr_singleton, real_uniformBelow one_le, ite_eq_left lt, tv_comm] at exact
    have error : (2⁻¹ : ℝ) ^ p ≤ 1 / (2 * len) := by
      rw [inv_pow, one_div]
      exact inv_anti₀ (by linarith) precise
    have share : 1 / (2 * len) + 1 / (2 * len) ≤ (l.length : ℝ)⁻¹ :=
      le_of_eq_of_le (by ring) (inv_anti₀ pos le)
    refine le_trans ?_ ((pr_mono _ (A := {i}) fun j (same : j = i) => by simp [same, lt]).trans_eq (pr_map ..).symm)
    linarith [Draw.tv_unifApx one_le p]
  have len_nonneg : 0 ≤ len := (Nat.cast_nonneg _).trans (short [])
  calc 1 / (4 * len) = 1 / (2 * len) * (1 / 2) := by ring
    _ ≤ 1 / (2 * len) * ρ.prob {R | e ∈ passing τ y R h} := by gcongr
    _ ≤ _ := mul_pr_le_pr_bind fun R _ mem =>
        selected _ mem ((Nat.cast_le.2 (List.length_filter_le ..)).trans (short _))

end

/-! ## [MM11] Proposition 4.10 (ii): the success probability and the time -/

/-! ### Success -/

section
variable {n m q : ℕ} {δ : ℚ}

@[sign] theorem Params.pos (h : Params n m q δ) : 0 < δ :=
  pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) h.rank) (by positivity)

private theorem cast_threshold : (threshold q δ : ℝ) = (δ / (2 * q) / 2) ^ 2 := by
  rw [threshold]
  push_cast
  ring

private theorem threshold_pos [Fact q.Prime] (hδ : 0 < δ) : 0 < threshold q δ := by
  unfold threshold
  positivity

private theorem length_list_le [Fact q.Prime] [SFT] (hδ : 0 < δ) (δ_le : δ ≤ 1) (a : List (ZMod q)) :
    ((SFT.list m (threshold q δ) a).length : ℝ) ≤ 4352 * (m + 1) * q ^ 11 / δ ^ 4 := by
  have one_le : (1 : ℚ) ≤ q := mod_cast (Fact.out : q.Prime).one_le
  have le_one : threshold q δ ≤ 1 :=
    calc threshold q δ ≤ (1 / (2 * 1)) ^ 2 / 4 := by unfold threshold; gcongr
      _ ≤ 1 := by norm_num
  have short := (SFT.short (m := m) a Fact.out (threshold_pos hδ) le_one).trans_eq
    (show _ = 4352 * (m + 1) * q ^ 11 / δ ^ 4 by rw [threshold]; field_simp; norm_num)
  exact_mod_cast short

/-- The statistical errors of Lemmas 4.8 and 4.9. -/
private theorem singular_le [Fact q.Prime] {j : ℕ} (h : 32 ≤ δ * q ^ j) : singular q j ≤ δ / 32 / (q - 1) := by
  have one_lt : (1 : ℝ) < q := mod_cast (Fact.out : q.Prime).one_lt
  have large : (32 : ℝ) ≤ δ * q ^ j := mod_cast h
  rw [singular, div_eq_mul_inv]
  gcongr
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

variable (𝒪 : RandomFunction (Samples (ZMod q) (ZMod q) m n) fun _ => Bool) {χ : PMF (Fin m → ZMod q)}

private theorem le_two_pow_precision [SFT] :
    2400 * (m + 2) ^ 2 * q ^ 11 / δ ^ 4 + 6 * SFT.draws m q (threshold q δ) * m ≤ (2 : ℝ) ^ precision m q δ := by
  have le_pow : ((⌈2400 * (m + 2) ^ 2 * q ^ 11 / δ ^ 4⌉₊ + 6 * SFT.draws m q (threshold q δ) * m : ℕ) : ℚ) ≤
      (2 ^ precision m q δ : ℕ) := Nat.cast_le.2 (Nat.le_pow_clog one_lt_two _)
  push_cast at le_pow
  exact_mod_cast (add_le_add_left (Nat.le_ceil _) _).trans le_pow

private theorem draws_le [SFT] : SFT.draws m q (threshold q δ) * m * (2⁻¹ : ℝ) ^ precision m q δ ≤ 1 / 6 := by
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [(le_add_of_nonneg_left (by positivity)).trans (le_two_pow_precision (m := m) (q := q) (δ := δ))]

private theorem length_le [SFT] : 2 * (4352 * (m + 1) * q ^ 11 / δ ^ 4 : ℝ) ≤ 2 ^ precision m q δ :=
  calc _ = (8704 * (m + 1) * q ^ 11 / δ ^ 4 : ℝ) := by ring
    _ ≤ 2400 * (m + 2) ^ 2 * q ^ 11 / δ ^ 4 := by
      gcongr ?_ * _ / _
      nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    _ ≤ _ := (le_add_of_nonneg_right (by positivity)).trans le_two_pow_precision

/-- Lemma 4.9: the advantage of the distinguisher for knapsacks. -/
private theorem le_adv_viaLWE [Fact q.Prime] [Kernels q] {k : ℕ} (size : k + n = m) :
    |𝒪.signedAdvantage (lweSamples (uniformLaw _) χ) (uniformLaw _)| - 2 * (singular q n + singular q k) ≤
      |(viaLWE 𝒪).signedAdvantage ((planted χ k).map Prod.fst) (uniformLaw _)| := by
  have near (ν : PMF (Knapsack q k m)) (ν') :
      |(viaLWE 𝒪).accepts ν - 𝒪.accepts ν'| ≤ (ν.bind (toLWELaw n)).totalVariation ν' := by
    rw [RandomFunction.accepts, RandomFunction.accepts,
      show ν.bind (viaLWE 𝒪) = (ν.bind (toLWELaw n)).bind 𝒪 from (PMF.bind_bind ..).symm]
    exact (abs_pr_sub_le_tv ..).trans (tv_bind_left ..)
  have first := abs_le.1 ((near _ _).trans (tv_toLWELaw_planted_le χ size))
  have second := abs_le.1 ((near _ _).trans (tv_toLWELaw_uniformLaw_le size))
  rw [sub_le_iff_le_add, RandomFunction.signedAdvantage, RandomFunction.signedAdvantage]
  set a := (viaLWE 𝒪).accepts ((planted χ k).map Prod.fst) - (viaLWE 𝒪).accepts (uniformLaw _) with value
  exact abs_le.2 ⟨by linarith [neg_abs_le a], by linarith [le_abs_self a]⟩

variable (χ) in
/-- The knapsack instances that are made from LWE samples, with their error vectors. -/
private noncomputable def madeLaw [Fact q.Prime] {k : ℕ} (κ : Samples (ZMod q) (ZMod q) m n → PMF (Knapsack q k m)) :
    PMF (Knapsack q k m × (Fin m → ZMod q)) :=
  (uniformLaw _).bind fun s => (uniformLaw _).bind fun A => χ.bind fun e => (κ (A, A *ᵥ s + e)).map (·, e)

variable [Fact q.Prime] {κ : Samples (ZMod q) (ZMod q) m n → PMF (Knapsack q (m - n) m)}
  {P : Knapsack q (m - n) m → (Fin m → ZMod q) → PMF (ZMod q)}

/-- The predictor has the bias `ε = δ / (2 q)` on these instances. -/
private theorem le_bias [Kernels q] {η η' : ℝ} (h : Params n m q δ)
    (adv : δ ≤ |𝒪.signedAdvantage (lweSamples (uniformLaw _) χ) (uniformLaw _)|)
    (hκ : ∀ x, (κ x).totalVariation (toKnapsackLaw _ x) ≤ η)
    (hP : ∀ y r, (P y r).totalVariation (predictLaw (viaLWE 𝒪) y r) ≤ η') (small : η + η' ≤ δ / (8 * q)) :
    δ / (2 * q) ≤ |(errorLaw P (madeLaw χ κ)).expectation wave| := by
  have size : m - n + n = m := Nat.sub_add_cancel h.le
  have two_le : (2 : ℝ) ≤ q := mod_cast (Fact.out : q.Prime).two_le
  have made : (madeLaw χ κ).totalVariation (planted χ (m - n)) ≤ η + (singular q (m - n) + singular q n) :=
    tv_bind_const_le fun s _ => (tv_triangle ..).trans (add_le_add (tv_bind_le_of_forall fun _ _ =>
      tv_bind_le_of_forall fun _ _ => (tv_map_le ..).trans (hκ _)) (tv_toKnapsackLaw_le χ size s))
  have near := (abs_ex_sub_le_mul_tv _ _ abs_wave_le).trans
    (mul_le_mul_of_nonneg_left (tv_errorLaw_le made hP) (by norm_num))
  have exact := ex_errorLaw_predictLaw (k := m - n) (viaLWE 𝒪) χ
  have rank := singular_le h.rank
  have samples := singular_le h.samples
  have errors : δ / 32 / (q - 1) ≤ (δ / 32 : ℝ) := div_le_self (by positivity) (by linarith)
  have ideal : 7 / 8 * (δ / (q - 1)) ≤ |(errorLaw (predictLaw (viaLWE 𝒪)) (planted χ (m - n))).expectation wave| := by
    rw [exact, abs_div, abs_of_pos (show (0 : ℝ) < q - 1 by linarith), ← mul_div_assoc]
    gcongr
    · linarith
    · linarith [le_adv_viaLWE 𝒪 (χ := χ) size]
  have modulus : (δ / q : ℝ) ≤ δ / (q - 1) := by gcongr <;> linarith
  have lost : |(errorLaw (predictLaw (viaLWE 𝒪)) (planted χ (m - n))).expectation wave -
      (errorLaw P (madeLaw χ κ)).expectation wave| ≤
      δ / q / 4 + δ / (q - 1) / 8 :=
    calc _ ≤ 2 * (η + η') + 2 * (singular q (m - n) + singular q n) := (abs_sub_comm ..).trans_le (by linarith)
      _ ≤ 2 * (δ / (8 * q)) + 2 * (δ / 32 / (q - 1) + δ / 32 / (q - 1)) := by gcongr
      _ = _ := by ring
  calc (δ / (2 * q) : ℝ) = 3 / 4 * (δ / q) - δ / q / 4 := by ring
    _ ≤ 7 / 8 * (δ / (q - 1)) - (δ / q / 4 + δ / (q - 1) / 8) := by linarith
    _ ≤ _ := sub_le_comm.1 ((sub_le_sub_right ideal _).trans ((abs_sub_abs_le_abs_sub ..).trans lost))

/-- Lemma 4.8: for nonsingular matrices, the error vector gives the secret. -/
private theorem le_finds_of_real [Kernels q] {p : ℕ} {c : ℝ} {V : Knapsack q (m - n) m → PMF (Option (Fin m → ZMod q))}
    {f : Knapsack q (m - n) m × (Fin m → ZMod q) → ℝ} (le : n ≤ m) (hc : 0 ≤ c) (hf : ∀ z, f z ∈ Set.Icc 0 1)
    (hκ : ∀ x, (toKnapsack p (m - n) x).Dist .fair (κ x))
    (found : ∀ y e, y.1 *ᵥ e = y.2 → c * f (y, e) ≤ (V y).real (some e)) :
    c * ((madeLaw χ κ).expectation f - singular q (m - n)) ≤ RandomFunction.finds
      (fun x => (κ x).bind fun y => (V y).map (·.map fun e => solveMod x.1 (x.2 - e))) (uniformLaw _)
      (lweSamplesAt χ) := by
  have size : m - n + n = m := Nat.sub_add_cancel le
  have rare : (uniformLaw (Matrix (Fin m) (Fin n) (ZMod q))).prob {A | LinearIndependent (ZMod q) A.col}ᶜ ≤
      singular q (m - n) := by
    rw [← uniformLaw_map_transpose (ι := Fin n), pr_map]
    exact pr_singular_le ((add_comm ..).trans size)
  rw [RandomFunction.finds_eq_ex, madeLaw, HasEx.ex_bind, mul_sub, ← ex_const_mul, sub_le_iff_le_add]
  refine ex_le_ex_add fun s _ => ?_
  rw [lweSamplesAt, PMF.bind_bind, real_bind, HasEx.ex_bind, ← ex_const_mul]
  refine (ex_le_ex_add_mul_pr (c := c) (fun A _ _ => ?_) fun A _ indep => ?_).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left rare hc) _)
  · exact (mul_le_of_le_one_right hc (ex_le fun z _ => (hf z).2)).trans (le_add_of_nonneg_left (real_nonneg ..))
  rw [Set.notMem_compl_iff] at indep
  rw [bind_map', real_bind, HasEx.ex_bind, ← ex_const_mul]
  refine ex_le_ex fun e _ => ?_
  have secret : solveMod A (A *ᵥ s + e - e) = s :=
    mulVec_injective_iff.2 indep ((mulVec_solveMod ⟨s, by simp⟩).trans (by simp))
  rw [ex_map_eq, real_bind, ← ex_const_mul]
  refine ex_le_ex fun y hy => (found y e (sure_toKnapsack ⟨size, indep⟩ s e y ((hκ _).out hy))).trans ?_
  exact (real_le_real_map _ _ _).trans_eq (congrArg _ (congrArg some secret))

/-- The uniform choices of Lemmas 4.8, 4.9 and Algorithm 2 are precise enough. -/
private theorem errors_le [SFT] (h : Params n m q δ) (δ_le : (δ : ℝ) ≤ 1) :
    (4 * (m - n : ℕ) ^ 2 + 1) * 2⁻¹ ^ precision m q δ + (4 * n ^ 2 + n + (m - n : ℕ) + 3) * 2⁻¹ ^ precision m q δ ≤
      (δ / (8 * q) : ℝ) := by
  have one_le : (1 : ℝ) ≤ q := mod_cast (Fact.out : q.Prime).one_le
  have n_le : (n : ℝ) ≤ m := mod_cast h.le
  have k_le : ((m - n : ℕ) : ℝ) ≤ m := mod_cast Nat.sub_le m n
  rw [← add_mul, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  calc _ ≤ (4 * m ^ 2 + 1 + (4 * m ^ 2 + m + m + 3) : ℝ) := by gcongr
    _ ≤ 300 * (m + 2) ^ 2 * 1 ^ 10 / 1 ^ 3 := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    _ ≤ 300 * (m + 2) ^ 2 * q ^ 10 / δ ^ 3 := by gcongr
    _ = δ / (8 * q) * (2400 * (m + 2) ^ 2 * q ^ 11 / δ ^ 4) := by field_simp; norm_num
    _ ≤ _ := by
      gcongr
      exact (le_add_of_nonneg_right (by positivity)).trans le_two_pow_precision

private theorem successProb_le (h : Params n m q δ) : successProb m q δ ≤
    1 / (4 * (4352 * (m + 1) * q ^ 11 / δ ^ 4)) * (δ / (2 * q) / 2 - singular q (m - n)) := by
  have two_le : (2 : ℝ) ≤ q := mod_cast (Fact.out : q.Prime).two_le
  have rare : singular q (m - n) ≤ δ / 32 / (q / 2) := (singular_le h.samples).trans (by gcongr; linarith)
  calc (successProb m q δ : ℝ) = δ ^ 5 / (10 ^ 5 * ((m + 1) * q ^ 12)) := by simp [successProb, mul_assoc]
    _ ≤ δ ^ 5 / (278528 / 3 * ((m + 1) * q ^ 12)) := by gcongr; norm_num
    _ = 1 / (4 * (4352 * (m + 1) * q ^ 11 / δ ^ 4)) * (δ / (2 * q) / 2 - δ / 32 / (q / 2)) := by field_simp; norm_num
    _ ≤ _ := by gcongr

variable [Kernels q] [SFT]

/-- The law of the output, and [MM11] Proposition 4.10 (ii). -/
private theorem exists_law (δ : ℚ) : ∃ W : RandomFunction (Samples (ZMod q) (ZMod q) m n) fun _ => Fin n → ZMod q,
    (∀ x, (invert δ x).Dist (askLaws (fun _ => 2) 𝒪.spec) (W x)) ∧ ∀ χ, Params n m q δ →
      δ ≤ |𝒪.signedAdvantage (lweSamples (uniformLaw _) χ) (uniformLaw _)| →
        successProb m q δ ≤ W.finds (uniformLaw _) (lweSamplesAt χ) := by
  choose κ dist_κ near_κ using close_toKnapsack (q := q) (n := n) (m := m) (k := m - n) (p := precision m q δ)
  choose P dist_P near_P using close_predict (k := m - n) (p := precision m q δ) 𝒪
  obtain ⟨ρ, dist_ρ, near_ρ⟩ :=
    close_matrix (q := q) (p := precision m q δ) (a := SFT.draws m q (threshold q δ)) (b := m)
  refine ⟨fun x => (κ x).bind fun y => (inverterLaw _ _ ρ y (P y)).map (·.map fun e => solveMod x.1 (x.2 - e)),
    fun x => (dist_κ x).inl.bind fun y _ => (dist_inverter dist_ρ (dist_P y)).bind fun _ _ => .step _,
    fun χ h adv => ?_⟩
  have δ_le : (δ : ℝ) ≤ 1 := adv.trans (RandomFunction.abs_adv_le_one ..)
  have heavy := le_ex_heavy (by positivity) (le_bias 𝒪 h adv near_κ near_P (errors_le h δ_le))
  rw [← cast_threshold] at heavy
  have found (y : Knapsack q (m - n) m) (e) := le_real_inverterLaw (y := y) (P := P y) (e := e) (threshold_pos h.pos)
    (near_ρ.trans draws_le) (length_list_le h.pos (mod_cast δ_le)) length_le
  have finds := le_finds_of_real (χ := χ) h.le (by positivity) (fun _ => pr_mem_Icc ..) dist_κ
    (f := fun z => (PMF.pi (P z.1)).prob {h | threshold q δ ≤ ‖coeff h z.2‖ ^ 2}) found
  exact (successProb_le h).trans ((mul_le_mul_of_nonneg_left (sub_le_sub_right heavy _) (by positivity)).trans finds)

/-- [MM11] Proposition 4.10 (ii), the success probability. -/
theorem le_finds {W : RandomFunction (Samples (ZMod q) (ZMod q) m n) fun _ => Fin n → ZMod q} (h : Params n m q δ)
    (adv : δ ≤ |𝒪.signedAdvantage (lweSamples (uniformLaw _) χ) (uniformLaw _)|)
    (law : ∀ x, (invert δ x).Dist (askLaws (fun _ => 2) 𝒪.spec) (W x)) :
    successProb m q δ ≤ W.finds (uniformLaw _) (lweSamplesAt χ) := by
  obtain ⟨W', dist, finds⟩ := exists_law 𝒪 δ
  exact (funext fun x => (dist x).unique (law x) : W' = W) ▸ finds χ h adv

end

/-! ### Time -/

private theorem ceil_inv_threshold_le {q : ℕ} {δ : ℚ} (hδ : 0 < δ) :
    ⌈1 / threshold q δ⌉₊ ≤ 16 * q ^ 2 * ⌈1 / δ⌉₊ ^ 2 := by
  refine Nat.ceil_le.2 ?_
  calc 1 / threshold q δ = 16 * q ^ 2 * (1 / δ) ^ 2 := by rw [threshold]; field_simp; ring
    _ ≤ 16 * q ^ 2 * ⌈1 / δ⌉₊ ^ 2 := by gcongr; exact Nat.le_ceil _
    _ = _ := by push_cast; rfl

private theorem pow_clog_succ_le {q N : ℕ} [Fact q.Prime] : q ^ (Nat.clog q N + 1) ≤ (N + 1) * q ^ 2 :=
  (Nat.mul_le_mul_right q (Nat.pow_clog_le_mul_succ q N)).trans (by nlinarith [(Fact.out : q.Prime).pos])

@[poly] private theorem brisk_coins {Γ : Ctx} {I α : Γ.ι → Type} [∀ i, Enc (I i)] [∀ i, Enc (α i)]
    {t : ∀ i, Alg coinSig (α i)} (h : Brisk Γ (fun _ => ⊤) t) :
    Brisk Γ (fun i => askAns (I := I i) (O := fun _ => Bool) fun _ => 2) fun i => (t i).inl := h.inl

section
variable {Γ : Ctx} {n m q k a b p : Γ.ι → ℕ} (hq : Poly Γ q) (hp : PolyU Γ p)
include hq hp

private derive_poly vector matrix unimodular as Brisk ⊤

variable [∀ i, Fact (q i).Prime]

omit hp in
private theorem poly_kernel {A : ∀ i, Matrix (Fin (a i)) (Fin (b i)) (ZMod (q i))} (hk : PolyU Γ k) (ha : PolyU Γ a)
    (hb : PolyU Γ b) (hA : Poly Γ A) : Poly Γ fun i => (kernelTask (q i) (k i) (a i) (b i)).run (A i) :=
  Poly.kerRows (A := fun i => (A i)ᵀ) hq ha (by poly) hk

@[poly] private theorem brisk_dual {l : ℕ} {A : ∀ i, Matrix (Fin (a i)) (Fin (b i)) (ZMod (q i))} (hk : PolyU Γ k)
    (ha : PolyU Γ a) (hb : PolyU Γ b) (hA : Poly Γ A) :
    Brisk Γ (fun _ => ⊤) fun i => dual (p i) l (k i) (A i) := by
  have kernel := poly_kernel hq hk ha hb hA
  poly [dual]

variable {y : ∀ i, Knapsack (q i) (k i) (m i)} (hn : PolyU Γ n) (hm : PolyU Γ m) (hy : Poly Γ y)
include hn hm hy

private derive_poly toLWE as Brisk ⊤

@[poly] private theorem brisk_predict {r : ∀ i, Fin (m i) → ZMod (q i)} (hr : Poly Γ r) :
    Brisk Γ (fun _ => askAns fun _ => 2) fun i => predict (p i) (n i) (y i) (r i) := by
  poly [predict]

end

section
variable {Γ : Ctx} {n m q k p : Γ.ι → ℕ} {δ τ : Γ.ι → ℚ} [∀ i, Fact (q i).Prime] (hn : PolyU Γ n) (hm : PolyU Γ m)
  (hq : PolyU Γ q)
include hn hm hq

omit hn [∀ i, Fact (q i).Prime] in
private theorem polyU_checks (hτ : Poly Γ τ) (pos : ∀ i, 0 < τ i) (inv : PBd Γ fun i => ⌈1 / τ i⌉₊) :
    PolyU Γ fun i => checks (m i) (q i) (τ i) :=
  .of_bd (by poly [checks]) (.of_le (by poly) fun i => checks_le (pos i).le)

omit hn in
private theorem poly_sft (hτ : Poly Γ τ) (pos : ∀ i, 0 < τ i) (inv : PBd Γ fun i => ⌈1 / τ i⌉₊) :
    Poly (Γ.all fun i => Matrix (Fin (SFT.draws (m i) (q i) (τ i))) (Fin (m i)) (ZMod (q i)))
      (fun x => SFT.queries (τ x.1) x.2.1) ∧
    Poly (Γ.all fun i => List (ZMod (q i))) fun x => SFT.list (m x.1) (τ x.1) x.2.1 :=
  have hN := polyU_checks hm hq hτ pos inv
  have digits := hq.toPoly.un_clog hN.toPoly
  have guesses : PolyU Γ fun i => q i ^ (Nat.clog (q i) (checks (m i) (q i) (τ i)) + 1) :=
    .of_bd (by poly) (.of_le (n := fun i => (checks (m i) (q i) (τ i) + 1) * q i ^ 2) (by poly) fun _ =>
      pow_clog_succ_le)
  ⟨points.poly hN.weaken .var hm.weaken hq.toPoly.weaken digits.weaken,
    candidates.poly hτ.weaken .var hm.weaken hq.weaken digits.weaken guesses.weaken hN.weaken⟩

private theorem brisk_inverter {y : ∀ i, Knapsack (q i) (k i) (m i)} (hp : PolyU Γ p) (hτ : Poly Γ τ)
    (pos : ∀ i, 0 < τ i) (inv : PBd Γ fun i => ⌈1 / τ i⌉₊) (hy : Poly Γ y) :
    Brisk Γ (fun _ => askAns fun _ => 2) fun i => inverter (p i) (n i) (τ i) (y i) := by
  have hN := polyU_checks hm hq hτ pos inv
  have digits := hq.toPoly.un_clog hN.toPoly
  obtain ⟨queries, list⟩ := poly_sft hm hq hτ pos inv
  poly [inverter]

/-- [MM11] Proposition 4.10 (ii), the running time: polynomial in `n`, `m`, `q`, `1 / δ` and the size of `δ`. -/
theorem fast_invert {x : ∀ i, Samples (ZMod (q i)) (ZMod (q i)) (m i) (n i)} (hδ : Poly Γ δ) (pos : ∀ i, 0 < δ i)
    (inv : PBd Γ fun i => ⌈1 / δ i⌉₊) (hx : Poly Γ x) : Fast Γ (fun _ _ => 2) fun i => invert (δ i) (x i) := by
  have hτ : Poly Γ fun i => threshold (q i) (δ i) := by poly [threshold]
  have τ_pos (i) : 0 < threshold (q i) (δ i) := threshold_pos (pos i)
  have inv_τ : PBd Γ fun i => ⌈1 / threshold (q i) (δ i)⌉₊ :=
    .of_le (n := fun i => 16 * q i ^ 2 * ⌈1 / δ i⌉₊ ^ 2) (by poly) fun i => ceil_inv_threshold_le (pos i)
  have draws : Poly Γ fun i => SFT.draws (m i) (q i) (threshold (q i) (δ i)) := by poly [polyU_checks]
  have hp : PolyU Γ fun i => precision (m i) (q i) (δ i) := by poly [precision]
  have knapsack : Brisk Γ (fun _ => ⊤) fun i => toKnapsack (precision (m i) (q i) (δ i)) (m i - n i) (x i) := by
    poly [toKnapsack]
  poly [brisk_inverter, PolyDec.bool, invert]

end

private theorem read_arguments {Γ : Ctx} {x : Γ.ι → SFT.Arguments} (bound : PolyU Γ fun i => (x i).bound)
    (hx : Poly Γ fun i => (x i).1) :
    PolyU Γ (fun i => (x i).1.1) ∧ PolyU Γ (fun i => (x i).1.2.1) ∧ PBd Γ fun i => ⌈1 / (x i).1.2.2⌉₊ :=
  ⟨.of_le hx.fst bound fun _ => le_add_right (Nat.le_add_right ..),
    .of_le hx.snd.fst bound fun _ => le_add_right (Nat.le_add_left ..), bound.bd.of_le fun _ => Nat.le_add_left ..⟩

theorem SFT.quick : SFT.Quick where
  draws := .of_rule fun Γ x bound hx => by
    obtain ⟨hm, hq, inv⟩ := read_arguments bound hx
    have checks := polyU_checks hm hq hx.snd.snd (fun i => (x i).2.2) inv
    exact (((hq.toPoly.un_clog checks.toPoly).un_add (.un_const 1)).unary :)
  queries := .of_rule fun Γ x bound hx => by
    obtain ⟨hm, hq, inv⟩ := read_arguments (x := fun i => (x i).1) bound hx.fst
    have prime i : Fact (x i).1.1.2.1.Prime := ⟨(x i).1.2.1⟩
    exact ((poly_sft hm hq hx.fst.snd.snd (fun i => (x i).1.2.2) inv).1.le
      (Ctx.Le.refl.cut hx.snd fun _ => trivial) :)
  list := .of_rule fun Γ x bound hx => by
    obtain ⟨hm, hq, inv⟩ := read_arguments (x := fun i => (x i).1) bound hx.fst
    have prime i : Fact (x i).1.1.2.1.Prime := ⟨(x i).1.2.1⟩
    exact ((poly_sft hm hq hx.fst.snd.snd (fun i => (x i).1.2.2) inv).2.le
      (Ctx.Le.refl.cut hx.snd fun _ => trivial) :)

theorem Kernels.quick : Kernels.Quick kernels := by
  refine FPIn.of_rule fun Γ x sum hx => ?_
  have prime i : Fact (x i).1.1.Prime := ⟨(x i).1.2⟩
  have hk := PolyU.of_le hx.fst.snd.fst sum fun _ => le_add_right (Nat.le_add_right ..)
  have ha := PolyU.of_le hx.fst.snd.snd.fst sum fun _ => le_add_right (Nat.le_add_left ..)
  have hb := PolyU.of_le hx.fst.snd.snd.snd sum fun _ => Nat.le_add_left ..
  exact (poly_kernel (q := fun i => (x i).1) (A := fun i => (x i).2.2.2.2) hx.fst.fst hk ha hb hx.snd :)

end QL.MM11
