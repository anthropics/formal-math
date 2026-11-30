/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Data.Poly.Relative
public import QL.Text.Alg.Course.Meets
public import QL.Run.Short.Lists
public import QL.P01.Tower.Gauss
import QL.Algo.Lattice.Rat.Sizes
import QL.P01.Data.RankTwoEnc
import QL.Algo.Lattice.Given.Sizes
import QL.P01.Form.Integral
import QL.P01.RankTwoOracle.Basic
public import QLStatement.P01.Lemmas.Descent.Oracles
import QL.Num.Logs.Basic
import QL.Poly.Tactic.Reuse.Keep
import QL.LinAlg.Form.Rational

/-! # The rank-two algorithm over ℤ and its time -/

public section

namespace QL.RankTwo

open Matrix NumberField Module Tower
open Alg hiding val
open scoped ENNReal

/-! ## The rank-two algorithm over ℤ (Construction 23.4 and Proposition 23.5 (a), the case N = 1) -/

section Base

variable {E : Type} [Field E] [NumberField E] {G : Matrix (Fin 2) (Fin 2) ℚ} {b : Pair}

theorem isBasis_start : Pair.IsBasis (![1, 0], ![0, 1]) := by simp [Pair.IsBasis]

theorem val_pos (hG : G.PosDef) (x : Fin 2 → ℤ) (hx : x ≠ 0) : 0 < val G x x :=
  hG.dotProduct_mulVec_pos (x := fun i => (x i : ℚ)) fun zero => hx (funext fun i => by simpa using congrFun zero i)

open Classical in
/-- The value of a round is that of a pass. -/
private theorem round_eq : let b₂ := b.2 - round (val G b.1 b.2 / val G b.1 b.1) • b.1
    (if val G b.1 b.1 ≤ val G b₂ b₂ then .inr (b.1, b₂) else .inl (b₂, b.1) : Pair ⊕ Pair) =
      if b.Exchanges G then .inl (gaussPass G b) else .inr (gaussPass G b) := by
  simp only [gaussPass, Pair.Exchanges, ← not_le, ite_not]
  split_ifs <;> rfl

theorem gaussReduce_sure (hG : G.PosDef) : (gaussReduce G).Sure ⊤ fun b => b.IsBasis ∧ b.Reduced G := by
  refine .loop Pair.IsBasis isBasis_start fun b hb => .step_bind (.pure ?_)
  rw [round_eq]
  split_ifs with exchange
  exacts [hb.gaussPass, ⟨hb.gaussPass, reduced_of_not_exchanges (val_pos hG _ hb.fst_ne_zero) exchange⟩]

theorem gaussReduce_asks (ok) : (gaussReduce G).Asks ⊤ ok :=
  .loop (fun _ => True) trivial (fun _ _ _ _ => trivial) fun _ _ => .step_bind .pure

/-- The number of rounds of Gauss's algorithm exceeds the number of exchanges by one. -/
theorem wp_gaussRound {F : Fn SamplingAndCoins} {τ : ℝ≥0∞} {n : ℕ}
    (h : ∀ j, (∀ i < j, ((gaussPass G)^[i] b).Exchanges G) → j ≤ n) :
    (loop (gaussRound G) b).wp F τ 0 ≤ (n + 1) * τ := by
  refine (wp_loop_le (fun b => ⨅ n : ℕ, ⨅ _ : ∀ j, (∀ i < j, ((gaussPass G)^[i] b).Exchanges G) → j ≤ n, (n + 1) * τ)
    (fun b => le_iInf₂ fun n hn => ?_) b).trans (iInf₂_le n h)
  simp only [gaussRound, bind_eq, wp_bind, wp_step, pure_eq, wp_pure]
  rw [round_eq]
  split_ifs with exchange
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (hn 1 (by simpa using exchange))
    have later j (hj : ∀ i < j, ((gaussPass G)^[i] (gaussPass G b)).Exchanges G) : j ≤ n :=
      Nat.le_of_succ_le_succ (hn (j + 1) (Nat.forall_lt_succ_left.2 ⟨exchange, hj⟩))
    exact (add_le_add_right (iInf₂_le n later) τ).trans_eq (by push_cast; ring)
  · simp [add_mul]

theorem cast_val (x y : Fin 2 → ℤ) : ((val G x y : ℚ) : ℝ) = val (G.map (↑)) x y := by
  simp [val, dotProduct, mulVec]

/-- The rounded form lies between 2 s G and 6 s G. -/
theorem roundedForm_le (hs : G.IsSymm) (hb : b.IsBasis) (hr : b.Reduced G) {s : ℚ} (h0 : 0 < s)
    (h1 : s⁻¹ ≤ val G b.1 b.1) (z : Fin 2 → ℝ) :
    2 * s * (z ⬝ᵥ G.map (↑) *ᵥ z) ≤ z ⬝ᵥ (roundedForm (4 * s) G b).map (↑) *ᵥ z ∧
      z ⬝ᵥ (roundedForm (4 * s) G b).map (↑) *ᵥ z ≤ 6 * s * (z ⬝ᵥ G.map (↑) *ᵥ z) := by
  have near (x : ℚ) : |(round (4 * s * x) : ℝ) - 4 * s * x| ≤ 1 / 2 := by
    simpa [abs_sub_comm] using (Rat.cast_le (K := ℝ)).2 (abs_sub_round (4 * s * x))
  have := GaussReduced.rounded (K := ℝ) (a := (val G b.1 b.1 : ℚ)) (b := (val G b.1 b.2 : ℚ)) (c := (val G b.2 b.2 : ℚ))
    ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩ (s := s) (by exact_mod_cast h0)
    (by exact_mod_cast (inv_le_iff_one_le_mul₀' h0).1 h1) (near _) (near _) (near _)
    (b.2 1 * z 0 - b.2 0 * z 1) (b.1 0 * z 1 - b.1 1 * z 0)
  rw [cast_val, cast_val, cast_val, ← hb.form_eq (hs.map _)] at this
  convert this using 2
  all_goals
    simp only [roundedForm, adjugate_fin_two, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two, map_apply,
      transpose_apply, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, val_comm hs b.2 b.1]
    push_cast
    ring

theorem isSymm_roundedForm (hs : G.IsSymm) (c : ℚ) : (roundedForm c G b).IsSymm := by
  have : (of fun i j => round (c * val G (![b.1, b.2] i) (![b.1, b.2] j))).IsSymm :=
    .ext fun i j => by rw [of_apply, of_apply, val_comm hs]
  rw [IsSymm, roundedForm, transpose_mul, transpose_mul, transpose_transpose, this.eq, Matrix.mul_assoc]

/-- Proof of Proposition 23.5 (a), the case N = 1: the vector b₁ is primitive. -/
theorem cut_span_fst (h : Metric E (Fin 2)) (hb : b.IsBasis) :
    (HermitianLattice.free h).intersection (.span E {fun i => (b.1 i : E)}) = .span (𝓞 E) {fun i => (b.1 i : E)} := by
  refine le_antisymm (fun y ⟨hy, hs⟩ => ?_) (Submodule.span_le.2 (Set.singleton_subset_iff.2
    ⟨HermitianLattice.mem_free.2 fun i => isIntegral_intCast _, Submodule.mem_span_singleton_self _⟩))
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hs
  have hd : ((b.1 0 : E) * b.2 1 - b.1 1 * b.2 0) ^ 2 = 1 := by exact_mod_cast Int.isUnit_sq hb
  have hy := HermitianLattice.mem_free.1 hy
  refine Submodule.mem_span_singleton.2 ⟨⟨a, show IsIntegral ℤ a from ?_⟩, rfl⟩
  convert (((hy 0).mul (isIntegral_intCast (b.2 1))).sub ((hy 1).mul (isIntegral_intCast (b.2 0)))).mul
    (isIntegral_intCast (b.1 0 * b.2 1 - b.1 1 * b.2 0)) using 1
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  linear_combination (-a) * hd

variable [Enc E] [QCoord E] in
theorem base_asks (q : Query E) (ok) : (base q).Asks ⊤ ok :=
  (gaussReduce_asks ok).bind fun _ _ => by split_ifs <;> exact .step

variable [Enc E] [QCoord E] in
/-- Steps 2 and 3 have no loop and make no call. -/
theorem events_base (q : Query E) (L : Laws SamplingAndCoins) :
    (base q).events L = (gaussReduce (q.gram.map tr)).events L := by
  simp only [base, events, bind_eq, wp_bind]
  congr 1
  funext b
  split_ifs <;> exact wp_step ..

variable [IsTotallyReal E] (h1 : finrank ℚ E = 1)
include h1

theorem place_eq_tr (v : Place E) (x : E) : v x = tr x := by
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (1 : E) one_ne_zero).1 h1 x
  rw [tr_eq_mean]
  simp [Rat.smul_def]

theorem gram_map (q : Query E) (v : Place E) : q.gram.map v = (q.gram.map tr).map (↑) := by
  ext
  exact place_eq_tr h1 v _

/-- Over a field of degree one, deg ℤ w = -(1/2) log h(w, w). -/
theorem deg_span {ι : Type} [Fintype ι] (h : Metric E ι) {w : ι → E} (hw : w ≠ 0) (v : Place E) :
    h.degree (.span (𝓞 E) {w}) = -(1 / 2) * Real.log (h.squaredNormAt v w) := by
  have e (v' : Place E) : v' = v := RingHom.ext fun x => (place_eq_tr h1 v' x).trans (place_eq_tr h1 v x).symm
  rw [← idealLine_one, h.deg_idealLine one_ne_zero hw, ← h.normAt_sq, Real.log_pow]
  simp [fun v' => congrArg (h.normAt · w) (e v')]

theorem sqAt_eq_val {ι : Type} [Fintype ι] {h : Metric E ι} {T : Matrix ι ι E} (hT : h.Over T) (γ : Matrix ι (Fin 2) E)
    (v : Place E) (z : Fin 2 → ℤ) :
    h.squaredNormAt v (γ *ᵥ fun i => z i) = (val ((γᵀ * T * γ).map tr) z z : ℚ) := by
  rw [hT.squaredNormAt_eq, ← form_pull, cast_val]
  simp [val, dotProduct, mulVec, ← place_eq_tr h1 v]

theorem posDef_gram (q : Query E) : (q.gram.map tr).PosDef :=
  have ⟨v⟩ : Nonempty (Place E) := inferInstance
  Matrix.posDef_map_ratCast_iff.1 (gram_map h1 q v ▸ totPos_gram q.r_pos q.t v)

/-- Proof of Proposition 23.5 (a), the case N = 1: 𝔥 is an integral form with 2 e^(2ϰ) 𝔤 ≤ 𝔥 ≤ 6 e^(2ϰ) 𝔤. -/
theorem roundedForm_spec (q : Query E) (hb : b.IsBasis) (hr : b.Reduced (q.gram.map tr))
    (long : q.x⁻¹ ≤ val (q.gram.map tr) b.1 b.1) {H} (hH : H = (roundedForm (4 * q.x) (q.gram.map tr) b).map (↑)) :
    q.lat.IsIntegralForm H ∧ TotLe (((2 * q.x : ℚ) : E) • q.gram) H ∧ TotLe H (((6 * q.x : ℚ) : E) • q.gram) := by
  have hg : q.gram.IsSymm := isSymm_gram _ _
  have hx : 0 < q.x := one_pos.trans_le q.one_le_x
  have key (z : Fin 2 → ℝ) := roundedForm_le (hg.map _) hb hr hx long z
  have e (v : Place E) : H.map v = (roundedForm (4 * q.x) (q.gram.map tr) b).map (↑) := by ext; simp [hH]
  have symm : H.IsSymm := hH ▸ (isSymm_roundedForm (hg.map _) _).map _
  have lower : TotLe (((2 * q.x : ℚ) : E) • q.gram) H := (q.lat.le_iff_totLe (hg.smul _) symm).1 fun v z _ => by
    rw [map_smul_ringHom, map_ratCast, e, gram_map h1, smul_mulVec, dotProduct_smul]
    exact_mod_cast (key z).1
  refine ⟨HermitianLattice.isIntegralForm_iff.2 ⟨lower.totPos fun v => ?_, fun x hx y hy => ?_⟩, lower,
    (q.lat.le_iff_totLe symm (hg.smul _)).1 fun v z _ => ?_⟩
  · rw [map_smul_ringHom, map_ratCast]
    exact (totPos_gram q.r_pos q.t v).smul (by positivity)
  · rw [Query.lat, mem_plane] at hx hy
    exact hH ▸ IsIntegral.sum _ fun i _ => (hx i).mul
      (IsIntegral.sum (s := .univ) _ fun j _ => (isIntegral_intCast (roundedForm _ _ b i j)).mul (hy j))
  · rw [map_smul_ringHom, map_ratCast, e, gram_map h1, smul_mulVec, dotProduct_smul]
    exact_mod_cast (key z).2

variable [Enc E] [QCoord E] in
/-- Proof of Proposition 23.5 (a), the case N = 1. -/
theorem base_sure (q : Query E) {a₀ : ℚ} (ha : 6 ≤ a₀) : (base q).Sure ⊤ (q.Correct a₀) := by
  refine (gaussReduce_sure (posDef_gram h1 q)).bind fun b ⟨hb, hr⟩ => ?_
  split_ifs with h <;> refine .step ?_
  · have h0 : (fun i => (b.1 i : E)) ≠ 0 := fun e => hb.fst_ne_zero (funext fun i => by simpa using congrFun e i)
    obtain ⟨v⟩ : Nonempty (Place E) := inferInstance
    have e := sqAt_eq_val (h := q.lat.metric) h1 (plane_over q.r_pos q.t) 1 v b.1
    simp only [one_mulVec, transpose_one, Matrix.one_mul, Matrix.mul_one] at e
    have short : q.lat.metric.squaredNormAt v (fun i => (b.1 i : E)) < (q.x : ℝ)⁻¹ := e.trans_lt (mod_cast h)
    refine ⟨finrank_span_singleton h0, ?_⟩
    calc q.kappa = -(1 / 2) * Real.log (q.x : ℝ)⁻¹ := by
          rw [Real.log_inv, Query.kappa]
          ring
      _ < -(1 / 2) * Real.log (q.lat.metric.squaredNormAt v fun i => b.1 i) :=
          mul_lt_mul_of_neg_left (Real.log_lt_log (q.lat.metric.squaredNormAt_pos v h0) short) (by norm_num)
      _ = _ := ((congrArg _ (cut_span_fst _ hb)).trans (deg_span h1 _ h0 v)).symm
  · obtain ⟨integral, lower, upper⟩ := roundedForm_spec h1 q hb hr (not_lt.1 h) rfl
    have pos := totPos_gram q.r_pos q.t
    have one_le := q.one_le_x
    exact ⟨integral, (pos.smul_mono (by linarith)).trans lower, upper.trans (pos.smul_mono (by gcongr))⟩

end Base

/-! ## The rank-two algorithm over ℤ runs in polynomial time (proof of Lemma 23.6, Step 1, the case N = 1) -/

section BaseTime

variable {Γ : Ctx} {b : Γ.ι → Pair}

derive_poly val given (K := ℚ)
derive_poly roundedForm

private theorem poly_cast : Poly (Γ.all fun _ => ℤ) fun p => (p.2.1 : EN 0) := .ring_intCast (.en_one (.const _)) .var

variable {ans : AllowedAnswers SamplingAndCoins} {G : Γ.ι → Matrix (Fin 2) (Fin 2) ℚ}

private theorem feas_gaussRound (hG : Poly Γ G) (hb : Poly Γ b) :
    Feas Γ (fun _ => ans) fun i => gaussRound (G i) (b i) := by
  have hx : Poly Γ fun i => val (G i) (b i).1 (b i).1 := val.poly hG hb.fst hb.fst
  exact .bind (.step _ (by poly)) (.pure (by poly))

/-- Steps 2 and 3. -/
private theorem feas_answer {q : Γ.ι → Query (EN 0)} (hq : Poly Γ q) (hG : Poly Γ G) (hb : Poly Γ b) :
    Feas Γ (fun _ => ans) fun i =>
      (if val (G i) (b i).1 (b i).1 < (q i).x⁻¹ then
        Alg.step [23, 4, 1, 2] (.inr (Submodule.span (EN 0) {fun j => ((b i).1 j : EN 0)}))
      else Alg.step [23, 4, 1, 3] (.inl ((roundedForm (4 * (q i).x) (G i) (b i)).map (↑))) :
        Alg SamplingAndCoins (Answer (EN 0))) := by
  have line := Poly.data_hold hq.query_degree .const (.standard hq.query_degree)
    (.span_singleton (.en_one (.const _)) (hb.fst.fun_map (φ := fun _ => (Int.cast : ℤ → EN 0)) poly_cast))
  have form := (roundedForm.poly ((Poly.const 4).rat_mul (Query.poly_x hq)) hG hb).matrix_map
    (φ := fun _ => (Int.cast : ℤ → EN 0)) poly_cast
  exact .ite (by poly) (.step _ (.inr line.weakenSub)) (.step _ (.inl form.weakenSub))

end BaseTime

/-! ## The end of Step 1 of the proof of Lemma 23.6: the number of exchanges and the sizes in Gauss's algorithm -/

variable {G : Matrix (Fin 2) (Fin 2) ℚ} {β : ℕ}

private theorem le_two_pow (hβ : bits G ≤ β) (i j) : G i j ≤ 2 ^ β :=
  (le_abs_self _).trans ((abs_lt_two_pow_bits _).le.trans
    (pow_le_pow_right₀ one_le_two ((Nat.sub_le ..).trans ((bits_entry_le G i j).trans hβ))))

/-- Proof of Lemma 23.6, Step 1: the values of 𝔤 at the nonzero vectors are at least 2^(-β'). They are positive, and
their denominators divide the product of the denominators of the entries. -/
theorem inv_two_pow_le_val (hG : G.PosDef) (hβ : bits G ≤ β) (x : Fin 2 → ℤ) (hx : x ≠ 0) : (2 ^ β)⁻¹ ≤ val G x x := by
  have den (i j) : (G i j).den ≤ 2 ^ bits (G i j) :=
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..))
  have hd : (G 0 0).den * (G 0 1).den * ((G 1 0).den * (G 1 1).den) ≤ 2 ^ β := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul (den ..) (den ..)) (Nat.mul_le_mul (den ..) (den ..))).trans ?_
    rw [← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (le_trans (by simp [bits_matrix]) hβ)
  have integral : ∃ z : ℤ, ((G 0 0).den * (G 0 1).den * ((G 1 0).den * (G 1 1).den) : ℕ) * val G x x = z := by
    refine ⟨x 0 * x 0 * (G 0 0).num * (G 0 1).den * (G 1 0).den * (G 1 1).den +
      x 0 * x 1 * (G 0 0).den * (G 0 1).num * (G 1 0).den * (G 1 1).den +
      x 1 * x 0 * (G 0 0).den * (G 0 1).den * (G 1 0).num * (G 1 1).den +
      x 1 * x 1 * (G 0 0).den * (G 0 1).den * (G 1 0).den * (G 1 1).num, ?_⟩
    push_cast
    simp only [← Rat.mul_den_eq_num, val, dotProduct, mulVec, Fin.sum_univ_two]
    ring
  exact (inv_anti₀ (by positivity) (mod_cast hd)).trans (inv_le_of_mul_int (by positivity) (val_pos hG x hx) integral)

private theorem val_start (hβ : bits G ≤ β) : val G ![1, 0] ![1, 0] ≤ 3 ^ (2 * β) * (2 ^ β)⁻¹ :=
  calc _ = G 0 0 := by simp [val, mulVec, dotProduct]
    _ ≤ 2 ^ β := le_two_pow hβ 0 0
    _ ≤ _ := by logs

/-- Proof of Lemma 23.6, Step 1: there are O(β') exchanges. -/
theorem exchanges_le (hG : G.PosDef) (hβ : bits G ≤ β) {j : ℕ}
    (h : ∀ i < j, ((gaussPass G)^[i] (![1, 0], ![0, 1])).Exchanges G) : j ≤ 2 * β + 1 :=
  le_of_exchanges (isHermitian_iff_isSymm.1 hG.1) (by positivity) (inv_two_pow_le_val hG hβ) isBasis_start
    (val_start hβ) h

/-- Proof of Lemma 23.6, Step 1: max_i 𝔤(b_i, b_i) does not increase. -/
theorem val_iterate_le (hG : G.PosDef) (l : ℕ) : let b := (gaussPass G)^[l] (![1, 0], ![0, 1])
    max (val G b.1 b.1) (val G b.2 b.2) ≤ max (G 0 0) (G 1 1) :=
  max_le_iff.2 (Function.Iterate.rec (fun b : Pair => b.IsBasis ∧ val G b.1 b.1 ≤ _ ∧ val G b.2 b.2 ≤ _)
    ⟨isBasis_start, by simp [val, mulVec, dotProduct], by simp [val, mulVec, dotProduct]⟩ (fun b h => ⟨h.1.gaussPass,
      val_gaussPass_le (isHermitian_iff_isSymm.1 hG.1) (val_pos hG _ h.1.fst_ne_zero) h.2.1 h.2.2⟩) l).2

/-- The coordinates of a vector that is not longer than the unit vectors, by Lemma C.1 (b). -/
private theorem abs_le_of_val_le {m : ℕ} (hG : G.PosDef) (ht : Ht m G) {x : Fin 2 → ℤ}
    (hx : val G x x ≤ max (G 0 0) (G 1 1)) (j) : |x j| ≤ 2 ^ (2 * (2 * (m + 2)) + m) := by
  have entry (k) : G k k ≤ 2 ^ m := (le_abs_self _).trans (ht.abs_le k k)
  have value : ((val G x x : ℚ) : ℝ) ≤ 2 ^ m := by
    simpa using (Rat.cast_le (K := ℝ)).2 (hx.trans (max_le (entry 0) (entry 1)))
  have eigen := (ht.eigen_ge hG fun k => x k).trans ((cast_val x x).ge.trans value)
  rw [inv_mul_le_iff₀ (by positivity), ← pow_add, Fintype.card_fin] at eigen
  have square : (x j : ℝ) * x j ≤ (fun k => (x k : ℝ)) ⬝ᵥ fun k => x k :=
    Finset.single_le_sum (f := fun k => (x k : ℝ) * x k) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
  exact (Int.natCast_natAbs _ ▸ Int.natAbs_le_self_sq (x j)).trans ((sq _).trans_le (mod_cast square.trans eigen))

section
variable {Γ : Ctx} {G : Γ.ι → Matrix (Fin 2) (Fin 2) ℚ} (hG : Poly Γ G) (hp : ∀ i, (G i).PosDef)
include hG hp

/-- Proof of Lemma 23.6, Step 1: the bases have poly(β') bits. -/
theorem small_gauss : Small Γ (fun _ => Pair) fun i b => ∃ l, b = (gaussPass (G i))^[l] (![1, 0], ![0, 1]) := by
  have vectors := Small.finPi (Γ := Γ) (.const 2)
    (.int_abs_le_two_pow (n := fun i => 2 * (2 * (leafCount (G i) + 2)) + leafCount (G i)) (by poly))
  refine (vectors.prod vectors).mono ?_
  rintro i _ ⟨l, rfl⟩
  exact (max_le_iff.1 (val_iterate_le (hp i) l)).imp (abs_le_of_val_le (hp i) (.of_leafCount _))
    (abs_le_of_val_le (hp i) (.of_leafCount _))

end

/-- The Gram matrix of an input of RankTwo_1 is as in these lemmas. -/
theorem gram_spec (q : Query (EN 0)) : (q.gram.map tr).PosDef ∧ bits (q.gram.map tr) ≤ q.bits := by
  have h1 := finrank_EN 0
  refine ⟨posDef_gram h1 q,
    le_trans (le_of_eq ?_) ((Nat.le_add_left ..).trans (Nat.le_add_right ..) : bits q.gram ≤ q.bits)⟩
  have bits_tr (x : EN 0) : bits (tr x) = bits x :=
    ((bits_en x).trans ((Fin.sum_univ_one _).trans (by simp [coord_eq_tr, thetaSq]))).symm
  simp only [bits_matrix, map_apply, bits_tr]

/-- Proof of Lemma 23.6, Step 1: on an input of at most β' bits the loop of RankTwo_1 has O(β') rounds. -/
theorem base_rounds (q : Query (EN 0)) (hβ : q.bits ≤ β) (L : Laws SamplingAndCoins) :
    (base q).events L ≤ 2 * β + 3 := by
  refine (events_base q L).trans_le
    ((wp_gaussRound fun _ => exchanges_le (gram_spec q).1 ((gram_spec q).2.trans hβ)).trans ?_)
  push_cast
  rw [mul_one, add_assoc]
  gcongr
  norm_num

/-- Proof of Lemma 23.6, Step 1: in RankTwo_1 all numbers have poly(β') bits, as they are formed from the bases
(`small_gauss`) in polynomial time. -/
theorem feas_base {Γ : Ctx} {ans : AllowedAnswers SamplingAndCoins} {q : Γ.ι → Query (EN 0)} (hq : Poly Γ q) :
    Feas Γ (fun _ => ans) fun i => base (q i) := by
  have hG : Poly Γ fun i => (q i).gram.map tr := hq.query_gram.matrix_map (φ := fun _ => tr) (.en_tr .var)
  have small := small_gauss hG fun i => (gram_spec (q i)).1
  refine .bind (.loop (.const _) (feas_gaussRound hG.weaken .var) (small.mono fun i b hb => ?_))
    (feas_answer hq.weaken hG.weaken .var)
  refine hb.inv (I := fun b => ∃ l, b = _^[l] _) ⟨0, rfl⟩ fun b b' ⟨l, e⟩ o => ?_
  simp only [gaussRound, bind_eq, out_bind, out_step, exists_eq_left, pure_eq, out_pure] at o
  rw [round_eq] at o
  split_ifs at o
  exact ⟨l + 1, by rw [Function.iterate_succ_apply', ← e, Sum.inl.inj o]⟩

end QL.RankTwo
