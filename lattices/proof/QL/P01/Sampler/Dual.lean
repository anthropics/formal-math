/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sampler.Gather
import QL.Data.Matrix.Det
public import QL.Data.Matrix.Basic
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Poly.Tactic.Reuse.Keep
import QL.LinAlg.Gram.Schmidt
import QL.Poly.Tactic.Enc.Derive
import QL.Gauss.Form.SamplingInstance

/-! # Short dual vectors and the Gaussian sampler over the sampler of Proposition 7.3 -/

public section

namespace QL.Sampler

open Matrix Alg
open scoped ENNReal Real

/-! ## Proposition 7.5 -/

section
variable {even : Bool} {m : ℕ} {G X : Matrix (Fin m) (Fin m) ℤ} {ε : ℚ} (hm : 1 ≤ m) (hG : Matrix.PosDef G)
include hm

/-- The calls that `dualBy even G ε` makes: those of Proposition 7.4 for `a b` and a full-rank set that is not longer
than the dual basis. -/
@[expose] def IsRoundDrawBy (even : Bool) (G : Matrix (Fin m) (Fin m) ℤ) (q : Draw) : Prop :=
  ∃ X, X.det ≠ 0 ∧ (12 * m) ^ 2 < normSq G X ∧ normSq G X ≤ normSq G 1 ∧
    q = shapeDraw ((factorBy even G X : ℤ) • G) X (widthSq m)

include hG in
theorem IsRoundDrawBy.valid {q : Draw} (h : IsRoundDrawBy even G q) : q.Valid := by
  obtain ⟨X, det, long, -, rfl⟩ := h
  have : NeZero m := ⟨by omega⟩
  exact shape_spec.valid hm (isForm_smul hG (factor_pos (by simpa))) (by simpa using isShortDual_factor det (by simpa))

/-- Proof of 7.5, Step 1. With the even factor of Proposition 38.2 (b): `ℓ_{i+1} ≤ 6 m √(2 a)`, which is at most
`ℓ_i/√2` or at most `6 √2 m ≤ 12 m`. -/
private theorem out_shape {X'} (h : (12 * m) ^ 2 < normSq G X)
    (o : (shape ((factorBy even G X : ℤ) • G) X ε).Out ⊤ (some X')) :
    X'.det ≠ 0 ∧ (normSq G X' ≤ normSq G X / 2 ∨ normSq G X' ≤ (12 * m) ^ 2) := by
  have : NeZero m := ⟨by omega⟩
  have short : IsShortDual ((factorBy even G X : ℤ) • G) X' ((6 * m) ^ 2) := shape_spec.sure hm _ o _ rfl
  refine ⟨short.det_ne, ?_⟩
  cases even
  · exact .inl (normSq_next_le (by simpa) (by simpa using short))
  have next : normSq G X' ≤ (6 * m) ^ 2 * factorBy true G X := by
    simpa using normSq_next_le_factor (X' := X') (factor_pos (even := true) (X := X) (by simpa)) (by simpa using short)
  refine (le_or_gt (2 * (12 * m : ℚ) ^ 2) (normSq G X)).imp (fun large => ?_) fun small => ?_
  · grw [next, even_factor_le (by simpa using large), Fintype.card_fin]
    exact le_of_eq (by field_simp; ring)
  · rw [even_factor_eq (by simpa using h) (by simpa using small)] at next
    push_cast at next
    linarith [sq_nonneg (m : ℚ)]

/-- The set `X_i` at the beginning of a round, with `ℓ_i²`. -/
private structure State (G : Matrix (Fin m) (Fin m) ℤ) (x : Matrix (Fin m) (Fin m) ℤ × ℚ) : Prop where
  det : x.1.det ≠ 0
  norm : x.2 = normSq G x.1
  long : (12 * m) ^ 2 < normSq G x.1
  le : normSq G x.1 ≤ normSq G 1

variable {x : Matrix (Fin m) (Fin m) ℤ × ℚ}

omit hm in
private theorem State.factor (h : State G x) : factorOf even m x.2 = factorBy even G x.1 := by
  rw [factorBy, Fintype.card_fin, h.norm]

omit hm in
private theorem State.start (long : ¬normSq G 1 ≤ (12 * m) ^ 2) : State G (1, normSq G 1) :=
  ⟨by simp, rfl, not_le.1 long, le_rfl⟩

/-- Proof of 7.5, Step 2: `ℓ_i² ≤ ℓ₀² ≤ 2^k`. -/
private theorem State.le_pow (h : State G x) : normSq G x.1 ≤ 2 ^ Sampler.rounds G := by
  have : (1 : ℚ) ≤ m := by exact_mod_cast hm
  exact h.le.trans (normSq_one_le (by nlinarith [h.long, h.le]))

private theorem abides_round (h : State G x) : (roundBy even G (ratM G)⁻¹ ε x).Abides ⊤ (IsRoundDrawBy even G)
    (Sum.elim (State G) fun o => ∀ X ∈ o, IsShortDual G X ((12 * m) ^ 2)) := by
  refine .step_bind ?_
  rw [h.factor]
  refine (Abides.of_asks (shape_spec.asks.mono fun _ e => ⟨x.1, h.det, h.long, h.le, e⟩)).bind ?_
  rintro (_ | Y) o
  · exact .pure nofun
  have next := out_shape hm h.long o
  refine .step_bind (.pure ?_)
  split_ifs with short
  · rintro _ ⟨⟩
    exact ⟨next.1, (normSq_le_iff (by positivity)).1 short⟩
  · exact ⟨next.1, rfl, not_le.1 short,
      by linarith [next.2.resolve_right short, h.le, h.long, sq_nonneg (12 * m : ℚ)]⟩

/-- Proof of 7.5: the calls, and every output other than "failure". -/
private theorem abides_dual :
    (dualBy even G ε).Abides ⊤ (IsRoundDrawBy even G) fun o => ∀ X ∈ o, IsShortDual G X ((12 * m) ^ 2) := by
  refine .step_bind (.step_bind (.step_bind (.ite (fun short => .pure ?_) fun long =>
    .step_bind (.loop _ (State.start long) fun _ => abides_round hm))))
  rintro _ ⟨⟩
  exact ⟨by simp, (normSq_le_iff (by positivity)).1 short⟩

/-- Proof of 7.5, Step 2: at most `k` rounds, each of which adds at most `T`. -/
private theorem wp_dual_le {E : Fn drawSig} (hE : E.Good ⊤) {τ T : ℝ≥0∞} {f : Option _ → ℝ≥0∞}
    (hf : ∀ X, f (some X) = 0) (h : ∀ X, X.det ≠ 0 → (12 * m) ^ 2 < normSq G X → normSq G X ≤ normSq G 1 →
      τ + (shape ((factorBy even G X : ℤ) • G) X (ε / Sampler.rounds G)).wp E τ f ≤ T) :
    (dualBy even G ε).wp E τ f ≤ τ + Sampler.rounds G * T := by
  unfold Sampler.rounds at h ⊢
  simp only [dualBy, bind_eq, pure_eq, wp_bind, wp_step, show normBy (ratM G)⁻¹ 1 = normSq G 1 from rfl]
  split_ifs with short
  · simp [hf]
  rw [wp_bind, wp_step]
  refine (wp_loop_le_of_inv hE (State G) (fun x => Nat.clog 2 ⌈normSq G x.1⌉₊ * T) (.start short)
    (fun _ _ h => (abides_round hm h).sure _) fun x hx => ?_).trans le_add_self
  have one_le : (1 : ℚ) ≤ m := by exact_mod_cast hm
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.2 (Nat.clog_pos one_lt_two (Nat.lt_ceil.2 (show (1 : ℕ) < normSq G x.1 by
    push_cast; nlinarith [hx.long])))
  have norm_le := Nat.ceil_le.1 ((Nat.clog_le_iff_le_pow one_lt_two).1 hk.le)
  simp only [roundBy, bind_eq, pure_eq, wp_bind, wp_step, hx.factor, hk]
  grw [wp_le_add (c := k * T) (g := f) hE, add_left_comm, h x.1 hx.det hx.long hx.le, Nat.cast_add_one, add_one_mul]
  rintro (_ | Y) o
  · exact le_add_self
  · simp only [Option.elim_some, wp_bind, wp_step, wp_pure]
    split_ifs with last
    · simp [hf]
    · simp only [Sum.elim_inl, hf, add_zero]
      have halved : normSq G Y ≤ normSq G x.1 / 2 := (out_shape hm hx.long o).2.resolve_right last
      gcongr
      refine (Nat.clog_le_iff_le_pow one_lt_two).2 (Nat.ceil_le.2 ?_)
      push_cast [pow_succ] at norm_le ⊢
      linarith

end

section
variable {Γ : Ctx} {m : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ} {ε : Γ.ι → ℚ} {c : ℕ}
  (hm : PolyU Γ m) (hG : Poly Γ G)

private theorem diag_le {m b : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} (h : Ht b G) (k) : G k k ≤ 2 ^ b :=
  (le_abs_self _).trans (ht_int.1 h k k)

include hm hG

variable {even : Bool}

private theorem feas_round {x : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ × ℚ} (hε : Poly Γ ε) (hx : Poly Γ x)
    (inverse : Poly Γ fun i => (ratM (G i))⁻¹) (pos : ∀ i, 1 ≤ m i) (form : ∀ i, Matrix.PosDef (G i))
    (state : ∀ i, State (G i) (x i)) (low : Low Γ G) :
    Feas Γ (fun _ => drawAns c) fun i => roundBy even (G i) (ratM (G i))⁻¹ (ε i) (x i) := by
  obtain ⟨b, hb, ht⟩ := low
  have hk := un_rounds hG
  have fac i : 0 < factorOf even (m i) (x i).2 ∧ factorOf even (m i) (x i).2 ≤ 2 ^ Sampler.rounds (G i) := by
    have : NeZero (m i) := ⟨Nat.ne_of_gt (pos _)⟩
    have one_le : (1 : ℚ) ≤ m i := by exact_mod_cast pos i
    have long := (state i).long
    rw [(state i).factor]
    refine ⟨factor_pos (by simpa using long), Nat.cast_le (α := ℚ).1 ((factor_le (by simpa using long)).trans ?_)⟩
    rw [Fintype.card_fin, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul (((state i).le_pow (pos i)).trans_eq (by simp)) (by nlinarith) zero_le_two (by positivity)
  have bound : Poly Γ fun i => (12 * m i : ℚ) ^ 2 :=
    ((Poly.const 12).rat_mul hm.toPoly.rat_natCast).rat_pow (.const (UnaryNumber.mk 2))
  refine ((Feas.step _ ((poly_factorOf hm.toPoly hx.snd).resize_small (Small.nat_le_two_pow hk.bd)
    fun i => (fac i).2)).bind (.bind ?_ (.option_elim .var (.pure (.inr .none))
      ((Feas.step _ (poly_normSq_of hG.weaken⁺ inverse.weaken⁺ .var)).bind (.pure (.ite'
        (Poly.var.rat_le bound.weaken⁺) (.inr (.some Poly.var.weaken)) (.inl (Poly.var.weaken.mk .var))))))))
  refine shape_spec.steps hm.weaken (Poly.var.int_natCast.smul_matrix hG.weaken) hx.fst.weaken hε.weaken ?_
    (hk.bd.add hb).weaken ?_
  all_goals
    rintro ⟨i, _, factor⟩
    obtain rfl := out_step.1 factor
  · exact isForm_smul (form _) (fac _).1
  · intro k
    rw [pow_add]
    exact mul_le_mul (mod_cast (fac _).2) (diag_le (ht i) k)
      (form i).diag_pos.le (by positivity)

omit hG in
/-- Proof of 7.5, Step 2: the integers `b(y, e_i)` have absolute value at most `‖y‖ ‖e_i‖`, so polynomially many
bits. -/
private theorem small_rows (form : ∀ i, Matrix.PosDef (G i)) {b : Γ.ι → ℕ} (hb : PBd Γ b) (low : Low Γ G) :
    Small Γ (fun i => Matrix (Fin (m i)) (Fin (m i)) ℤ) fun i X => ∀ j, dualSq (G i) (X j) ≤ 2 ^ b i := by
  obtain ⟨_, ha, ht⟩ := low
  refine (Small.matrix (.fin hm) (.fin hm) (.int_abs_le_two_pow (hb.add ha))).mono fun i X h j k => ?_
  have square := (sq_le_dualSq_mul (form i) (X j) k).trans
    (mul_le_mul (h j) (Int.cast_le.2 (diag_le (ht i) k)) (Int.cast_nonneg (form i).diag_pos.le) (by positivity))
  rw [pow_add]
  exact (sq_abs (X j k) ▸ Int.le_self_sq _).trans (by exact_mod_cast square)

variable (pos : ∀ i, 1 ≤ m i) (form : ∀ i, Matrix.PosDef (G i))
include pos form

/-- The rounds. -/
private theorem feas_rounds (hε : Poly Γ ε) (low : Low Γ G) (inverse : Poly Γ fun i => (ratM (G i))⁻¹)
    (start : Poly Γ fun i => (1 : Matrix (Fin (m i)) (Fin (m i)) ℤ)) (norm : Poly Γ fun i => normSq (G i) 1)
    (long : ∀ i, ¬normSq (G i) 1 ≤ (12 * m i) ^ 2) : Feas Γ (fun _ => drawAns c) fun i =>
      (Alg.step [7, 5, 3] (Sampler.rounds (G i))).bind fun k =>
        loop (roundBy even (G i) (ratM (G i))⁻¹ (ε i / k)) (1, normSq (G i) 1) := by
  have hk := un_rounds hG
  have state i x (r : Reach (drawAns c) (roundBy even (G i) (ratM (G i))⁻¹ (ε i / Sampler.rounds (G i)))
      (1, normSq (G i) 1) x) : State (G i) x :=
    Reach.inv (ans := ⊤) (r.mono (fun _ _ => Out.mono fun _ _ _ => trivial) _ _) (.start (long i))
      fun _ _ h => (abides_round (pos i) h).sure _
  have sets := (small_rows hm form hk.bd low).image (f := fun i X => (X, normSq (G i) X))
    (Poly.var.mk (poly_normSq hG.weaken .var))
  keep count : Poly Γ fun i => Sampler.rounds (G i) :=
    PolyU.toPoly (((Poly.const 2).un_clog norm.rat_natCeil).resize hk.2)
  exact .loop (start.mk norm)
    (feas_round hm.weaken hG.weaken (hε.rat_div count.rat_natCast).weaken .var inverse.weaken (pos ·.1)
      (form ·.1) (fun p => state _ _ p.2.2) (low.le Ctx.Le.refl.ext))
    (sets.mono fun i x r => ⟨x.1, fun j => (dualSq_le_normSq j).trans ((state i x r).le_pow (pos i)),
      Prod.ext rfl (state i x r).norm⟩)

/-- The steps and the bit lengths. -/
private theorem feas_dual (hε : Poly Γ ε) (low : Low Γ G) :
    Feas Γ (fun _ => drawAns c) fun i => dualBy even (G i) (ε i) := by
  keep start : Poly Γ fun i => (1 : Matrix (Fin (m i)) (Fin (m i)) ℤ) := (Poly.const 1).matrix_one (.fin hm)
  keep inverse : Poly Γ fun i => (ratM (G i))⁻¹ := (poly_ratM hG).matrix_inv
  keep norm := poly_normSq_of hG inverse start
  refine .ite (norm.rat_le (((Poly.const 12).rat_mul hm.toPoly.rat_natCast).rat_pow (.const (UnaryNumber.mk 2))))
    (.pure (.some start.weakenSub)) (feas_rounds hm.weakenSub hG.weakenSub (pos ·.1) (form ·.1) hε.weakenSub
      (low.le Ctx.Le.refl.sub) inverse.weakenSub start.weakenSub norm.weakenSub (·.2))

end

/-- Corollary 1.5 (a), Proposition 7.5: a full-rank set of norm at most `12 m` has polynomially many bits. -/
theorem small_short {Γ : Ctx} {m : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ} (hG : Poly Γ G)
    (form : ∀ i, Matrix.PosDef (G i)) (hm : PolyU Γ m := hG.enum_of_matrix.un) (low : Low Γ G := .of_poly hG) :
    Small Γ (fun i => Matrix (Fin (m i)) (Fin (m i)) ℤ) fun i X => IsShortDual (G i) X ((12 * m i) ^ 2) :=
  (small_rows hm form ((hm.bd.lg.add (.const 4)).mul (.const 2)) low).mono fun i X h j => (h.short j).trans <| by
    have : (m i : ℚ) ≤ 2 ^ (m i).size := mod_cast (m i).lt_size_self.le
    rw [pow_mul, pow_add]
    exact pow_le_pow_left₀ (by positivity) (by linarith [(m i).cast_nonneg (α := ℚ)]) 2

/-- The assertions of Proposition 7.5 on the algorithm that calls the circuit of Proposition 7.3, also for the even
factor of Proposition 38.2 (b). -/
structure Shortening : Prop where
  /-- every output other than "failure" -/
  sure : ∀ {even m} {G : Matrix (Fin m) (Fin m) ℤ} {ε}, 1 ≤ m →
    Sure ⊤ (dualBy even G ε) fun o => ∀ X ∈ o, IsShortDual G X ((12 * m) ^ 2)
  /-- the probability of "failure" -/
  prob : ∀ {even m} {G : Matrix (Fin m) (Fin m) ℤ} {ε : ℚ}, 1 ≤ m → Matrix.PosDef G → 0 < ε → ε ≤ 1 / 2 →
    (dualBy even G ε).prob drawLaws (· = none) ≤ .ofReal ε
  /-- the calls -/
  asks : ∀ {even m} {G : Matrix (Fin m) (Fin m) ℤ} {ε}, 1 ≤ m → Asks ⊤ (dualBy even G ε) (IsRoundDrawBy even G)
  /-- the number of rounds and calls, for every oracle -/
  calls : ∀ {even m} {G : Matrix (Fin m) (Fin m) ℤ} {ε}, 1 ≤ m → ∀ (L : Laws drawSig) {p : Draw → ℝ≥0∞} {T : ℝ≥0∞},
    (∀ q, IsRoundDrawBy even G q → p q ≤ T) → ∀ τ, (dualBy even G ε).wp (L.fn p) τ 0 ≤
      τ + Sampler.rounds G * (2 * τ + (m * blockLen m (ε / Sampler.rounds G) : ℕ) * (τ + T))
  /-- the further steps and the bit lengths, given a bound for the height of `G` -/
  steps : ∀ {Γ : Ctx} {even} {m : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ} {ε : Γ.ι → ℚ} {c}, PolyU Γ m →
    Poly Γ G → (∀ i, 1 ≤ m i) → (∀ i, Matrix.PosDef (G i)) → Poly Γ ε → Low Γ G →
    Feas Γ (fun _ => drawAns c) fun i => dualBy even (G i) (ε i)

/-- Proposition 7.5. -/
theorem dual_spec : Shortening where
  sure hm := (abides_dual hm).sure
  prob {even m G ε} hm hG h0 h1 := by
    have : NeZero m := ⟨by omega⟩
    refine (wp_dual_le hm (drawLaws.good_top 0) (T := .ofReal (ε / Sampler.rounds G : ℚ)) (by simp)
      fun X det long le => ?_).trans ?_
    · have one_le : (1 : ℚ) ≤ m := by exact_mod_cast hm
      have rounds_pos : (1 : ℚ) ≤ Sampler.rounds G := Nat.one_le_cast.2 (Nat.clog_pos one_lt_two (Nat.lt_ceil.2 (by
        push_cast; nlinarith)))
      exact (zero_add _).le.trans (shape_spec.prob hm (isForm_smul hG (factor_pos (by simpa)))
        (by simpa using isShortDual_factor det (by simpa)) (by positivity) ((div_le_self h0.le rounds_pos).trans h1))
    · rw [zero_add, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      push_cast
      exact ENNReal.ofReal_le_ofReal
        (by rw [mul_div_left_comm]; exact mul_le_of_le_one_right (by positivity) (div_self_le_one _))
  asks hm := (abides_dual hm).asks
  calls hm L p _ hp τ := by
    refine wp_dual_le hm (L.good_top p) (fun _ => rfl) fun X det long le => ?_
    grw [shape_spec.calls, hp _ ⟨X, det, long, le, rfl⟩, two_mul, add_assoc]
  steps hm hG pos form hε low := feas_dual hm hG pos form hε low

/-! ## Theorem 1.4 (a) -/

/-- The assertions of Theorem 1.4 (a) and Corollary 1.5 (a) on the algorithm that calls the circuit of
Proposition 7.3. -/
structure Preparing : Prop where
  /-- every output -/
  sure : ∀ {even m} {G : Matrix (Fin m) (Fin m) ℤ}, 1 ≤ m →
    Sure ⊤ (prepareBy even G) fun X => IsShortDual G X ((12 * m) ^ 2)
  /-- the calls -/
  asks : ∀ {even m} {G : Matrix (Fin m) (Fin m) ℤ}, 1 ≤ m → Asks ⊤ (prepareBy even G) (IsRoundDrawBy even G)
  /-- the expected number of executions is at most two -/
  calls : ∀ {even m} {G : Matrix (Fin m) (Fin m) ℤ}, 1 ≤ m → Matrix.PosDef G → ∀ {L : Laws drawSig},
    (∀ q, L q ⊆ drawLaws q) →
    ∀ {p : Draw → ℝ≥0∞} {T : ℝ≥0∞}, (∀ q, IsRoundDrawBy even G q → p q ≤ T) → ∀ τ, (prepareBy even G).wp (L.fn p) τ 0 ≤
      2 * (2 * τ + Sampler.rounds G * (2 * τ + (m * blockLen m (1 / 2 / Sampler.rounds G) : ℕ) * (τ + T)))
  /-- the further steps; the auxiliary data have polynomially many bits -/
  steps : ∀ {Γ : Ctx} {even} {m : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ} {c}, PolyU Γ m → Poly Γ G →
    (∀ i, 1 ≤ m i) → (∀ i, Matrix.PosDef (G i)) → Low Γ G → Feas Γ (fun _ => drawAns c) fun i => prepareBy even (G i)

/-- Theorem 1.4 (a); this is `𝒜₀` in Corollary 1.5 (a). -/
theorem prepare_spec : Preparing := by
  have sure {even m} {G : Matrix (Fin m) (Fin m) ℤ} (hm : 1 ≤ m) :
      Sure ⊤ (prepareBy even G) fun X => IsShortDual G X ((12 * m) ^ 2) :=
    .retry fun _ o => dual_spec.sure hm _ o _ rfl
  refine ⟨sure, fun hm => (dual_spec.asks hm).retry, fun {even _ _} hm hG L hL p T hp τ => ?_,
    fun hm hG pos form low => ?_⟩
  · have fails := (wp_mono_laws hL le_rfl le_rfl).trans
      ((dual_spec.prob (even := even) hm hG one_half_pos le_rfl).trans_eq
        (show _ = 2⁻¹ by simp [ENNReal.ofReal_inv_of_pos]))
    refine (wp_retry_le_of_prob (y := 0) (dual_spec.calls hm L hp τ) fails ?_ fun _ _ => le_rfl).trans_eq (add_zero _)
    rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, ← add_assoc τ, ← two_mul,
      ← two_mul]
  · exact (dual_spec.steps hm hG pos form (.const _) low).retry.resize_sure (small_short hG form hm low)
      fun i => (sure (pos i)).of_top

/-- The expected number of calls and rounds is polynomial. -/
theorem pbd_events {Γ : Ctx} {m : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ} (hm : PolyU Γ m)
    (hG : Poly Γ G) : PBd Γ fun i =>
    2 * (2 + Sampler.rounds (G i) * (2 + m i * blockLen (m i) (1 / 2 / Sampler.rounds (G i)) * 2)) := by poly

/-! ## The Gaussian sampler over the sampler of Proposition 7.3 (Theorem 1.4(c), Corollary 1.5, Lemma 9.6(c)) -/

section
/-- The call in Theorem 1.4 (c). -/
@[expose] def gaussDraw {m : ℕ} (G X : Matrix (Fin m) (Fin m) ℤ) (Sg : Matrix (Fin m) (Fin m) ℚ) (c : Fin m → ℚ)
    (ε : ℚ) : Draw := ⟨m, G, ratM G * Sg, X, ratM G *ᵥ c, 1, ε⟩

/-- The call of `𝒜₁` for a sampling instance. -/
@[expose] noncomputable def instDraw (I : SamplingInstance) (X : Matrix (Fin I.D) (Fin I.D) ℤ) : Draw :=
  gaussDraw I.b X ((ratM I.b)⁻¹ * I.S) ((ratM I.b)⁻¹ *ᵥ I.c) I.eps

variable {m : ℕ} {G X : Matrix (Fin m) (Fin m) ℤ} {Sg : Matrix (Fin m) (Fin m) ℚ} {c : Fin m → ℚ} {ε : ℚ}

theorem cast_mul : (ratM G * Sg).map (Rat.cast : ℚ → ℝ) = realM G * Sg.map (↑) := by
  ext; simp [mul_apply]

private theorem law_eq :
    (gaussDraw G X Sg c ε).law = dualLaw ((ratM G * Sg).map (↑)) fun i => ((ratM G *ᵥ c) i : ℚ) :=
  congrArg (fun S : Matrix (Fin m) (Fin m) ℚ => dualLaw (S.map (↑)) _) (one_smul ..)

end

/-- The assertions of Theorem 1.4 (c) on the algorithm, one call of the circuit of Proposition 7.3. That `Σ` is positive
definite and symmetric for `b` says that `G Σ` is positive definite. -/
structure GaussSpec : Prop where
  /-- the hypotheses of Proposition 7.3 hold -/
  valid : ∀ {m} {G X : Matrix (Fin m) (Fin m) ℤ} {Sg c} {ε : ℚ}, 1 ≤ m → Matrix.PosDef G →
    IsShortDual G X ((12 * m) ^ 2) →
    (ratM G * Sg).PosDef → 0 < ε → ε ≤ 1 / 2 → WidthCond (Sg.map (↑)) ε → (gaussDraw G X Sg c ε).Valid
  /-- the distribution that the answer is within `ε` of is `D_{Λ♯,√Σ,c}` -/
  law : ∀ {m} {G X : Matrix (Fin m) (Fin m) ℤ} {Sg c ε}, Matrix.PosDef G → (ratM G * Sg).PosDef →
    (gaussDraw G X Sg c ε).law = (sharpLaw (realM G) (Sg.map (↑)) fun i => c i).map ints

/-- Theorem 1.4 (c); this is `𝒜₁` in Corollary 1.5 (b). The law is by Lemma 7.1 (a) for `A = Σ⁻¹` and `s = 1`; the
center is `Σ⁻¹ c`, with `⟨Σ⁻¹ c, e_i⟩ = b(c, e_i)`. -/
theorem gauss_spec : GaussSpec where
  valid hm hG hX hS h0 h1 hw := by
    have width := (widthCond_iff (posDef_realM hG) (cast_mul ▸ Matrix.posDef_map_ratCast_iff.2 hS) (Rat.cast_pos.2 h0)
      (by simpa using Rat.cast_le (K := ℝ).2 h1)).1 hw
    refine ⟨hm, hG, hS, hX, one_pos, h0, h1, ?_⟩
    simpa only [gaussDraw, cast_mul, Rat.cast_one, Real.sqrt_one] using width
  law {_ G _ Sg c _} hG hS := by
    have hG' := posDef_realM hG
    have hH : (realM G * Sg.map (Rat.cast : ℚ → ℝ)).PosDef := cast_mul ▸ Matrix.posDef_map_ratCast_iff.2 hS
    have hu : IsUnit (Sg.map (Rat.cast : ℚ → ℝ)).det :=
      isUnit_of_mul_isUnit_right ((det_mul (realM G) _).symm ▸ hH.isUnit_det :)
    have operator : IsQuot (realM G) (realM G * Sg.map (↑)) (Sg.map (↑))⁻¹ := (isQuot_iff hH).2 (inv_mul_mul hG').symm
    have change := operator.map_ints hG' hH one_pos fun i => c i
    rw [one_pow, one_smul, nonsing_inv_nonsing_inv _ hu, map_ints_widthLaw hH one_pos, one_pow, one_smul,
      mulVec_mulVec, mul_nonsing_inv_cancel_right _ _ hu] at change
    rw [change, law_eq, cast_mul]
    congr 1
    ext i
    simp [mulVec, dotProduct]

variable {I : SamplingInstance} (hI : I.Valid)
include hI

theorem mul_S : ratM I.b * ((ratM I.b)⁻¹ * I.S) = I.S :=
  mul_nonsing_inv_cancel_left _ _ (isForm_of_valid hI).map_intCast.isUnit_det

theorem posDef_mul_S : (ratM I.b * ((ratM I.b)⁻¹ * I.S)).PosDef :=
  (mul_S hI).symm ▸ Matrix.posDef_map_ratCast_iff.1 hI.posDef_S

/-- Lemma 9.6 (a), for the operator `Σ`. -/
theorem widthCond_of_valid : WidthCond (((ratM I.b)⁻¹ * I.S).map (↑)) I.eps := by
  have width := width_of_valid hI
  rw [SamplingInstance.SR, ← mul_S hI, cast_mul] at width
  exact (widthCond_iff (posDef_realM (isForm_of_valid hI)) (cast_mul ▸
    Matrix.posDef_map_ratCast_iff.2 (posDef_mul_S hI))
    (I.le_eps.trans_lt' (by norm_num)) (I.eps_le.trans (by norm_num))).2 width

/-- By Lemma 9.6 (a), Theorem 1.4 (c) applies. -/
theorem valid_instDraw (hD : I.D ≠ 0) {X} (hX : IsShortDual I.b X ((12 * I.D) ^ 2)) : (instDraw I X).Valid := by
  have pos : (0 : ℝ) < I.eps := I.le_eps.trans_lt' (by norm_num)
  have le : (I.eps : ℝ) ≤ 1 / 2 := I.eps_le.trans (by norm_num)
  exact gauss_spec.valid (Nat.pos_of_ne_zero hD) (isForm_of_valid hI) hX (posDef_mul_S hI) (mod_cast pos)
    (Rat.cast_le (K := ℝ).1 (by simpa using le)) (widthCond_of_valid hI)

/-- The law `D_{L♯,√Σ,c'}` of Corollary 1.5, in the coordinates `b(y, e_i)`, is that of the sampling instance, by
Lemma 9.6 (b). -/
theorem law_instDraw (X) : (instDraw I X).law = I.law := by
  have hG := isForm_of_valid hI
  have cast_inv : matR (ratM I.b)⁻¹ = (realM I.b)⁻¹ := by
    rw [matR, ← inv_map_ringHom, Matrix.map_map]
    rfl
  have operator : ((ratM I.b)⁻¹ * I.S).map (↑) = (realM I.b)⁻¹ * I.SR :=
    cast_inv ▸ Matrix.map_mul (f := Rat.castHom ℝ)
  have center : (fun i => (((ratM I.b)⁻¹ *ᵥ I.c) i : ℝ)) = (realM I.b)⁻¹ *ᵥ I.cR :=
    cast_inv ▸ castVec_mulVec (Rat.castHom ℝ) ..
  refine (gauss_spec.law hG (posDef_mul_S hI)).trans ?_
  rw [operator, center]
  exact map_ints_sharpLaw_inv (posDef_realM hG) hI.posDef_S I.cR

theorem mulVec_c : ratM I.b *ᵥ (ratM I.b)⁻¹ *ᵥ I.c = I.c := by
  rw [mulVec_inv_cancel _ (isForm_of_valid hI).map_intCast.isUnit_det]

omit hI in
/-- In dimension zero the answer `0` is Gaussian. -/
theorem le_gaussOn_zero (hD : I.D = 0) {lim : AllowedAnswers sampSig} (h0 : lim I 0) (f : (Fin I.D → ℤ) → ℝ≥0∞) :
    f 0 ≤ (gaussOn lim).fn 0 I f := by
  have : Subsingleton (Fin I.D → ℤ) := by rw [hD]; infer_instance
  have e : PMF.pure 0 = I.law := by
    rw [← I.law.map_const 0, Subsingleton.elim (Function.const _ 0) id, PMF.map_id]
  refine le_trans (le_of_eq ?_) (Laws.le_fn (L := gaussOn lim) (μ := .pure 0) ⟨fun _ => ?_, fun y _ => ?_⟩)
  · rw [tsum_eq_single 0 fun b hb => (hb (Subsingleton.elim ..)).elim]; simp
  · simp only [SamplingInstance.Close, e, PMF.tv_self]
    linarith [I.le_eps]
  · exact Subsingleton.elim 0 y ▸ h0

end QL.Sampler
