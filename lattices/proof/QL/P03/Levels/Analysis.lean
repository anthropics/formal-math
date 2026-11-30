/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Levels.Alg
public import QL.P03.Levels.Challenge
import QL.Run.Texts.Repeat
import QL.Num.Logs.Basic
import QL.Text.Alg.Law.Weights
import QL.Prob.Tail.Trials

/-! # Paper 3, proof of Theorem 16.3: the analysis -/

public section

namespace QL.P03

open P02 Euclid Real Alg
open scoped ENNReal

/-! ## Loops -/

section
variable {S : Interface} {α β σ : Type} {L : Laws S} {l : List β} {s : σ} {k : β → σ → Alg S (σ ⊕ α)} {r : ℝ≥0∞}

/-- A loop that is not in the state `s₀` and cannot enter it does not end in it. -/
private theorem sure_until_ne {s₀ : σ} (back : ∀ x s, (k x s).Out L.ans (.inl s₀) → s = s₀) (ne : s ≠ s₀) :
    (forEachUntil l s k).Sure L.ans (· ≠ .inl s₀) := by
  refine (Sure.forEachUntil (P := ⊤) (fun _ s => s ≠ s₀) ne ?_).mono ?_
  · rintro _ x _ s _ hs (s' | a) o
    exacts [fun e => hs (back x s (e ▸ o)), trivial]
  · rintro _ h rfl
    exact h rfl

/-- The loop ends in the state `s₀` only if the round for `x₀` does. -/
private theorem prob_until_le {x₀ : β} {s₀ : σ} (hx : x₀ ∈ l) (back : ∀ x s, (k x s).Out L.ans (.inl s₀) → s = s₀)
    (h : ∀ s, (k x₀ s).prob L (· = .inl s₀) ≤ r) : (forEachUntil l s k).prob L (· = .inl s₀) ≤ r := by
  induction l generalizing s with
  | nil => cases hx
  | cons x l ih =>
    rw [prob_def, wp_forEachUntil_cons (L.good 0), zero_add]
    obtain rfl | hx := List.mem_cons.1 hx
    · refine (wp_le_prob (P := (· = .inl s₀)) (x := 1) (y := 0) ?_ ?_).trans (by simpa using h s)
      · rintro _ _ rfl
        exact prob_le_one.trans le_self_add
      · rintro (s' | a) _ ne
        · exact (prob_eq_zero (sure_until_ne back fun e => ne (e ▸ rfl))).le
        · simp
    · refine wp_le_const ?_
      rintro (s' | a) _
      exacts [ih hx, by simp]

/-- Left outputs have probability at most `p` and cost at most `a`; right outputs cost at most `ψ`. -/
private theorem wp_sum_le {t : Alg S (σ ⊕ α)} {f : σ ⊕ α → ℝ≥0∞} {ψ : α → ℝ≥0∞} {a p : ℝ≥0∞}
    (left : ∀ s, f (.inl s) ≤ a) (hp : t.prob L (·.isLeft) ≤ p) (right : ∀ x, f (.inr x) ≤ ψ x)
    (hr : t.wp (L.fn 0) 0 (Sum.elim 0 ψ) ≤ r) : t.wp (L.fn 0) 0 f ≤ a * p + r := by
  have upper := upper_laws L
  refine le_trans (wp_mono (L.good 0) ?_)
    ((upper.wp_add _ _).trans (add_le_add ((upper.wp_mul a _).trans (mul_le_mul_right hp a)) hr))
  rintro (s | x) _ <;> simp [left, right]

end

namespace Lv

variable {n k q p₀ : ℕ} {P : Lv} {B : QMat n} {T : ℚ} {p : ℕ} {x u : QVec n} {χ : ℚ} {l : List (QVec n × ℤ)}
  {y : QVec n × ℤ}

/-! ## The decoding algorithm -/

/-- What holds of the pairs `(w, l)` that the decoding algorithm has found. -/
@[expose] def Came (P : Lv) (B : QMat n) (T : ℚ) (p : ℕ) (x : QVec n) (l : List (QVec n × ℤ)) : Prop :=
  ∀ y ∈ l, ∃ χ ∈ P.chis p, ∃ v, P.IsFound B T x χ v ∧ y = embParts (P.σ T) χ x v

private theorem Came.append (hl : P.Came B T p x l) (hχ : χ ∈ P.chis p) {v} (hv : P.IsFound B T x χ v) :
    P.Came B T p x (l ++ [embParts (P.σ T) χ x v]) :=
  List.forall_mem_append.2 ⟨hl, List.forall_mem_singleton.2 ⟨χ, hχ, v, hv, rfl⟩⟩

/-- The decoding algorithm returns `x` if no pair lets it stop, and otherwise `x + w/l` for such a pair. -/
private theorem sure_came {ans} (tested : P.Tested B T p ans) (c) : (P.decode B T p c).Sure ans fun r =>
    (r.2.1 = P.rep B T c ∧ P.Came B T p (P.rep B T c) r.2.2) ∧
    ((r.1 = gridCoef _ (P.lgR B T) (P.rep B T c) ∧ ∀ y ∈ r.2.2, ¬Stops (cols B) y) ∨
      ∃ y ∈ r.2.2, Stops (cols B) y ∧ r.1 = gridCoef _ (P.lgR B T) (P.rep B T c + (y.2 : ℚ)⁻¹ • y.1)) := by
  refine .step_bind <| (Sure.forEachUntil
    (P := fun r => P.Came B T p (P.rep B T c) r.2 ∧ ∃ y ∈ r.2, Stops (cols B) y ∧ r.1 = P.rep B T c + (y.2 : ℚ)⁻¹ • y.1)
    (fun _ l => P.Came B T p (P.rep B T c) l ∧ ∀ y ∈ l, ¬Stops (cols B) y)
    ⟨List.forall_mem_nil _, List.forall_mem_nil _⟩ ?_).bind ?_
  · rintro _ χ _ l e ⟨came, on⟩ _ ⟨_ | v, o, _, _, rfl⟩
    · exact ⟨came, on⟩
    have mem : χ ∈ P.chis p := by simp [e]
    have came' := came.append mem (tested _ χ ⟨⟨c, rfl⟩, mem⟩ v o)
    simp only [Option.elim, record]
    split
    · exact ⟨came', _, by simp, ‹_›, rfl⟩
    · exact ⟨came', List.forall_mem_append.2 ⟨on, List.forall_mem_singleton.2 ‹_›⟩⟩
  · rintro (l | r)
    · exact fun ⟨came, on⟩ => .pure ⟨⟨rfl, came⟩, .inl ⟨rfl, on⟩⟩
    · exact fun ⟨came, y, hy, stops, e⟩ => .pure ⟨⟨rfl, came⟩, .inr ⟨y, hy, stops, congrArg (gridCoef _ _) e⟩⟩

private theorem normSq_init_le (v : QVec (n + 1)) : P02.normSq (Fin.init v) ≤ P02.normSq v := by
  simp only [P02.normSq, dotProduct, Fin.sum_univ_castSucc, Fin.init]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

/-- The output of the decoding algorithm is `x` or a point of `𝔾` of norm at most `ϱ₀/σ`. -/
theorem Ok.sure_decode (h : P.Ok B T) {ans} (tested : P.Tested B T p ans) (c) : (P.decode B T p c).Sure ans fun r =>
    r.1 = (fun j => ((c j).val : ℤ)) ∨ P02.normSq (gptQ (cols B) (P.lgR B T) r.1) ≤ P.ϱ ^ 2 / P.σ T ^ 2 := by
  refine (sure_came tested c).mono fun r ⟨⟨_, came⟩, out⟩ => out.imp (fun e => e.1.trans (gridCoef_gptQ h.indep _)) ?_
  rintro ⟨y, hy, ⟨l0, mem⟩, e⟩
  obtain ⟨χ, -, v, ⟨-, short, -⟩, rfl⟩ := came y hy
  obtain ⟨z, hz⟩ := (mem_spanZ_dualL (l := P.lgR B T)).1 mem
  set y := embParts (P.σ T) χ (P.rep B T c) v with hy
  have l0' : (y.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 l0
  have point : gptQ (cols B) (P.lgR B T) r.1 = ((y.2 : ℚ)⁻¹ * (P.σ T)⁻¹) • Fin.init v := by
    rw [e, hz, rep, cosetRep, ← gptQ_add, gridCoef_gptQ h.indep, gptQ_add, ← cosetRep, ← hz, mul_smul,
      eq_inv_smul_iff₀ l0', smul_add, smul_inv_smul₀ l0']
    simp [hy, embParts]
  have one_le : (1 : ℚ) ≤ y.2 ^ 2 := mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs l0)
  rw [point, P02.normSq, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← sq, mul_pow, div_eq_inv_mul,
    inv_pow, inv_pow]
  exact mul_le_mul (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ one_le))
    ((normSq_init_le v).trans short) (dotProduct_self_nonneg _) (by positivity)

private theorem record_ne_nil : record B x l y ≠ .inl [] ∧ ∀ r, record B x l y = .inr r → r.2 ≠ [] := by
  unfold record
  split <;> simp

/-- All outputs of `Find` are `⊥` only if the output for `χ` is. -/
private theorem prob_decode_nil {L : Laws (embSig n)} {c r} (hχ : χ ∈ P.chis p)
    (h : (ask (S := embSig n) (P.rep B T c, χ)).prob L (· = none) ≤ r) :
    (P.decode B T p c).prob L (·.2.2 = []) ≤ r := by
  refine le_trans (prob_mono (t := forEachUntil ..) fun y o => ?_) (prob_until_le (s₀ := []) hχ ?_ fun s =>
    le_trans (prob_mono (t := ask (S := embSig n) (P.rep B T c, χ)) ?_) h)
  · have stopped := Sure.forEachUntil (P := (·.2 ≠ [])) (fun _ _ => True) trivial ?_ y o
    · cases y
      exacts [congrArg _, fun e => (stopped e).elim]
    · rintro _ χ _ l - - (l' | r) ⟨_ | v, -, _, _, e⟩
      exacts [trivial, trivial, (Sum.inr_ne_inl e).elim, record_ne_nil.2 r e.symm]
  · rintro χ l ⟨_ | v, -, _, _, e⟩
    exacts [(Sum.inl.inj e).symm, (record_ne_nil.1 e.symm).elim]
  · rintro (_ | v) _ e
    exacts [rfl, (record_ne_nil.1 e).elim]

private theorem exists_dist_decode (O₁) (c) :
    ∃ κ, ((P.decode B T p c).bind fun r => .pure r.1).Dist (.one (S := embSig n) O₁) κ := by
  refine exists_dist (ne_top_of_le_ne_top ?_ (wp_forEachUntil_le (T := 1) (Laws.good _ 0)
    (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial) fun _ χ _ _ _ _ =>
      (Laws.fn_le_const (L := .one O₁) (x := 0) fun _ _ => le_rfl).trans (by simp)))
  finiteness

/-! ## The two cases -/

section
variable (h : P.Ok B T) (hl : P.Came B T p x l) (hx : x - u ∈ listSpan ℤ (dualL (cols B)))
include h hl hx

private theorem Came.stops (hy : y ∈ l) (e : far x u y = 0) : Stops (cols B) y ∧ x + (y.2 : ℚ)⁻¹ • y.1 = u := by
  obtain ⟨χ, hχ, v, ⟨ne, -, emb⟩, rfl⟩ := hl y hy
  exact emb.stops (h.σ_pos h.pos) (h.chi_pos hχ) ne hx e

variable (hu : P.σ T ^ 2 * P02.normSq u ≤ P.α ^ 2 / 2)
include hu

/-- The norm bound in case (i). -/
private theorem Came.isShort (hy : y ∈ l) (ne : far x u y ≠ 0) : P.IsShort B T (far x u y) := by
  obtain ⟨χ, hχ, v, ⟨-, short, emb⟩, rfl⟩ := hl y hy
  have χ0 := h.chi_pos hχ
  have hv : ‖toSpace v‖ ≤ P.ϱ := le_of_sq_le_sq (by rw [norm_vecR_sq]; exact_mod_cast short) h.ϱ_nonneg
  have hu' : P.σ T * ‖toSpace u‖ ≤ (χ : ℝ) :=
    le_of_sq_le_sq (by rw [mul_pow, norm_vecR_sq]; exact_mod_cast hu.trans (h.half_le_chi_sq hχ)) (by positivity)
  exact ⟨ne, emb.far_mem hx, (h.normSq_le_iff h.pos).2 (emb.norm_far_le (h.σ_pos h.pos) χ0 hv hu')⟩

/-- Case (i). -/
private theorem prob_fallback_zero {L : Laws (torSig n)} (hy : y ∈ l) (ne : far x u y ≠ 0) :
    ((P.fallback T p u x l).prob L fun o => ¬∃ d ∈ o, P.IsShort B T d) = 0 := by
  rw [fallback, bind_eq, prob_step_bind]
  split
  · rename_i w e
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
    exact prob_eq_zero (.pure (not_not.2 ⟨_, rfl, hl.isShort h hx hu hy (by simpa using List.find?_some e)⟩))
  · rename_i e
    exact (ne (by simpa using List.find?_eq_none.1 e _ (List.mem_map_of_mem hy))).elim

/-- Case (ii). -/
private theorem prob_fallback {O₂} (e : P.largest T p u = some χ)
    (hO : (O₂ ((P.σ T / χ) • u, χ)).prob {o | ¬∃ d ∈ o, P.IsShort B T d} ≤ (1 / 2) ^ nZero) :
    ((P.fallback T p u x l).prob (.one (S := torSig n) O₂) fun o => ¬∃ d ∈ o, P.IsShort B T d) ≤
      .ofReal ((1 / 2) ^ nZero) := by
  by_cases ex : ∃ y ∈ l, far x u y ≠ 0
  · obtain ⟨y, hy, ne⟩ := ex
    exact (prob_fallback_zero h hl hx hu hy ne).trans_le zero_le
  rw [fallback, List.find?_eq_none.2 (List.forall_mem_map.2 (by simpa using ex)), e]
  refine prob_ask_le (S := torSig n) ?_
  rintro _ rfl
  exact hO

end

/-! ## The analysis -/

private theorem tailFn_two_thirds_lt : tailFn (2 / 3) < 0.683 := by unfold tailFn; interval

/-- Appendix B.2: as `tailFn (2 / 3) < 0.683`, the bound `0.69` holds at `0.999 · 2 / 3`. -/
private theorem tailFn_le : tailFn 0.666 ≤ 0.69 := by
  have shift : 0.997 * exp (1 / 2 - π * 0.666 ^ 2) ≤ exp (1 / 2 - π * (2 / 3) ^ 2) := by interval
  have printed := tailFn_two_thirds_lt
  rw [tailFn_eq] at printed ⊢
  nlinarith [mul_le_mul_of_nonneg_left shift (sqrt_nonneg (2 * π)),
    mul_nonneg (sqrt_nonneg (2 * π)) (exp_nonneg (1 / 2 - π * 0.666 ^ 2))]

/-- `‖u‖ ≤ (1 - 2^(2-p)) d` except with probability `0.69^n̄`. -/
private theorem Ok.pr_long (h : P.Ok B T) (hp : P.Fine p) :
    (gridGaussian (fam (cols B)) (P.lgR B T) √(P.s2 T)).prob
      {e | ¬P.σ T ^ 2 * P02.normSq (gptQ (cols B) (P.lgR B T) e) ≤
      (1 - 4 * 2⁻¹ ^ p) ^ 2 * (P.α ^ 2 / 2)} ≤ 0.69 ^ P.nb := by
  have hs : (0 : ℝ) < P.s2 T := mod_cast h.s2_pos h.pos
  have hσ : 0 < P.σ T := h.σ_pos h.pos
  have nb : 1 ≤ P.nb := h.rank.1.trans h.rank.2
  have range : (√(2 * π))⁻¹ ≤ 0.666 := by interval
  have tail := pr_gLaw_tail (l := P.lgR B T) h.indep h.gridOk.length_le (sqrt_pos.2 hs) range
  refine (PMF.pr_mono _ fun e he => ?_).trans (tail.trans (pow_le_pow_left₀ (tailFn_nonneg (by norm_num)) tailFn_le _))
  have long : 0.666 ^ 2 * P.nb * P.s2 T ≤ P02.normSq (gptQ (cols B) (P.lgR B T) e) := by
    refine le_of_mul_le_mul_left (le_trans ?_ (not_le.1 he).le) (pow_pos hσ 2)
    rw [show P.σ T ^ 2 * (0.666 ^ 2 * P.nb * P.s2 T) = 0.999 ^ 2 * (P.α ^ 2 / 2) by rw [s2]; field_simp; ring]
    gcongr
    linarith [hp.half_pow_le (K := ℚ)]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_vecR_sq]
  logs

variable (P B T p) (O₁ : QVec n × ℚ → PMF (Option (QVec (n + 1)))) (O₂ : QVec n × ℚ → PMF (Option (QVec n)))
  (O₃ : PMF (Option (List (QVec n))))

/-- Fair coins, and the laws of the three kinds of calls. -/
noncomputable abbrev lvLaws : Laws (lvSig n) := Laws.fair.add ((Laws.one (S := embSig n) O₁).add
  ((Laws.one (S := torSig n) O₂).add (.one (S := shortSig n) fun _ => O₃)))

/-- The probability that the algorithm fails in the cases (i) and (ii). -/
private noncomputable def miss (r : QVec n × QVec n × List (QVec n × ℤ)) : ℝ≥0∞ :=
  (P.fallback T p r.1 r.2.1 r.2.2).prob (.one (S := torSig n) O₂) fun o => ¬∃ d ∈ o, P.IsShort B T d

/-- The number `adv` is an advantage as in (16.1), with `d` in the place of the absolute value; by Theorem A, the event
of probability `fail` is unlikely if the advantage is at least `δ/(4m)`. -/
@[expose] def Detects (d fail : ℝ) : Prop :=
  ∃ adv : ℝ, |adv - d / P.m| ≤ 5 * P.eps ∧ (P.gain ≤ adv → fail ≤ (1 / 2) ^ nZero)

/-- What the analysis uses of the laws `O₁`, `O₂`, `O₃` of the three kinds of calls. The number `f` is the failure
probability of the decoder; it is that of the decoding algorithm. -/
structure Serves [NeZero q] (𝒯 : Common.RandomFunction (Query k P.m q p₀) fun _ => Bool) (O : Over (latM (matR B)) k q)
    (O₁ : QVec n × ℚ → PMF (Option (QVec (n + 1)))) (O₂ : QVec n × ℚ → PMF (Option (QVec n)))
    (O₃ : PMF (Option (List (QVec n)))) : Prop where
  tested : P.Tested B T p (Laws.one (S := embSig n) O₁).ans
  emb : ∀ x χ, P.EmbAsk B T p (x, χ) → ∀ ub, toSpace x - ((χ : ℝ) / P.σ T) • ub ∈ dual (latM (matR B)) →
    P.Detects |aBar 𝒯 O (P.σ T) χ ub - aTop 𝒯| ((O₁ (x, χ)).prob {o | ¬∃ v ∈ o, P.IsFound B T x χ v})
  tor : ∀ ub χ,
    P.TorAsk p (ub, χ) → P.Detects |aBar 𝒯 O (P.σ T) χ (toSpace ub) - aT 𝒯 (χ * √(1 + ‖toSpace ub‖ ^ 2))|
    ((O₂ (ub, χ)).prob {o | ¬∃ d ∈ o, P.IsShort B T d})
  short : ∃ f : ℝ, (∀ κ, (∀ c, ((P.decode B T p c).bind fun r => .pure r.1).Dist (.one (S := embSig n) O₁) (κ c)) →
    f = 1 - decodingProbability (fam (cols B)) (P.lgR B T) √(P.s2 T) κ) ∧ (f ≤ 0.003 → O₃.prob {o | ¬∃ v ∈ o,
      IsFull (latL (cols B)) (fam v) ∧ ∀ x ∈ v, ‖toSpace x‖ ≤ √(2 * P.nb) / √(P.s2 T)} ≤ 0.01)

variable {P B T p O₁ O₂ O₃} (h : P.Ok B T)
include h

/-- If `Find(x, χ)` succeeds, then the decoding algorithm returns `u` or case (i) occurs. -/
private theorem wp_decode_le_of_find (tested : P.Tested B T p (Laws.one (S := embSig n) O₁).ans) {e}
    (he : u = gptQ _ (P.lgR B T) e) (hu : P.σ T ^ 2 * P02.normSq u ≤ P.α ^ 2 / 2) (hχ : χ ∈ P.chis p)
    (hf : (O₁ (P.rep B T (Ket.residueOf _ e), χ)).prob
      {o | ¬∃ v ∈ o, P.IsFound B T (P.rep B T (Ket.residueOf _ e)) χ v} ≤ (1 / 2) ^ nZero) :
    ((P.decode B T p (Ket.residueOf _ e)).wp ((Laws.one (S := embSig n) O₁).fn 0) 0 fun r =>
      if r.1 = e then 0 else P.miss B T p O₂ (u, r.2)) ≤ .ofReal ((1 / 2) ^ nZero) := by
  have hx := he ▸ cosetRep_red_sub (B := cols B) (l := P.lgR B T) e
  refine (wp_le_prob (P := (·.2.2 = [])) (x := 1) (y := 0) (fun r _ _ => ?_) fun r o ne => ?_).trans ?_
  · split
    exacts [zero_le, prob_le_one.trans le_self_add]
  · split_ifs with wrong
    · rfl
    obtain ⟨_, _, l⟩ := r
    obtain ⟨⟨rfl, hl⟩, ⟨-, on⟩ | ⟨y, hy, -, out⟩⟩ := sure_came tested _ _ o
    · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ ne
      exact (prob_fallback_zero h hl hx hu hy fun z => on y hy (hl.stops h hx hy z).1).le
    · refine (prob_fallback_zero h hl hx hu hy fun z => wrong ?_).le
      rw [out, (hl.stops h hx hy z).2, he, gridCoef_gptQ h.indep]
  · rw [mul_one, add_zero]
    refine prob_decode_nil hχ (prob_ask_le ?_)
    rintro _ rfl
    exact (PMF.pr_mono _ (by simp +contextual)).trans hf

/-- If `f > 0.003`, the decoding algorithm returns `u` with probability at most `0.997`, up to the error of the draw. -/
private theorem prob_trial_right (hp : P.Fine p) {κ}
    (hκ : ∀ c, ((P.decode B T p c).bind fun r => .pure r.1).Dist (.one O₁) (κ c))
    (hf : 0.003 < 1 - decodingProbability (fam (cols B)) (P.lgR B T) √(P.s2 T) κ) :
    (P.trial B T p (P.numbers B T)).prob (lvLaws O₁ O₂ O₃) (·.isLeft) ≤ .ofReal (0.997 + 2⁻¹ ^ p) := by
  refine (wp_inl _).trans_le ((h.gridOk.wp_gridDraw_le (le_trans (by norm_num) hp.large) (fun _ => prob_le_one)
    (g := fun e => (κ (Ket.residueOf _ e)).real e)
      (fun e => ⟨PMF.real_nonneg .., PMF.pr_singleton _ e ▸ PMF.pr_le_one ..⟩)
    le_rfl (PMF.pr_empty _).le fun e _ => ?_).trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [ENNReal.ofReal_zero, add_zero, ← PMF.pr_singleton]
    refine ((wp_inr _).trans (wp_inl _)).trans_le (le_of_le_of_eq ?_ ((hκ _).prob (· = e)))
    exact (prob_mono (E := (Laws.one (S := embSig n) O₁).fn 0) (by grind)).trans_eq (prob_bind_pure Prod.fst).symm
  · rw [← decodingProbability]
    linarith

/-- A vector as in the cases (i) and (ii) is an output of the second kind. -/
private theorem Ok.sol_of_isShort (A H : EReal) {d} (hd : P.IsShort B T d) :
    (Transfer P.g P.g' A H n).IsSolution (B, T) (.inr d) :=
  have ⟨ne, mem, short⟩ := hd
  ⟨(mem_dualL_cols h.det).1 mem, ne, ((h.normSq_le_iff h.pos).1 short).trans (h.ϱ_div_le h.pos)⟩

/-- The vectors of Corollary 2.7 are an output of the first kind. -/
private theorem Ok.sol_of_isFull (A H : EReal) {v : List (QVec n)} (full : IsFull (latL (cols B)) (fam v))
    (le : ∀ x ∈ v, ‖toSpace x‖ ≤ √(2 * P.nb) / √(P.s2 T)) :
    (Transfer P.g P.g' A H n).IsSolution (B, T) (.inl (toFn v)) := by
  have hB := indep_cols.1 h.indep
  rw [← lat_eq_latL] at full
  exact ⟨full.toFn hB, fun i => (le _ (toFn_mem (full.length_eq hB) i)).trans (h.short_le h.pos)⟩

private theorem prob_fallback_le (A H : EReal) (r : QVec n × QVec n × List (QVec n × ℤ)) :
    (((P.fallback T p r.1 r.2.1 r.2.2).inl.inr.inr.bind fun o => .pure (o.map .inr)).prob (lvLaws O₁ O₂ O₃) fun o =>
      ¬∃ y ∈ o, (Transfer P.g P.g' A H n).IsSolution (B, T) y) ≤ P.miss B T p O₂ r := by
  refine (prob_inr.trans (prob_inr.trans prob_inl)).trans_le (prob_mono ?_)
  rintro _ _ no ⟨d, rfl, hd⟩
  exact no ⟨_, rfl, h.sol_of_isShort A H hd⟩

variable [NeZero q] {𝒯 : Common.RandomFunction (Query k P.m q p₀) fun _ => Bool} {O : Over (latM (matR B)) k q}
  (hp : P.Fine p) (h𝒯 : P.δ ≤ |aT 𝒯 P.α - aTop 𝒯|) (hO : P.Serves B T p 𝒯 O O₁ O₂ O₃)
include hp h𝒯 hO

/-- A run of the decoding algorithm on the coset of a short vector `u`. -/
private theorem Serves.wp_decode_le {e} (he : u = gptQ _ (P.lgR B T) e)
    (hu : P.σ T ^ 2 * P02.normSq u ≤ (1 - 4 * 2⁻¹ ^ p) ^ 2 * (P.α ^ 2 / 2)) :
    ((P.decode B T p (Ket.residueOf _ e)).wp ((Laws.one (S := embSig n) O₁).fn 0) 0 fun r =>
      if r.1 = e then 0 else P.miss B T p O₂ (u, r.2)) ≤ .ofReal ((1 / 2) ^ nZero) := by
  have hx := he ▸ cosetRep_red_sub (B := cols B) (l := P.lgR B T) e
  have hu' : P.σ T ^ 2 * P02.normSq u ≤ P.α ^ 2 / 2 := by
    have η0 : (0 : ℚ) ≤ 2⁻¹ ^ p := by positivity
    have η1 := hp.half_pow_le (K := ℚ)
    exact hu.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by linarith) (by linarith)))
  obtain ⟨χ, max, hχ, near⟩ := h.exists_max_chis hp (by positivity) hu
  have σ0 : (0 : ℝ) < P.σ T := mod_cast h.σ_pos h.pos
  have χ0 : (0 : ℝ) < χ := mod_cast h.chi_pos hχ
  obtain ⟨adv, close, finds⟩ := hO.emb _ χ ⟨⟨_, rfl⟩, hχ⟩ (toSpace ((P.σ T / χ) • u)) <| by
    rw [toSpace_smul, smul_smul, Rat.cast_div, div_mul_div_cancel₀ σ0.ne', div_self χ0.ne', one_smul, ← map_sub]
    exact (mem_dualL_cols h.det).1 hx
  obtain big | small := le_or_gt (P.gain : ℝ) adv
  · exact wp_decode_le_of_find h hO.tested he hu' hχ (finds big)
  have small := h.lt_of_lt_gain close small
  refine wp_le_const fun r o => ?_
  split
  · exact zero_le
  obtain ⟨adv', close', finds'⟩ := hO.tor _ χ (h.torAsk max)
  obtain ⟨_, _, l⟩ := r
  obtain ⟨rfl, came⟩ := (sure_came hO.tested _ _ o).1
  refine prob_fallback h came hx hu' max (finds' (h.gain_le_adv h𝒯 small.le ?_ close'))
  have eς : χ * √(1 + ‖toSpace ((P.σ T / χ) • u)‖ ^ 2) = √(χ ^ 2 + (P.σ T ^ 2 * P02.normSq u : ℚ)) := by
    rw [norm_vecR_sq, normSq_scaled, ← sqrt_sq χ0.le, ← sqrt_mul (sq_nonneg _), sqrt_sq χ0.le]
    push_cast
    congr 1
    field
  rw [eς]
  exact (abs_aT_sub_le 𝒯 (sqrt_pos.2 (by positivity)) (mod_cast h.α_pos)).trans near

/-- The decoding algorithm does not return `u` and the algorithm fails afterward. -/
private theorem Serves.wp_trial_wrong :
    (P.trial B T p (P.numbers B T)).wp ((lvLaws O₁ O₂ O₃).fn 0) 0 (Sum.elim 0 (P.miss B T p O₂)) ≤
      .ofReal 0.0001 := by
  refine (wp_inl _).trans_le ((h.gridOk.wp_gridDraw_le (le_trans (by norm_num) hp.large) (fun e => wp_le_const ?_)
    (g := 0) (by simp) (r := (1 / 2) ^ nZero) (by positivity) (h.pr_long hp) fun e he => ?_).trans
    (ENNReal.ofReal_le_ofReal ?_))
  · rintro (_ | _) -
    exacts [zero_le, prob_le_one]
  · refine ((wp_inr _).trans (wp_inl _)).trans_le (le_trans (le_of_eq (congrArg _ (funext fun r => ?_)))
      ((hO.wp_decode_le h hp h𝒯 rfl (not_not.1 he)).trans_eq
        (by rw [Pi.zero_apply, ENNReal.ofReal_zero, zero_add])))
    rw [wp_step]
    split <;> rfl
  · have long : (0.69 : ℝ) ^ P.nb ≤ 0.69 ^ 40 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (by decide) h.nb)
    have runs : (1 / 2 : ℝ) ^ nZero ≤ (1 / 2) ^ 20 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
    grw [long, runs, hp.half_pow_le]
    norm_num [PMF.expectation]

/-- The step «The analysis». -/
theorem Serves.prob_levels (A H : EReal) : ((P.levels B T p).prob (lvLaws O₁ O₂ O₃) fun o =>
    ¬∃ y ∈ o, (Transfer P.g P.g' A H n).IsSolution (B, T) y) ≤ .ofReal 0.49 := by
  have wrong := wp_forEachUntil_le_sum (l := List.replicate nZero ()) (s := ()) (Φ := 0) (Laws.good ..)
    fun _ _ _ => (hO.wp_trial_wrong h hp h𝒯).trans le_add_self
  simp only [Pi.zero_apply, zero_add, List.map_replicate, List.sum_replicate, nsmul_eq_mul] at wrong
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at wrong
  choose κ hκ using exists_dist_decode (P := P) (B := B) (T := T) (p := p) O₁
  have total {c : ℝ≥0∞} (hc : c ≤ .ofReal (2⁻¹ ^ 2)) : c + .ofReal (nZero * 0.0001) ≤ .ofReal 0.49 := by
    grw [hc, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num [nZero])
  refine prob_bind.trans_le ?_
  obtain ⟨f, failure, found⟩ := hO.short
  obtain hf | hf := le_or_gt f 0.003
  · refine (wp_sum_le (a := .ofReal 0.01) (fun _ => ?_) prob_le_one (fun r => ?_) wrong).trans
      (total ((mul_one _).trans_le (ENNReal.ofReal_le_ofReal (by norm_num))))
    · refine (prob_inr.trans (prob_inr.trans prob_inr)).trans_le (prob_ask_le ?_)
      rintro _ rfl
      refine (PMF.pr_mono _ ?_).trans (found hf)
      rintro _ no ⟨v, rfl, full, le⟩
      exact no ⟨_, rfl, h.sol_of_isFull A H full le⟩
    · exact prob_fallback_le h A H r
  · have fails : 0.003 < 1 - decodingProbability (fam (cols B)) (P.lgR B T) √(P.s2 T) κ := failure κ hκ ▸ hf
    have once : (P.trial B T p (P.numbers B T)).prob (lvLaws O₁ O₂ O₃) (·.isLeft) ≤ .ofReal (1 - 0.0024) :=
      (prob_trial_right h hp hκ fails).trans (ENNReal.ofReal_le_ofReal (by linarith [hp.half_pow_le (K := ℝ)]))
    have right := prob_forEachUntil_le_pow (l := List.replicate nZero ()) (s := ()) (fun _ _ => True) trivial
      (fun _ _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ => once
    refine (wp_sum_le (fun _ => prob_le_one) right (prob_fallback_le h A H) wrong).trans
      (total ((one_mul _).trans_le ?_))
    rw [List.length_replicate]
    exact ofReal_one_sub_pow_le (p := 0.0024) (by norm_num) (by norm_num [nZero])

end Lv

end QL.P03
