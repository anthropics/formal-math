/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Problems.Det
import QL.Given.Programs.Clock
import QL.Run.Texts.Compose
import QL.Close.Words.Shapes
import QL.Run.Texts.Repeat
import QL.Run.Texts.Hosted
public import QL.Algo.Lattice.Basis.Poly
public import QL.Algo.Lattice.Data.Size

/-! # Deterministic reductions with solvers that err or give no answer

With a solver that errs, every call is repeated and the best answer that passes a test is kept (`again`); a call
without an answer stops the text (`answered`). -/

public section

open scoped ENNReal

namespace QL.Common

open Alg

section
variable {I α : Type} {O : I → Type} {t : Alg (askSig I O) α} {B : Search I O} {ok : I → Prop} {m k : ℕ} {P : α → Prop}
  {test : ∀ q, O q → Bool} {cost : ∀ q, O q → ℚ}

/-- Solutions pass the test, and what passes the test and costs no more than a solution is a solution. -/
@[expose] def Search.Ranked (B : Search I O) (test : ∀ q, O q → Bool) (cost : ∀ q, O q → ℚ) : Prop :=
  ∀ q y, B.IsInstance q → B.IsSolution q y → test q y ∧ ∀ y', test q y' → cost q y' ≤ cost q y → B.IsSolution q y'

theorem sure_best {S : Interface} {ans : AllowedAnswers S} {q} {s : Alg S (Option (O q))} :
    (best k (test q) (cost q) s).Sure ans fun o => ∀ y ∈ o, test q y := by
  rintro _ out y rfl
  exact (out_best out).2

/-- The answers that `t` sees pass the test. -/
theorem asks_again_of_test {ans} (h : t.Asks (fun q (o : Option (O q)) => ∀ y ∈ o, test q y) ok) :
    (again k test cost t).Asks ans ok :=
  .subst (fun _ => sure_best) h fun _ o => .best (.ask o)

section
variable {t : Alg (askSig I O) (Option α)} {ans ans' : AllowedAnswers (askSig I O)}
  (le : ∀ q y, ans q (some y) → ans' q (some y))
include le

private theorem sure_given (q) :
    ((ask (S := askSig I O) q).bind fun o => .pure (o.map some)).Sure ans fun o => ∀ a ∈ o, ans' q a := by
  rintro _ ⟨_ | y, answer, rfl⟩ _ ⟨⟩
  exact le q y answer

theorem asks_answered (asks : t.Asks ans' ok) : (answered t).Asks ans ok :=
  .bind (.bind (asks_hosted (serves_attempted fun q _ => sure_given le q) trivial fun q _ asked _ =>
    .bind (.bind (.ask (asks q asked)) fun _ _ => .pure) fun _ _ => .pure) fun _ _ => .pure) fun _ _ => .pure

/-- If all calls are answered, then the text is not stopped. -/
theorem sure_answered {P : Option α → Prop} (given : ∀ q, t.Asked ans' q → ¬ans q none) (sure : t.Sure ans' P) :
    (answered t).Sure ans P := by
  have never : (t.hosted (fun q _ => ((ask (S := askSig I O) q).bind fun o => .pure (o.map some)).bind fun o =>
      .pure (o.map (·, ()))) ()).prob (.on ans) (· = none) ≤ 0 * ⊤ := by
    refine prob_hosted_le (serves_attempted fun q _ o out => sure_given le q o (out.mono fun _ _ => Laws.ans_on.1))
      trivial (fun q _ asked _ => (prob_eq_zero ?_).le) le_top
    rintro _ ⟨_, ⟨_ | y, answer, rfl⟩, rfl⟩ ⟨⟩
    exact given q asked (Laws.ans_on.1 answer)
  rintro _ ⟨o, out, rfl⟩
  obtain _ | o := o
  · obtain ⟨_ | _, stopped, ⟨⟩⟩ := out
    simpa using (stopped.le_wp_on (p := 0) (τ := 0)).trans never
  · exact sure o (sure_attempted (fun q _ => sure_given le q) _ out o rfl)

end

theorem Queries.answered {t : Alg (askSig I O) (Option α)} (h : Queries t ok m) : Queries (answered t) ok m :=
  .of_wp ⟨fun _ _ => trivial, asks_answered (fun _ _ => id) h.asks⟩ (le_trans
    (wp_hosted_le_cost (T := algebraMap ℕ _ 1) (serves_attempted fun _ _ _ _ _ _ => trivial) trivial (good_on ..)
      fun _ _ _ _ => wp_ask_le ..)
    h.cost)

variable [∀ x, Enc (O x)] {bd : I → ℕ} {p : ℝ}

/-- With any oracle that answers instances by solutions with probability at least `p`. -/
theorem Det.prob_inr (h : Det t B m P) (fits : B.Fits bd) :
    t.inr.prob (askLaws bd (B.spec p)) (¬P ·) ≤ m * .ofReal (1 - p) :=
  h _ _ query _ fun q i => prob_query_le i fun y => fits q y i

/-- The same if every call is made `k` times. -/
theorem Det.prob_again (h : Det t B m P) (fits : B.Fits bd) (hr : B.Ranked test cost) :
    (again k test cost t).inr.prob (askLaws bd (B.spec p)) (¬P ·) ≤ m * .ofReal (1 - p) ^ k := by
  rw [again, inr, subst_subst]
  refine h _ _ _ _ fun q i => ?_
  exact (Alg.prob_inr (L' := .fair)).trans_le (prob_best (fun y _ s => (hr q y i s).1)
    (fun y y' _ _ s => (hr q y i s).2 y') (prob_query_le i fun y => fits q y i))

end

/-- For `b` calls, `⌈lg b⌉ + 1` repetitions of each call keep the probability of an error. -/
theorem mul_pow_clog_le {p : ℝ} (hp : 2 / 3 ≤ p) (hp' : p ≤ 1) (b : ℕ) :
    (b : ℝ≥0∞) * .ofReal (1 - p) ^ (Nat.clog 2 b + 1) ≤ .ofReal (1 - p) := by
  have le_pow : (b : ℝ) ≤ 2 ^ Nat.clog 2 b := mod_cast Nat.le_pow_clog one_lt_two b
  have nonneg : 0 ≤ 1 - p := sub_nonneg.2 hp'
  rw [← ENNReal.ofReal_pow nonneg, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (b : ℝ) * (1 - p) ^ (Nat.clog 2 b + 1) ≤ 2 ^ Nat.clog 2 b * (1 - p) ^ (Nat.clog 2 b + 1) := by gcongr
    _ = (2 * (1 - p)) ^ Nat.clog 2 b * (1 - p) := by rw [mul_pow, pow_succ, mul_assoc]
    _ ≤ 1 ^ Nat.clog 2 b * (1 - p) := by gcongr; linarith
    _ = 1 - p := by simp

section
variable {Γ : Ctx} {α I : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (α i)] [∀ i, Enc (I i)] [∀ i x, Enc (O i x)]
  {ok : ∀ i, I i → Prop} {ans : ∀ i, AllowedAnswers (askSig (I i) (O i))} {t : ∀ i, Alg (askSig (I i) (O i)) (α i)}
  {k : Γ.ι → ℕ} {test : ∀ i q, O i q → Bool} {cost : ∀ i q, O i q → ℚ}

/-- The test, for all answers to a query together, and the cost are computed in polynomial time. -/
structure Ranks (Γ : Ctx) {I : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)]
    (ok : ∀ i, I i → Prop)
    (test : ∀ i q, O i q → Bool) (cost : ∀ i q, O i q → ℚ) : Prop where
  test : Poly ((Γ.ext I ok).all fun p => List (O p.1 p.2.1)) fun p => p.2.1.filter (test p.1.1 p.1.2.1)
  cost : Poly ((Γ.ext I ok).all fun p => O p.1 p.2.1) fun p => cost p.1.1 p.1.2.1 p.2.1

/-- The answers that `t` sees pass the test. -/
theorem brisk_again_of_test
    (ht : ∀ ans, Short Γ ok ans → (∀ i q o, ans i q o → ∀ y ∈ o, test i q y) → Brisk Γ ans t)
    (asks : ∀ i, (t i).Asks (fun q (o : Option (O i q)) => ∀ y ∈ o, test i q y) (ok i)) (h : Short Γ ok ans)
    (hk : PolyU Γ k) (hr : Ranks Γ ok test cost) : Brisk Γ ans fun i => again (k i) (test i) (cost i) (t i) :=
  have hh : Brisk (Γ.ext I ok) (fun p => ans p.1) fun p => best (k p.1) (test p.1 p.2.1) (cost p.1 p.2.1)
      (ask (S := askSig (I p.1) (O p.1)) p.2.1) :=
    .best_of_filter hk.weaken (h.weaken.ask .var fun p => p.2.2) (hr.test.le Ctx.Le.refl.all)
      ((hr.cost.le (Ctx.Le.refl.ext.cut Poly.var.fst fun _ => trivial)).rat_lt
        (hr.cost.le (Ctx.Le.refl.ext.cut Poly.var.snd fun _ => trivial)))
  brisk_subst_good ht (fun i => (asks i).mono fun _ o => ⟨o, sure_best⟩) hh fun _ _ => trivial

theorem brisk_answered [∀ i, Enc.Injective (I i)] [∀ i, Enc.Injective (α i)]
    {t : ∀ i, Alg (askSig (I i) (O i)) (Option (α i))} {ans'}
    (ht : Brisk Γ ans' t) (asks : ∀ i, (t i).Asks (ans' i) (ok i)) (h : Short Γ ok ans)
    (le : ∀ i q y, ans i q (some y) → ans' i q (some y)) : Brisk Γ ans fun i => answered (t i) :=
  have call : Brisk (Γ.ext I ok) (fun p => ans p.1) fun p =>
      (ask (S := askSig (I p.1) (O p.1)) p.2.1).bind fun o => .pure (o.map some) := by poly [Short.ask]
  .bind (.attempted (pace := .brisk) ht (call.le (.extMono asks))
    (fun i q _ => sure_given (le i) q) fun _ _ => trivial) (.pure (.option_bind .var .var))

end

/-! ## The oracles for CVP and for SVP -/

section
variable {d n : ℕ} {γ : ℝ}

open Classical in
theorem ranked_CVP : (CVPIn n γ d).Ranked cvpTest cvpCost := fun _ _ _ s =>
  ⟨decide_eq_true (mem_latP_iff_qlat.1 s.1), fun _ h le => ⟨mem_latP_iff_qlat.2 (of_decide_eq_true h),
    le_trans (by rw [← map_sub toSpace, ← map_sub toSpace]; exact norm_pt_le_iff_dot.2 le) s.2⟩⟩

open Classical in
theorem ranked_SVP : (SVPIn n γ d).Ranked svpTest svpCost := fun _ _ _ s =>
  ⟨decide_eq_true ⟨mem_latP_iff_qlat.1 s.1, s.2.1⟩, fun _ h le => ⟨mem_latP_iff_qlat.2 (of_decide_eq_true h).1,
    (of_decide_eq_true h).2, (norm_pt_le_iff_dot.2 le).trans s.2.2⟩⟩

variable {Γ : Ctx} {d n g : Γ.ι → ℕ}

/-- The lattice is formed once for all vectors that are tested. -/
theorem poly_filter_cvpTest {q : ∀ i, RatMatrix (d i) (n i) × RatVector (d i)} {l : ∀ i, List (RatVector (d i))}
    (hn : PolyFin Γ n) (hq : Poly Γ q) (hl : Poly Γ l) : Poly Γ fun i => (l i).filter (cvpTest (q i)) := by
  classical
  have lattice := poly_qlat hn hq.fst
  exact hl.list_filter (.decide (poly_mem_qlat_of hq.fst.weaken⁺ lattice.weaken .var))

@[inherit_doc poly_filter_cvpTest]
theorem poly_filter_svpTest {B : ∀ i, RatMatrix (d i) (n i)} {l : ∀ i, List (RatVector (d i))} (hn : PolyFin Γ n)
    (hB : Poly Γ B) (hl : Poly Γ l) : Poly Γ fun i => (l i).filter (svpTest (B i)) := by
  classical
  have lattice := poly_qlat hn hB
  refine hl.list_filter ?_
  refine .decide (.and (poly_mem_qlat_of hB.weaken⁺ lattice.weaken .var) ?_)
  poly

theorem ranks_cvp : Ranks Γ (I := fun i => RatMatrix (d i) (n i) × RatVector (d i)) (O := fun i _ => RatVector (d i))
    (fun _ q => HasIndependentColumns q.1) (fun _ => cvpTest) fun _ => cvpCost := by
  have rank :=
    PolyEnum.of_isBasis (Γ := Γ.ext (fun i => RatMatrix (d i) (n i) × RatVector (d i)) fun _ q =>
      HasIndependentColumns q.1)
    Poly.var.fst fun p => p.2.2
  exact ⟨poly_filter_cvpTest rank.weaken Poly.var.weaken .var, by poly [cvpCost]⟩

/-- Vectors are read up to `solBd g`. -/
theorem readable_vec {I : Γ.ι → Type} [∀ i, Enc (I i)] {P : ∀ i, I i → Prop} (hg : PolyU Γ g) (hd : PolyFin Γ d) :
    Readable Γ (fun i _ => RatVector (d i)) (fun i => solBd (g i)) P := by poly [polyDec_vec]

end

/-- The dimension and the rank of a basis are at most its size. -/
theorem shape_of_isBasis {Γ : Ctx} {d n : Γ.ι → ℕ} {B : ∀ i, RatMatrix (d i) (n i)} (hB : Poly Γ B)
    (basis : ∀ i, HasIndependentColumns (B i)) : PolyU Γ d ∧ PolyU Γ n :=
  ⟨hB.enum_of_matrix.un, (PolyEnum.of_isBasis hB basis).un⟩

end QL.Common
