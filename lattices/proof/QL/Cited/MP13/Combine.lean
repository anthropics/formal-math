/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.MP13.Mixed
import QL.Num.Round.Log
public import PaperDefs.Common.Lattices

/-! # [MP13] Lemmas 3.1 and 3.6 -/

public section

namespace QL.MP13

open P02 Euclid Real Matrix Draw Alg

variable {P : Par} {O : ∀ x, PMF (P.Sg.Answer x)} {B : QMat P.n} {δ ε : ℝ} {e : ℚ}

/-! ## Collisions -/

/-- The set `S` of admitted solutions (with zero, which `SISIn` excludes). -/
@[expose] def Par.S (P : Par) (k : ℕ) : Set (Fin k → ℤ) :=
  {z | ∑ j, z j ^ 2 ≤ P.b2 ∧ ∀ j, |z j| ≤ P.bi}

section
variable {k : ℕ} {A : P.Mat k} {z : Fin k → ℤ}

theorem content_normal {q : ℕ} (h : z ≠ 0) : content (normal q z) = (content z).gcd q := by
  rw [← one_mul (Nat.gcd ..), ← content_primPart h, ← content_mul]
  rfl

/-- If `z` is a valid collision, so is `(g/d) z`, and its greatest common divisor is `gcd(z, q)`. -/
theorem collides_normal (h : (Common.SISIn P.n k P.q (P.S k)).IsSolution A z) (hd : (content z).gcd P.q = P.d) :
    P.Collides A (normal P.q z) := by
  obtain ⟨⟨sq_le, abs_le⟩, ne_zero, ker⟩ := h
  have content_pos : 0 < content z := Nat.pos_of_ne_zero (content_ne_zero ne_zero)
  have factor (j) : z j = z j / content z * content z := (Int.ediv_mul_cancel (content_dvd z j)).symm
  have gcd : content (normal P.q z) = P.d := (content_normal ne_zero).trans hd
  have smaller (j) : |normal P.q z j| ≤ |z j| := by
    conv_rhs => rw [factor j]
    rw [normal, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    gcongr
    exact Nat.gcd_le_left _ content_pos
  have multiple : (fun j => (normal P.q z j : ZMod P.q)) =
      ((content z).gcdA P.q : ZMod P.q) • fun j => (z j : ZMod P.q) := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul]
    conv_rhs => rw [factor j]
    rw [normal, Nat.gcd_eq_gcd_ab]
    push_cast
    rw [ZMod.natCast_self]
    ring
  refine ⟨⟨le_trans ?_ sq_le, fun j => (smaller j).trans (abs_le j)⟩, fun zero => ?_, ?_, gcd⟩
  · exact Finset.sum_le_sum fun j _ => sq_le_sq.2 (smaller j)
  · rw [zero, content_zero, ← hd] at gcd
    exact (Nat.gcd_pos_of_pos_left _ content_pos).ne gcd
  · rw [multiple, mulVec_smul, ker, smul_zero]

/-- `q' A' z = q A' (z/d) = 0`, therefore `A z = 0` modulo `q`. -/
private theorem Par.Collides.dvd_sum {A₀ A' : Fin P.n → Fin k → ℤ} (h : P.Collides A z) (hd : P.d ∣ P.q)
    (eA : ∀ i j, A i j = ((A₀ i j + (P.q / P.d : ℕ) * A' i j : ℤ) : ZMod P.q)) (i) :
    (P.q : ℤ) ∣ ∑ j, z j * A₀ i j := by
  obtain ⟨-, -, ker, gcd⟩ := h
  have hq : ((P.q / P.d : ℕ) : ℤ) * P.d = P.q := by exact_mod_cast Nat.div_mul_cancel hd
  have total : (P.q : ℤ) ∣ ∑ j, (A₀ i j + (P.q / P.d : ℕ) * A' i j) * z j := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (.trans ?_ (congrFun ker i))
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Int.cast_mul, ← eA]
  have lifted : (P.q : ℤ) ∣ ∑ j, (P.q / P.d : ℕ) * A' i j * z j := Finset.dvd_sum fun j _ => by
    rw [← hq, mul_assoc]
    exact mul_dvd_mul_left _ ((gcd ▸ content_dvd z j).mul_left _)
  convert total.sub lifted using 1
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end

private theorem pad_apply (i i' : Fin P.T) (z : Fin P.m → ℤ) (j) :
    P.pad i z (finProdFinEquiv (i', j)) = if i' = i then z j else 0 := by
  obtain ⟨quotient, remainder⟩ := Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply (i', j))
  exact if_congr (Eq.congr_left quotient) (congrArg z remainder) rfl

private theorem sum_pad {β : Type} [AddCommMonoid β] (i : Fin P.T) (z : Fin P.m → ℤ) {f : Fin P.M → ℤ → β}
    (f0 : ∀ k, f k 0 = 0) : ∑ k, f k (P.pad i z k) = ∑ j, f (finProdFinEquiv (i, j)) (z j) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single i (fun i' _ ne => ?_) (by simp)]
  · simp [pad_apply]
  · simp [pad_apply, ne, f0]

/-- A collision for a block gives one for the matrix. -/
theorem Par.Collides.pad {A : P.Mat P.M} {i : Fin P.T} {z : Fin P.m → ℤ} (h : P.Collides (P.block A i) z) :
    P.Collides A (P.pad i z) := by
  obtain ⟨⟨sq_le, abs_le⟩, ne_zero, ker, gcd⟩ := h
  have entry (j) : P.pad i z (finProdFinEquiv (i, j)) = z j := by simp [pad_apply]
  have entry_or_zero (k) : (∃ j, P.pad i z k = z j) ∨ P.pad i z k = 0 := by
    unfold Par.pad
    split_ifs
    exacts [.inl ⟨_, rfl⟩, .inr rfl]
  refine ⟨⟨?_, fun k => ?_⟩, fun zero => ne_zero (funext fun j => ?_), funext fun r => ?_, ?_⟩
  · exact (sum_pad i z (f := fun _ a => a ^ 2) (by simp)).trans_le sq_le
  · obtain ⟨j, same⟩ | same := entry_or_zero k <;> simp [same, abs_le]
  · exact (entry j).symm.trans (congrFun zero _)
  · exact (sum_pad i z (f := fun k a => A r k * (a : ZMod P.q)) (by simp)).trans (congrFun ker r)
  · refine gcd ▸ Nat.dvd_antisymm (dvd_content.2 fun j => entry j ▸ content_dvd _ _) (dvd_content.2 fun k => ?_)
    obtain ⟨j, same⟩ | same := entry_or_zero k <;> simp [same, content_dvd]

/-! ## The laws of the procedures -/

theorem dist_collide (A) : (collide P A).Dist (.one O) ((O (.inr A)).map (·.map (normal P.q))) :=
  (Law.ask rfl).map_step _

theorem sure_amplify {ans : AllowedAnswers P.Sg} (A) : (amplify P A).Sure ans fun o => ∀ z ∈ o, P.Collides A z := by
  refine (Sure.forEachUntil (P := P.Collides A) (fun _ _ => True) trivial fun _ i _ _ _ _ => ?_).bind fun r hr =>
    .pure ?_
  · rintro _ ⟨o, -, out⟩
    obtain rfl := out_step.1 out
    rcases kept : o.filter (P.Collides (P.block A i) ·) with _ | z
    · trivial
    · exact Par.Collides.pad (by simpa using (Option.filter_eq_some_iff.1 kept).2)
  · cases r
    exacts [nofun, fun _ e => Option.some.inj e ▸ hr]

private theorem dist_amplify (A) : (amplify P A).Dist (.one O)
    ((PMF.upto (List.finRange P.T) () fun i _ => ((collide P (P.block A i)).law (.one O)).map fun z =>
      (z.filter (P.Collides (P.block A i) ·)).elim (.inl ()) fun z => .inr (P.pad i z)).map Sum.getRight?) :=
  (Law.upto (fun _ _ => (dist_collide _).halts.map_step _) _).map _

theorem halts_amplify (A) : (amplify P A).HasLaw O := (dist_amplify A).halts

private theorem collides_of_mem_support {A : P.Mat P.M} {o} (ho : o ∈ ((amplify P A).law (.one O)).support) :
    ∀ z ∈ o, P.Collides A z :=
  sure_amplify A o ((halts_amplify A).out ho)

private theorem dist_combine (B : QMat P.n) (l) : (combine P B l).Dist (.one O)
    (((List.range (P.n * P.M)).mapM fun _ => O (.inl (.inl P.d)) : PMF (List ℕ)).bind fun r =>
      ((amplify P (P.lift B l r)).law (.one O)).map (·.map (P.result l))) :=
  .bind (.mapA fun _ _ => .ask rfl) fun _ _ => .step_bind ((halts_amplify _).map_step _)

theorem halts_combine (B : QMat P.n) (l) : (combine P B l).HasLaw O := (dist_combine B l).halts

/-! ## Standing hypotheses -/

/-- The numbers are as the algorithm needs them. -/
@[sign] structure Par.Valid (P : Par) : Prop where
  n_pos : 1 ≤ P.n
  q_ne : P.q ≠ 0
  bi_pos : 1 ≤ P.bi
  dvd : P.d ∣ P.q

theorem Par.Valid.lo_pos (h : P.Valid) (he : 0 < e) : 0 < P.lo e := by
  unfold lo
  num [h.bi_pos]

theorem Par.Valid.hi_pos (h : P.Valid) (he : 0 < e) : 0 < P.hi e := by
  unfold hi
  num [h.bi_pos, h.q_ne]

theorem Par.Valid.top_pos (h : P.Valid) (he : 0 < e) : 0 < P.top e :=
  mul_pos (lt_max_of_lt_left (by num [h.q_ne])) he

theorem Par.Valid.width_pos (h : P.Valid) (he : 0 < e) (S) : 0 < P.width e S := lt_max_of_lt_right (h.lo_pos he)

theorem Par.Valid.d_pos (h : P.Valid) : 1 ≤ P.d := Nat.pos_of_dvd_of_pos h.dvd (Nat.pos_of_ne_zero h.q_ne)

/-- Uniform draws return numbers in their range, Gaussian draws vectors of their coset of the lattice. -/
@[expose] def Sound (ans : AllowedAnswers P.Sg) : Prop := ∀ q a, ans (.inl q) a → drawAns q a

/-- The draws that are accurate: `s ≥ ‖S̃‖ ω_n`, as in [GPV08, Theorem 4.1]. -/
@[expose] def Accurate {n : ℕ} : (drawSig n).Query → Prop
  | .inl a => 1 ≤ a
  | .inr q => KleinOk q.1 q.2.1 q.2.2 ∧ gsMaxSq q.1 * omegaSq n ≤ q.2.1

/-- `B` is a basis and `√e` is an upper bound for `η_ε(Λ)`. -/
structure Fit (B : QMat P.n) (ε : ℝ) (e : ℚ) : Prop where
  indep : Indep (cols B)
  le : smoothingParameter ε (latB B) ^ 2 ≤ e

theorem Fit.two_mul_le (hB : Fit B ε e) {s : ℚ} (hs : 2 * e ≤ s) : 2 * smoothingParameter ε (latB B) ^ 2 ≤ s :=
  (mul_le_mul_of_nonneg_left hB.le zero_le_two).trans (mod_cast hs)

/-- `q' η(Λ) ≤ q √e` -/
private theorem Fit.div_mul_le (hB : Fit B ε e) :
    ((P.q / P.d : ℕ) * smoothingParameter ε (latB B)) ^ 2 ≤ P.q ^ 2 * e := by
  rw [mul_pow]
  gcongr
  exacts [Nat.div_le_self _ _, hB.le]

/-- The unit in which errors are counted. -/
@[expose] noncomputable def Par.unit (P : Par) (ε : ℝ) : ℝ := ε + 0.9 ^ P.n

variable [NeZero P.q]

/-- The probability that `f` does not find a valid collision with `gcd(z) = d` for a uniform matrix. -/
@[expose] noncomputable def Par.miss (P : Par) [NeZero P.q] {k : ℕ} (f : P.Mat k → PMF (Option (Fin k → ℤ))) : ℝ :=
  (uniformLaw (P.Mat k)).expectation fun A => (f A).prob {o | ¬∃ z ∈ o, P.Collides A z}

/-- The hypotheses on the numbers, on the draws and on the oracle. -/
@[sign] structure Ok (P : Par) [NeZero P.q] (O : ∀ x, PMF (P.Sg.Answer x)) (δ ε : ℝ) : Prop where
  large : 16 ≤ P.n
  dvd : P.d ∣ P.q
  sound : Sound (Laws.one O).ans
  draws : ∀ x, Accurate x → O (.inl x) = exactLaw x
  δ_pos : 0 < δ
  succ : δ ≤ 1 - P.miss fun A => (collide P A).law (.one O)
  tries : P.n ≤ P.T * δ
  gap : P.n ^ 2 * P.b2 ^ P.c ≤ P.q ^ (2 * P.c)
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 100
  M_le : P.M * ε ≤ 1

@[sign] theorem Ok.n_pos (h : Ok P O δ ε) : 1 ≤ P.n := le_trans (by norm_num) h.large

@[sign] theorem Ok.unit_pos (h : Ok P O δ ε) : 0 < P.unit ε := add_pos h.ε_pos (by positivity)

private theorem Ok.exists_mem_S (h : Ok P O δ ε) : ∃ z ∈ P.S P.m, ∃ j, z j ≠ 0 := by
  obtain ⟨A, z, mem, ne_zero, -⟩ : ∃ (A : P.Mat P.m) (z : Fin P.m → ℤ), P.Collides A z := by
    by_contra! never
    exact (h.δ_pos.trans_le h.succ).ne' (by simp [Par.miss, never])
  exact ⟨z, mem, Function.ne_iff.1 ne_zero⟩

theorem Ok.bi_pos (h : Ok P O δ ε) : 1 ≤ P.bi := by
  obtain ⟨z, ⟨-, abs_le⟩, j, ne_zero⟩ := h.exists_mem_S
  exact_mod_cast (Int.one_le_abs ne_zero).trans (abs_le j)

theorem Ok.b2_pos (h : Ok P O δ ε) : 1 ≤ P.b2 := by
  obtain ⟨z, ⟨sq_le, -⟩, j, ne_zero⟩ := h.exists_mem_S
  have term_le : z j ^ 2 ≤ ∑ j, z j ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ j)
  exact Int.natCast_pos.1 ((sq_pos_of_ne_zero ne_zero).trans_le (term_le.trans sq_le))

theorem Ok.M_pos (h : Ok P O δ ε) : 1 ≤ P.M := by
  obtain ⟨-, -, j, -⟩ := h.exists_mem_S
  have tries_pos : 0 < P.T * δ := lt_of_lt_of_le (by num [h.n_pos]) h.tries
  exact Nat.mul_pos (Nat.cast_pos.1 ((mul_pos_iff_of_pos_right h.δ_pos).1 tries_pos)) j.pos

theorem Ok.valid (h : Ok P O δ ε) : P.Valid := ⟨h.n_pos, NeZero.ne _, h.bi_pos, h.dvd⟩

theorem Ok.lo_mem (h : Ok P O δ ε) (he : 0 < e) : 2 * e ≤ P.lo e ∧ P.lo e ≤ P.hi e := by
  unfold Par.lo Par.hi
  constructor <;> num [h.bi_pos]

@[sign] theorem Fit.pos (h : Ok P O δ ε) (hB : Fit B ε e) : 0 < e :=
  mod_cast (pow_pos (eta_latB_pos h.n_pos hB.indep h.ε_pos) 2).trans_le hB.le

/-! ## Lemma 3.1 -/

private theorem pr_upto_none {ι α : Type} (l : List ι) (κ : ι → PMF (Unit ⊕ α)) :
    ((PMF.upto l () fun i _ => κ i).map Sum.getRight?).prob {none} = (l.map fun i => (κ i).prob {.inl ()}).prod := by
  induction l with
  | nil => simp [PMF.upto, pmf, PMF.real]
  | cons i l ih =>
    rw [PMF.upto, PMF.map_bind, PMF.pr_bind, List.map_cons, List.prod_cons, ← ih, mul_comm, PMF.pr_eq_tsum (κ i),
      ← tsum_mul_left]
    refine tsum_congr fun r => ?_
    cases r with
    | inl => simp [mul_comm]
    | inr a => simp [-PMF.pr_singleton, PMF.pure_map, PMF.pr_pure]

/-- The blocks of a uniform matrix are independent and uniform. -/
private theorem map_block :
    (uniformLaw (P.Mat P.M)).map P.block = .pi fun _ => uniformLaw (P.Mat P.m) := by
  rw [PMF.pi_uniform]
  exact PMF.map_uniform_equiv ((Equiv.piCongrRight fun _ =>
    (finProdFinEquiv.symm.arrowCongr (.refl _)).trans (.curry ..)).trans (.piComm _))

/-- [MP13] Lemma 3.1: if one call fails with probability `p`, then all `T` calls, on independent inputs, fail with
probability `p^T`. -/
theorem miss_amplify :
    (P.miss fun A => (amplify P A).law (.one O)) = (P.miss fun A => (collide P A).law (.one O)) ^ P.T := by
  let fails (A : P.Mat P.m) := ((collide P A).law (.one O)).prob {o | ¬∃ z ∈ o, P.Collides A z}
  have all_fail (A) : ((amplify P A).law (.one O)).prob {o | ¬∃ z ∈ o, P.Collides A z} = ∏ i, fails (P.block A i) := by
    rw [PMF.pr_congr_support (B := {none}) fun o ho => ?_]
    · rw [(dist_amplify A).law_eq, pr_upto_none, ← List.prod_ofFn, List.ofFn_eq_map]
      congr 2
      funext i
      rw [PMF.pr_map]
      refine congrArg (PMF.prob _) ?_
      ext (_ | z) <;> simp [Option.filter]
      split_ifs <;> simp [*]
    · cases o with
      | none => simp
      | some z => simpa using collides_of_mem_support ho z rfl
  calc _ = ((uniformLaw (P.Mat P.M)).map P.block).expectation fun X => ∏ i, fails (X i) := by
        simp only [Par.miss, all_fail, PMF.ex_map_eq]
    _ = ∏ _ : Fin P.T, (uniformLaw (P.Mat P.m)).expectation fails := by
      rw [map_block, PMF.ex_pi_prod _ fun _ => fails]
    _ = _ := by simp [Par.miss, fails]

/-- The amplified oracle fails with exponentially small probability. -/
theorem Ok.miss_le (h : Ok P O δ ε) : (P.miss fun A => (amplify P A).law (.one O)) ≤ 0.9 ^ P.n := by
  have miss_nonneg : 0 ≤ P.miss fun A => (collide P A).law (.one O) := PMF.ex_nonneg fun _ => PMF.pr_nonneg ..
  have exp_le : exp (-1) ≤ 0.9 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (le_trans (by norm_num) (add_one_le_exp 1))
  calc _ = (P.miss fun A => (collide P A).law (.one O)) ^ P.T := miss_amplify
    _ ≤ exp (-δ) ^ P.T := by gcongr; linarith [h.succ, one_sub_le_exp_neg δ]
    _ ≤ exp (-1) ^ P.n := by rw [← exp_nat_mul, ← exp_nat_mul, exp_le_exp]; linarith [h.tries]
    _ ≤ _ := by gcongr

/-! ## Lemma 3.6 -/

/-- The divisor `d` of Lemma 3.6: one of the divisors of `q` up to `β_∞` has its share of the success probability. -/
theorem exists_divisor {𝒪 : Common.RandomFunction (P.Mat P.m) fun _ => Fin P.m → ℤ} (δ0 : 0 < δ)
    (h : δ ≤ 𝒪.success (Common.SISIn P.n P.m P.q (P.S P.m)) (uniformLaw _)) : ∃ d, d ∣ P.q ∧ d ≤ P.bi ∧
      δ ≤ (P.q.divisors.filter (· ≤ P.bi)).card *
        (1 - Par.miss {P with d := d} fun A => (𝒪 A).map (·.map (normal P.q))) := by
  set D := P.q.divisors.filter (· ≤ P.bi)
  let μ := (uniformLaw (P.Mat P.m)).bind fun x => (𝒪 x).map (⟨x, ·⟩ : _ → Σ _ : P.Mat P.m, Option (Fin P.m → ℤ))
  let found (d : ℕ) : Set (Σ _ : P.Mat P.m, Option (Fin P.m → ℤ)) :=
    {p | ∃ z ∈ p.2.map (normal P.q), Par.Collides {P with d := d} p.1 z}
  have pr_found (d) : 1 - (Par.miss {P with d := d} fun A => (𝒪 A).map (·.map (normal P.q))) = μ.prob (found d) := by
    rw [← compl_compl (found d), PMF.pr_compl μ (found d)ᶜ]
    simp only [Par.miss, μ, PMF.pr_bind, PMF.pr_map]
    rfl
  have gcd_mem {z : Fin P.m → ℤ} (mem : z ∈ P.S P.m) (ne_zero : z ≠ 0) : (content z).gcd P.q ∈ D := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ne_zero
    have content_le : (content z : ℤ) ≤ P.bi :=
      (Int.le_of_dvd (abs_pos.2 hj) ((dvd_abs ..).2 (content_dvd z j))).trans (mem.2 j)
    have gcd_le : (content z).gcd P.q ≤ P.bi :=
      (Nat.gcd_le_left P.q (Nat.pos_of_ne_zero (content_ne_zero ne_zero))).trans (mod_cast content_le)
    simp [D, Nat.gcd_dvd_right, NeZero.ne, gcd_le]
  have cover : δ ≤ ∑ d ∈ D, μ.prob (found d) := by
    refine h.trans ((μ.pr_mono ?_).trans (μ.pr_biUnion_le D found))
    rintro ⟨A, o⟩ ⟨z, hz, sol⟩
    refine Set.mem_biUnion (gcd_mem sol.1 sol.2.1) ⟨_, Option.mem_map_of_mem _ hz, ?_⟩
    exact collides_normal (P := {P with d := _}) sol rfl
  have nonempty : D.Nonempty := Finset.nonempty_of_sum_ne_zero (δ0.trans_le cover).ne'
  obtain ⟨d, hd, share⟩ : ∃ d ∈ D, δ ≤ D.card * μ.prob (found d) := by
    refine Finset.exists_le_of_sum_le nonempty ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    gcongr
  obtain ⟨dvd, le⟩ := Finset.mem_filter.1 hd
  exact ⟨d, Nat.dvd_of_mem_divisors dvd, le, pr_found d ▸ share⟩

omit [NeZero P.q] in
/-- The candidates for `d` divide `q`. -/
theorem sure_divisors {ans : AllowedAnswers P.Sg} : (divisors P).Sure ans fun D => ∀ d ∈ D, d ∣ P.q := by
  refine (Sure.mapA_mem (R := fun _ o => ∀ d ∈ o, d ∣ P.q) fun _ _ => ?_).bind fun r hr => .step fun d hd => ?_
  · rintro _ ⟨_, -, _, -, _, ⟨o, -, normalized⟩, out⟩ d hd
    rw [out_step.1 out, out_step.1 normalized] at hd
    obtain ⟨_, kept, rfl⟩ := Option.mem_map.1 hd
    obtain ⟨normalized, valid⟩ := Option.filter_eq_some_iff.1 kept
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 normalized
    have ne_zero : z ≠ 0 := by
      rintro rfl
      exact (of_decide_eq_true valid).2.1 (funext fun j => by simp [normal])
    exact content_normal ne_zero ▸ Nat.gcd_dvd_right ..
  · obtain ⟨_, _, dvd⟩ := hr.2 (some d) (by simpa using hd)
    exact dvd d rfl

/-- A matrix with independent uniform entries is uniform. -/
private theorem uniformLaw_matrix :
    ((List.range (P.n * P.m)).mapM fun _ => uniformBelow P.q).map P.matrix = uniformLaw (P.Mat P.m) := by
  let reshape (x : Fin (P.n * P.m) → ZMod P.q) : P.Mat P.m := of fun i j => x (finProdFinEquiv (i, j))
  have bijective : reshape.Bijective :=
    ((finProdFinEquiv.symm.arrowCongr (.refl _)).trans (.curry ..)).bijective
  have matrix_eq (x : Fin (P.n * P.m) → ℕ) : P.matrix (List.ofFn x) = reshape fun k => x k := by
    ext i j
    have index : i * P.m + j = finProdFinEquiv (i, j) := by simp [mul_comm, add_comm]
    simp only [Par.matrix, reshape, of_apply, index, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt,
      dite_true, Option.getD_some]
  rw [← PMF.map_uniform_of_bijective bijective, ← PMF.pi_uniform, ← map_uniformBelow_zmod, ← PMF.map_pi,
    PMF.mapM_range]
  simp only [PMF.map_map, matrix_eq]

/-- The divisor `d` is missed only if all `T` calls, on independent uniform instances, miss it. -/
theorem Ok.pr_divisors (h : Ok P O δ ε) : ((divisors P).law (.one O)).prob {D | P.d ∉ D} ≤ 0.9 ^ P.n := by
  let gcd (A : P.Mat P.m) (o : Option (Fin P.m → ℤ)) : Option ℕ :=
    (o.filter fun z => Par.Collides { P with d := content z } A z).map content
  let trial : PMF (Option ℕ) := (((List.range (P.n * P.m)).mapM fun _ => O (.inl (.inl P.q)) : PMF (List ℕ)).bind
    fun entries => ((collide P (P.matrix entries)).law (.one O)).map (gcd (P.matrix entries)))
  have dist : (divisors P).Dist (.one O)
      (((List.range P.T).mapM fun _ => trial).map fun r => (r.filterMap id).dedup) :=
    (Law.mapA fun _ _ => .bind (.mapA fun _ _ => .ask rfl) fun _ _ =>
      .step_bind ((dist_collide _).halts.map_step _)).map_step _
  have once : trial.prob {o | o ≠ some P.d} ≤ P.miss fun A => (collide P A).law (.one O) := by
    simp only [trial, h.draws (.inl P.q) (NeZero.pos P.q), exactLaw, Par.miss, ← uniformLaw_matrix, PMF.ex_map_eq,
      PMF.pr_bind, PMF.pr_map]
    refine PMF.ex_le_ex fun entries _ => PMF.pr_mono _ ?_
    rintro _ missed ⟨z, rfl, valid⟩
    have gcd_eq : content z = P.d := valid.2.2.2
    have own : Par.Collides { P with d := content z } (P.matrix entries) z := gcd_eq ▸ valid
    exact missed (by simp [gcd, own, ← gcd_eq])
  calc _ = trial.prob {o | o ≠ some P.d} ^ P.T := by
        rw [dist.law_eq, PMF.pr_map, PMF.mapM_const, List.length_range, ← PMF.pr_samples_forall]
        exact congrArg _ (by ext; simp [List.forall_mem_ne'])
    _ ≤ (P.miss fun A => (collide P A).law (.one O)) ^ P.T := by gcongr
    _ ≤ _ := miss_amplify.ge.trans h.miss_le

/-- `y ∈ Λ` -/
theorem Par.Collides.mem {l : List (Sample P.n)} {r : List ℕ} {z} (hB : Indep (cols B)) (hd : P.d ∣ P.q)
    (h : P.Collides (P.lift B l r) z) (hl : ∀ x ∈ l, x.1 ∈ listSpan ℤ (cols B)) :
    (P.result l z).1 ∈ listSpan ℤ (cols B) := by
  let a (j : Fin P.M) := latCoef B (l.getD j (0, 0)).1
  have coords (j : Fin P.M) : (l.getD j (0, 0)).1 = B *ᵥ fun i => (a j i : ℚ) := (mulVec_latCoef hB
    (List.getD_of_forall (p := fun x : Sample P.n => x.1 ∈ listSpan ℤ (cols B)) (d := (0, 0)) hl (zero_mem _) j)).symm
  have dvd (i) : (P.q : ℤ) ∣ ∑ j, z j * a j i := by
    refine h.dvd_sum (A₀ := fun i j => a j i)
      (A' := fun i j => (r.getD (i * P.M + j) 0 : ℕ) - a j i / (P.q / P.d : ℕ)) hd (fun i j => ?_) i
    refine congrArg Int.cast ?_
    rw [Int.emod_def]
    ring
  choose k hk using dvd
  refine mem_spanZ_cols.2 ⟨k, ?_⟩
  rw [Par.result, eq_inv_smul_iff₀ (NeZero.ne (P.q : ℚ)), ← mulVec_smul]
  simp only [coords, ← mulVec_smul, ← mulVec_sum]
  congr 1
  funext i
  simpa using congrArg (Int.cast : ℤ → ℚ) (hk i).symm

/-- First a law is chosen (or there is a failure), then a sample. -/
@[expose] noncomputable def run {α : Type} (K : PMF (Option (PMF α))) : PMF (Option α) :=
  K.bind (·.elim (.pure none) (·.map some))

/-- The law of the output, given the residues `x`, the squared parameters `v` and the answer `z`. -/
private noncomputable def outLaw (B : QMat P.n) (x : Fin P.M → Fin P.n → ℕ) (v : Fin P.M → ℚ) (z : Fin P.M → ℤ) :
    PMF (Sample P.n) :=
  (quotLaw B (P.q / P.d) P.q x v z).map (·, (∑ j, (z j : ℚ) ^ 2 * v j) / P.q ^ 2)

/-- What is known of the answer `z` after a successful call. -/
private structure Answered (P : Par) (x : Fin P.M → Fin P.n → ℕ) (z : Fin P.M → ℤ) : Prop where
  ne_zero : z ≠ 0
  gcd : content z = P.d
  ker : ∀ i, (P.q : ℤ) ∣ ∑ j, z j * x j i
  sq_le : ∑ j, z j ^ 2 ≤ P.b2
  abs_le : ∀ j, |z j| ≤ P.bi

/-- The query as a function of the residues. -/
private def liftRes (x : Fin P.M → Fin P.n → ZMod (P.q / P.d)) (r : List ℕ) : P.Mat P.M := of fun i j =>
  (((x j i).val + P.q / P.d * r.getD (i * P.M + j) 0 : ℕ) : ZMod P.q)

private theorem neZero_div (hd : P.d ∣ P.q) : NeZero (P.q / P.d) :=
  ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) hd) (Nat.pos_of_dvd_of_pos hd (NeZero.pos _))).ne'⟩

/-- `A + q' A'` is uniform. -/
private theorem uniformLaw_liftRes (hd : P.d ∣ P.q) [NeZero (P.q / P.d)] :
    ((uniformLaw _).bind fun x => ((List.range (P.n * P.M)).mapM fun _ => uniformBelow P.d).map (liftRes x)) =
      uniformLaw (P.Mat P.M) := by
  have d_eq : P.d - 1 + 1 = P.d := Nat.sub_add_cancel (Nat.pos_of_dvd_of_pos hd (NeZero.pos _))
  let entry (p : ZMod (P.q / P.d) × Fin (P.d - 1 + 1)) : ℕ := p.1.val + P.q / P.d * p.2
  have entry_lt (p) : entry p < P.q :=
    calc entry p < P.q / P.d + P.q / P.d * p.2 := Nat.add_lt_add_right (ZMod.val_lt p.1) _
      _ = P.q / P.d * (p.2 + 1) := by ring
      _ ≤ P.q / P.d * P.d := by gcongr; omega
      _ = P.q := Nat.div_mul_cancel hd
  have entry_inj : Function.Injective fun p => (entry p : ZMod P.q) := fun p p' same => by
    have sum_eq : entry p = entry p' := by simpa only [ZMod.val_cast_of_lt (entry_lt _)] using congrArg ZMod.val same
    have low : p.1.val = p'.1.val := by
      simpa [entry, Nat.mod_eq_of_lt (ZMod.val_lt _)] using congrArg (· % (P.q / P.d)) sum_eq
    have high : P.q / P.d * p.2 = P.q / P.d * p'.2 := by
      simpa only [entry, low, Nat.add_left_cancel_iff] using sum_eq
    exact Prod.ext (ZMod.val_injective _ low) (Fin.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos _) high))
  let query (p : (Fin P.M → Fin P.n → ZMod (P.q / P.d)) × (Fin (P.n * P.M) → Fin (P.d - 1 + 1))) :=
    liftRes p.1 (List.ofFn fun i => (p.2 i : ℕ))
  have query_apply (p i j) : query p i j = entry (p.1 j i, p.2 (finProdFinEquiv (i, j))) := by
    have index : i * P.M + j = finProdFinEquiv (i, j) := by simp [mul_comm, add_comm]
    simp only [query, liftRes, of_apply, index, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, dite_true]
    rfl
  have query_inj : query.Injective := fun p p' same => by
    have entries (i j) : (p.1 j i, p.2 (finProdFinEquiv (i, j))) = (p'.1 j i, p'.2 (finProdFinEquiv (i, j))) :=
      entry_inj ((query_apply p i j).symm.trans (same ▸ query_apply p' i j))
    refine Prod.ext (funext₂ fun j i => congrArg Prod.fst (entries i j)) (funext fun k => ?_)
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    exact congrArg Prod.snd (entries i j)
  rw [PMF.mapM_range, uniformBelow, ← PMF.map_pi, PMF.pi_uniform,
    ← PMF.map_uniform_of_bijective ((Fintype.bijective_iff_injective_and_card _).2 ⟨query_inj, ?_⟩)]
  · simp only [PMF.uniform_prod, PMF.map_bind, PMF.map_map, query]
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Matrix, d_eq]
    rw [← pow_mul, ← pow_mul, mul_comm P.M, ← mul_pow, Nat.div_mul_cancel hd]

/-- The residues `a_i` are nearly uniform, and given them the samples are discrete Gaussians on the cosets. -/
private theorem exists_combine (h : Ok P O δ ε) (hB : Fit B ε e) {w : List ℚ} (len : w.length = P.M)
    (hw : ∀ s ∈ w, P.q ^ 2 * e ≤ s) : ∃ K : PMF (Option (PMF (Sample P.n))), K.prob {none} ≤ 0.9 ^ P.n ∧
      ((gaussList B w).bind fun l => (combine P B l).law (.one O)).totalVariation (run K) ≤ 2 * P.M * ε ∧
      ∀ μ, some μ ∈ K.support → ∃ x v z, Answered P x z ∧ (∀ j, v j ∈ w) ∧ μ = outLaw B x v z := by
  have := neZero_div h.dvd
  obtain ⟨v, rfl⟩ : ∃ v : Fin P.M → ℚ, w = List.ofFn v := ⟨fun j => w[j], List.ext_getElem (by simp [len]) (by simp)⟩
  have v_mem (j) : v j ∈ List.ofFn v := List.mem_ofFn.2 ⟨j, rfl⟩
  have v_pos (j) : 0 < v j := lt_of_lt_of_le (by num [hB.pos h]) (hw _ (v_mem j))
  have wide (j) : (P.q / P.d : ℕ) * smoothingParameter ε (latB B) ≤ √(v j) :=
    le_sqrt_of_sq_le (hB.div_mul_le.trans (mod_cast hw _ (v_mem j)))
  choose ρ near split using fun j => exists_residue hB.indep h.ε_pos (sqrt_pos.2 (mod_cast v_pos j)) (wide j)
  set R := (List.range (P.n * P.M)).mapM fun _ => uniformBelow P.d
  let answer (x : Fin P.M → Fin P.n → ZMod (P.q / P.d)) (r : List ℕ) := (amplify P (liftRes x r)).law (.one O)
  let K x := R.bind fun r => (answer x r).map (·.map (outLaw B (fun j i => (x j i).val) v))
  refine ⟨(uniformLaw _).bind K, le_trans ?_ h.miss_le, ?_, fun μ hμ => ?_⟩
  · rw [Par.miss, ← uniformLaw_liftRes h.dvd, PMF.HasEx.ex_bind]
    simp only [K, PMF.pr_bind, PMF.pr_map, PMF.ex_map_eq]
    refine PMF.ex_le_ex fun x _ => PMF.ex_le_ex fun r _ => PMF.pr_mono _ ?_
    rintro (_ | a) <;> simp
  · let rest (p : Fin P.M → (Fin P.n → ZMod (P.q / P.d)) × QVec P.n) := R.bind fun r =>
      (answer (fun j => (p j).1) r).map (·.map (P.result (List.ofFn fun j => ((p j).2, v j))))
    have lift_eq (y : Fin P.M → QVec P.n) (r) :
        P.lift B (List.ofFn fun j => (y j, v j)) r = liftRes (fun j i => latCoef B (y j) i) r := by
      ext i j
      simp [Par.lift, liftRes, ← ZMod.val_intCast, -Int.natCast_ediv]
    have given (x) : ((PMF.pi fun j => exact (cols (((P.q / P.d : ℕ) : ℚ) • B)) √(v j)
        (B *ᵥ fun i => ((x j i).val : ℚ))).bind fun y => rest fun j => (x j, y j)) = run (K x) := by
      simp only [PMF.bind_bind, PMF.bind_map', run, K, rest]
      rw [PMF.bind_comm]
      refine congrArg R.bind (funext fun r => (PMF.bind_comm ..).trans (congrArg (PMF.bind _) (funext fun a => ?_)))
      cases a with
      | none => simp
      | some z => simp [outLaw, quotLaw, PMF.map_map, Par.result]; rfl
    calc _ = ((PMF.pi fun j => (exact (cols B) √(v j) 0).map fun y =>
            (fun i => (latCoef B y i : ZMod (P.q / P.d)), y)).bind rest).totalVariation _ := by
          same_draws [gaussList, PMF.mapM_ofFn, gaussS, ← PMF.map_pi, (dist_combine B _).law_eq,
            h.draws (.inl P.d) h.valid.d_pos, lift_eq]
      _ = ((PMF.pi ρ).bind fun x => run (K x)).totalVariation ((uniformLaw _).bind fun x => run (K x)) := by
          same_draws [split, PMF.pi_bind, ← PMF.map_pi, given, run]
      _ ≤ (PMF.pi ρ).totalVariation (PMF.pi fun _ => uniformLaw _) := by
          rw [PMF.pi_uniform]
          exact PMF.tv_bind_left ..
      _ ≤ _ := (PMF.tv_pi_le_card_mul near).trans_eq (by simp; ring)
  · simp only [K, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Option.map_eq_some_iff] at hμ
    obtain ⟨x, -, r, -, a, ha, z, rfl, rfl⟩ := hμ
    have collides : P.Collides (liftRes x r) z := collides_of_mem_support ha z rfl
    have ker := collides.dvd_sum (A₀ := fun i j => (x j i).val) (A' := fun i j => (r.getD (i * P.M + j) 0 : ℕ)) h.dvd
      fun i j => by simp [liftRes, -Int.natCast_ediv]
    obtain ⟨⟨sq_le, abs_le⟩, ne_zero, -, gcd⟩ := collides
    exact ⟨_, v, z, ⟨ne_zero, gcd, ker, sq_le, abs_le⟩, v_mem, rfl⟩

/-- [MP13] Lemma 3.6, first item: up to the stated errors, the output is drawn from a law `μ` (the law given the query
and the answer) with `E ‖y‖² ≤ (β √n / q)² max s_i²` and `Pr[y ∈ H] ≤ 9/10`. -/
theorem combine_first (h : Ok P O δ ε) (hB : Fit B ε e) {w : List ℚ} (len : w.length = P.M) {b : ℚ}
    (hw : ∀ s ∈ w, s ∈ Set.Icc (2 * P.q ^ 2 * e) b) : ∃ K : PMF (Option (PMF (Sample P.n))), K.prob {none} ≤ 0.9 ^ P.n ∧
      ((gaussList B w).bind fun l => (combine P B l).law (.one O)).totalVariation (run K) ≤ 2 * P.M * ε ∧
        ∀ μ, some μ ∈ K.support → ∃ (ν : PMF (QVec P.n)) (s : ℚ), μ = ν.map (·, s) ∧ ν.HasEx (P02.normSq ·) ∧
          ν.expectation (P02.normSq ·) ≤ P.b2 * P.n * b / P.q ^ 2 ∧
          ∀ H : Submodule ℝ (Vec (Fin P.n)), H ≠ ⊤ → ν.prob {y | toSpace y ∈ H} ≤ 9 / 10 := by
  have scale_pos : 0 < P.q ^ 2 * e := by num [hB.pos h]
  obtain ⟨K, fail, near, given⟩ := exists_combine h hB len fun s hs => le_trans (by linarith) (hw s hs).1
  refine ⟨K, fail, near, fun μ hμ => ?_⟩
  obtain ⟨x, v, z, hz, hv, rfl⟩ := given μ hμ
  have wide (j) : 2 * ((P.q / P.d : ℕ) * smoothingParameter ε (latB B)) ^ 2 ≤ v j :=
    calc _ ≤ 2 * (P.q ^ 2 * e : ℝ) := by gcongr; exact hB.div_mul_le
      _ ≤ v j := mod_cast (mul_assoc ..).ge.trans (hw _ (hv j)).1
  exact ⟨_, _, rfl, quotLaw_first (b := (P.b2 : ℚ)) h.n_pos hB.indep h.ε_pos h.ε_le h.M_le (neZero_div h.dvd).ne
    (NeZero.ne P.q) hz.ne_zero wide (fun j => (hw _ (hv j)).2) (mod_cast hz.sq_le)⟩

/-- The consequence of the first item that Theorem 3.8 uses (Markov's inequality). -/
theorem pr_combine_bad (h : Ok P O δ ε) (hB : Fit B ε e) {w : List ℚ} (len : w.length = P.M) {b : ℚ}
    (hw : ∀ s ∈ w, s ∈ Set.Icc (2 * P.q ^ 2 * e) b) {H : Submodule ℝ (Vec (Fin P.n))} (hH : H ≠ ⊤) :
    ((gaussList B w).bind fun l => (combine P B l).law (.one O)).prob
      {o | ¬∃ x ∈ o, toSpace x.1 ∉ H ∧ P02.normSq x.1 ≤ 20 * P.b2 * P.n * b / P.q ^ 2} ≤
        19 / 20 + 2 * P.M * P.unit ε := by
  obtain ⟨s, hs⟩ := List.exists_mem_of_length_pos (len ▸ h.M_pos)
  have b_pos : 0 < b := lt_of_lt_of_le (by num [hB.pos h]) ((hw s hs).1.trans (hw s hs).2)
  have mean_pos : (0 : ℝ) < P.b2 * P.n * b / P.q ^ 2 := by num [h.n_pos, h.b2_pos]
  obtain ⟨K, fail, near, first⟩ := combine_first h hB len hw
  set bad := {o : Option (Sample P.n) | ¬∃ x ∈ o, toSpace x.1 ∉ H ∧ P02.normSq x.1 ≤ 20 * P.b2 * P.n * b / P.q ^ 2}
  have given (μ) (hμ : some μ ∈ K.support) : (μ.map some).prob bad ≤ 19 / 20 := by
    obtain ⟨ν, s, rfl, finite, mean, subspace⟩ := first μ hμ
    let long := {y : QVec P.n | 20 * (P.b2 * P.n * b / P.q ^ 2 : ℝ) ≤ P02.normSq y}
    have markov : ν.prob long ≤ 1 / 20 := by
      refine (ν.pr_le_ex_div (fun y _ => norm_vecR_sq y ▸ sq_nonneg _) (by positivity) finite).trans ?_
      rw [div_le_iff₀ (by positivity)]
      linarith
    have bad_subset : (fun y => some (y, s)) ⁻¹' bad ⊆ {y | toSpace y ∈ H} ∪ long := fun y hy => by
      by_contra good
      refine hy ⟨_, rfl, fun mem => good (.inl mem), ?_⟩
      have short : (P02.normSq y : ℝ) < 20 * (P.b2 * P.n * b / P.q ^ 2) := not_le.1 fun le => good (.inr le)
      exact_mod_cast short.le.trans_eq (by ring : _ = (20 * P.b2 * P.n * b / P.q ^ 2 : ℝ))
    rw [PMF.map_map, PMF.pr_map]
    linarith [ν.pr_mono bad_subset, ν.pr_union_le {y | toSpace y ∈ H} long, subspace H hH]
  have total : (run K).prob bad ≤ 19 / 20 + K.prob {none} := by
    refine PMF.pr_bind_le_add_pr (by norm_num) ?_
    rintro (_ | μ) hμ ne
    exacts [absurd rfl ne, given μ hμ]
  calc _ ≤ 19 / 20 + K.prob {none} + 2 * P.M * ε := (PMF.pr_le_add_tv ..).trans (add_le_add total near)
    _ ≤ 19 / 20 + 2 * P.M * 0.9 ^ P.n + 2 * P.M * ε := by
        gcongr
        exact fail.trans (le_mul_of_one_le_left (by positivity) (by num [h.M_pos]))
    _ = _ := by rw [Par.unit]; ring

omit [NeZero P.q] in
/-- `min s_i / q ≤ s ≤ (β/q) max s_i` -/
private theorem Answered.width_mem {x z} {v : Fin P.M → ℚ} {a b : ℚ} (hz : Answered P x z) (ha : 0 ≤ a)
    (hv : ∀ j, v j ∈ Set.Icc a b) :
    (∑ j, (z j : ℚ) ^ 2 * v j) / P.q ^ 2 ∈ Set.Icc (a / P.q ^ 2) (P.b2 * b / P.q ^ 2) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hz.ne_zero
  have v_nonneg (j) : 0 ≤ v j := ha.trans (hv j).1
  constructor <;> refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  · calc a = 1 * a := (one_mul a).symm
      _ ≤ (z j : ℚ) ^ 2 * v j := by gcongr; exacts [mod_cast sq_pos_of_ne_zero hj, (hv j).1]
      _ ≤ _ := Finset.single_le_sum (fun j _ => mul_nonneg (sq_nonneg (z j : ℚ)) (v_nonneg j)) (Finset.mem_univ j)
  · calc _ ≤ ∑ j, (z j : ℚ) ^ 2 * b := by gcongr with j; exact (hv j).2
      _ = (∑ j, (z j : ℚ) ^ 2) * b := (Finset.sum_mul ..).symm
      _ ≤ P.b2 * b := by gcongr; exacts [(v_nonneg j).trans (hv j).2, mod_cast hz.sq_le]

/-- [MP13] Lemma 3.6, the bounds for `s` and the second item. -/
theorem mixed_combine (h : Ok P O δ ε) (hB : Fit B ε e) {w : List ℚ} (len : w.length = P.M) {a b : ℚ}
    (ha : P.hi e ≤ a) (hw : ∀ s ∈ w, s ∈ Set.Icc a b) :
    Mixed B (Set.Icc (a / P.q ^ 2) (P.b2 * b / P.q ^ 2)) (6 * P.n * P.M * P.unit ε)
      ((gaussList B w).bind fun l => (combine P B l).law (.one O)) := by
  set W := Set.Icc (a / P.q ^ 2) (P.b2 * b / P.q ^ 2)
  have a_pos : 0 < a := (h.valid.hi_pos (hB.pos h)).trans_le ha
  have scale_le : P.q ^ 2 * e ≤ P.hi e := by
    unfold Par.hi
    num [hB.pos h, h.bi_pos]
  obtain ⟨K, fail, near, given⟩ := exists_combine h hB len fun s hs => scale_le.trans (ha.trans (hw s hs).1)
  have second (μ) (hμ : some μ ∈ K.support) : Mixed B W (4 * P.n * P.M * ε) (μ.map some) := by
    obtain ⟨x, v, z, hz, hv, rfl⟩ := given μ hμ
    have wide (j) : 2 * (P.bi * (P.q / P.d : ℕ) * smoothingParameter ε (latB B)) ^ 2 ≤ v j :=
      calc _ = 2 * P.bi ^ 2 * ((P.q / P.d : ℕ) * smoothingParameter ε (latB B)) ^ 2 := by ring
        _ ≤ 2 * P.bi ^ 2 * (P.q ^ 2 * e) := by gcongr; exact hB.div_mul_le
        _ = P.hi e := by push_cast [Par.hi]; ring
        _ ≤ v j := mod_cast ha.trans (hw _ (hv j)).1
    refine ((mixed_gaussS (hz.width_mem a_pos.le fun j => hw _ (hv j))).of_tv ?_).mono (add_zero _).le
    exact (PMF.tv_map_le ..).trans ((PMF.tv_map_le ..).trans (tv_quotLaw h.n_pos hB.indep h.ε_pos
      (Nat.mul_div_cancel' h.dvd) (NeZero.ne _) hz.gcd hz.ker hz.abs_le wide))
  have inhabited : a / P.q ^ 2 ∈ W := by
    obtain ⟨s, hs⟩ := List.exists_mem_of_length_pos (len ▸ h.M_pos)
    have a_le : a ≤ b := (hw s hs).1.trans (hw s hs).2
    refine ⟨le_rfl, div_le_div_of_nonneg_right (a_le.trans ?_) (sq_nonneg _)⟩
    exact le_mul_of_one_le_left (a_pos.le.trans a_le) (mod_cast h.b2_pos)
  have total : Mixed B W (K.prob {none} + 4 * P.n * P.M * ε) (run K) := by
    refine .bind_add_pr inhabited (by num [h.ε_pos]) ?_
    rintro (_ | μ) hμ ne
    exacts [absurd rfl ne, second μ hμ]
  have M_le : (P.M : ℝ) ≤ P.n * P.M := le_mul_of_one_le_left (by positivity) (mod_cast h.n_pos)
  refine (total.of_tv near).mono ?_
  calc _ ≤ 2 * (P.n * P.M) * ε + (6 * (P.n * P.M) * 0.9 ^ P.n + 4 * P.n * P.M * ε) := by
        gcongr
        exact fail.trans (le_mul_of_one_le_left (by positivity) (by num [h.M_pos]))
    _ = _ := by rw [Par.unit]; ring

end QL.MP13
