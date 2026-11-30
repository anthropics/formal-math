/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.PartTwo.Rdx
import QL.Poly.Tactic.Reuse.Keep
public import QL.P03.Invert.Algorithm
import QL.Run.Texts.Compose
import QL.Lattice.Lwe.SIS
import QL.Prob.Test.Solvers
import QL.Num.Logs.Basic
import QL.Lattice.Euclid.Flag.Basic

/-! # Paper 3, Lemmas 19.2, 19.3 and Corollary 19.4: solvers for SIVP and for LWE -/

public section

namespace QL.P03

open QL.Common Matrix Alg Submodule Real Euclid
open scoped ENNReal

/-! ## Lemma 19.2: success amplification and passage to smaller ranks for SIVP -/

section
variable {S : Interface} {n n' j : ℕ} {γ : ℝ}

/-- Coins and an oracle for SIVP in rank `n`. -/
abbrev SivpAsk (n : ℕ) : Interface := Ask (RatMatrix n n) fun _ => Family n

/-- The answer `o` is a solution of `SIVP_γ` for `B`. -/
abbrev Solved (γ : ℝ) (B : RatMatrix n n) (o : Option (Family n)) : Prop := ∃ v ∈ o, (SIVP n γ).IsSolution B v

/-! ### Part (a) -/

section
variable {B : RatMatrix n n} {v v' : Family n} {t : Alg S (Option (Family n))} {L : Laws S} {ans : AllowedAnswers S}

theorem sol_of_le (h : (SIVP n γ).IsSolution B v) (full : AreIndependentLatticeVectors B v')
    (le : ∀ i, ∃ l, ‖toSpace (v' i)‖ ≤ ‖toSpace (v l)‖) : (SIVP n γ).IsSolution B v' :=
  ⟨full, fun i => (le i).elim fun l hl => hl.trans (h.2 l)⟩

private theorem iSup_le_of_maxSq_le (le : maxSq v' ≤ maxSq v) :
    (⨆ l, ‖toSpace (v' l)‖) ≤ ⨆ l, ‖toSpace (v l)‖ := by
  have nonneg : 0 ≤ ⨆ l, ‖toSpace (v l)‖ := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun i => ?_) nonneg
  have le_max : v' i ⬝ᵥ v' i ≤ maxSq v := ((Finset.fold_max_le _).1 le).2 i (Finset.mem_univ i)
  obtain nonpos | ⟨l, -, hl⟩ := (Finset.le_fold_max _).1 le_max
  · exact (norm_pt_two _).trans_le ((Real.sqrt_eq_zero'.2 (mod_cast nonpos)).trans_le nonneg)
  · refine le_trans ?_ (Finite.le_ciSup (fun l => ‖toSpace (v l)‖) l)
    simp only [norm_pt_two]
    exact Real.sqrt_le_sqrt (mod_cast hl)

private theorem sol_of_iSup_le (h : (SIVP n γ).IsSolution B v) (full : AreIndependentLatticeVectors B v')
    (le : (⨆ l, ‖toSpace (v' l)‖) ≤ ⨆ l, ‖toSpace (v l)‖) : (SIVP n γ).IsSolution B v' := by
  refine sol_of_le h full fun i => ?_
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨l, attained⟩ := exists_eq_ciSup_of_finite (f := fun l => ‖toSpace (v l)‖)
  exact ⟨l, (Finite.le_ciSup (fun l => ‖toSpace (v' l)‖) i).trans (le.trans attained.ge)⟩

/-- P03 Lemma 19.2 (a). -/
theorem bestOfRuns : BestOfRuns := fun n γ hγ => .intro (total_SIVP hγ).exists_orc fun 𝒪 h B hB j => by
  have one_fails : (𝒪 B).prob {o | Solved γ B o}ᶜ ≤ 1 / 3 := by
    have succeeds : 2 / 3 ≤ (𝒪 B).prob {o | Solved γ B o} := h B hB
    linarith [(𝒪 B).pr_compl {o | Solved γ B o}]
  rw [sub_le_comm, ← PMF.pr_compl]
  calc _ ≤ (PMF.pi fun _ : Fin j => 𝒪 B).prob (Set.univ.pi fun _ => {o | Solved γ B o}ᶜ) := by
        refine PMF.pr_mono _ fun a bad i _ ⟨v, answer, hv⟩ => bad ⟨⟨i, v, answer, hv.1⟩, ?_⟩
        exact fun _ _ _ full min => sol_of_iSup_le hv full (min i v answer hv.1)
    _ = (𝒪 B).prob {o | Solved γ B o}ᶜ ^ j := by rw [PMF.pr_pi_univ_pi, Finset.prod_const, Finset.card_fin]
    _ ≤ (1 / 3) ^ j := pow_le_pow_left₀ (PMF.pr_nonneg ..) one_fails j
    _ = 1 / 3 ^ j := by rw [div_pow, one_pow]

/-- The answer that `best` chooses. -/
theorem le_pr_pick (hγ : 1 ≤ γ) {𝒪 : RandomFunction (RatMatrix n n) fun _ => Family n} (h : 𝒪.Solves (SIVP n γ) (2 / 3))
    (hB : HasIndependentColumns B) : 1 - 1 / 3 ^ j ≤ (((𝒪 B).samples j).map (pick B)).prob {o | Solved γ B o} := by
  classical
  rw [PMF.samples, PMF.map_comp, PMF.pr_map]
  refine ((bestOfRuns n γ hγ).2 𝒪 h B hB j).trans (PMF.pr_mono _ fun a ⟨⟨i, v, answer, full⟩, good⟩ => ?_)
  have mem {w} : w ∈ ((List.ofFn a).filterMap id).filter (fun v => decide (AreIndependentLatticeVectors B v)) ↔
      (∃ i, a i = some w) ∧ AreIndependentLatticeVectors B w := by simp [List.mem_ofFn]
  obtain ⟨w, listed, chosen, least⟩ := List.exists_argmin maxSq (List.ne_nil_of_mem (mem.2 ⟨⟨i, answer⟩, full⟩))
  obtain ⟨⟨i', answer'⟩, full'⟩ := mem.1 listed
  exact ⟨w, chosen, good i' w answer' full' fun i'' v'' answer'' full'' =>
    iSup_le_of_maxSq_le (least _ (mem.2 ⟨⟨i'', answer''⟩, full''⟩))⟩

theorem dist_best {μ} (h : t.Dist L μ) : (best j B t).Dist L ((μ.samples j).map (pick B)) :=
  h.samples.bind fun _ _ => .step _

theorem asks_best {ok} (h : t.Asks ans ok) : (best j B t).Asks ans ok :=
  (Asks.collect fun _ _ => h).bind fun _ _ => .step

theorem wp_best {p τ T} (h : t.wp (L.fn p) τ 0 ≤ T) : (best j B t).wp (L.fn p) τ 0 ≤ j * (T + τ) + τ :=
  wp_collect_le fun _ _ => h

end

/-! ### Part (b) -/

section
variable {B : RatMatrix n' n'} {c : ℚ}

/-- `minᵢ ‖b̃ᵢ‖ ≤ λ₁` -/
private theorem le_lam_one (h : HasIndependentColumns B) (hn : 1 ≤ n') {r : ℝ}
    (le : ∀ i, r ≤ ‖InnerProductSpace.gramSchmidt ℝ (fun j => toSpace (B.col j)) i‖) :
    r ≤ successiveMinimum (latticeOf B) 1 :=
  (isBasis_spannedLattice (h.linearIndependent)).le_lam_one hn le

private theorem col_pad_of_le {j : Fin n} (hj : n' ≤ j.1) : (pad n c B).col j = Pi.single j c := by
  have zero : (incl n n')ᵀ.col j = 0 := funext fun i => ite_eq_right (by omega)
  have vanishes (X : RatMatrix n n') (i) : (X * (incl n n')ᵀ) i j = 0 := by
    change (X *ᵥ (incl n n')ᵀ.col j) i = 0
    rw [zero, mulVec_zero, Pi.zero_apply]
  funext i
  simp [pad, col_apply, vanishes, one_apply, Pi.single_apply]

variable (le : n' ≤ n)
include le

theorem incl_transpose_mulVec (v : RatVector n) : (incl n n')ᵀ *ᵥ v = v ∘ Fin.castLE le := funext fun j => by
  have same (i : Fin n) : i.1 = j.1 ↔ i = j.castLE le := by simp [Fin.ext_iff]
  simp [incl, mulVec, dotProduct, same]

theorem incl_transpose_mul : (incl n n')ᵀ * incl n n' = 1 := Matrix.ext fun i j =>
  (congrFun (incl_transpose_mulVec le ((incl n n').col j)) i).trans (by simp [incl, one_apply, Fin.ext_iff])

theorem incl_transpose_mul_pad : (incl n n')ᵀ * pad n c B = B * (incl n n')ᵀ := by
  simp [pad, Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, incl_transpose_mul le]

theorem pad_mul_incl : pad n c B * incl n n' = incl n n' * B := by
  simp [pad, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, incl_transpose_mul le]

theorem isBasis_pad (h : HasIndependentColumns B) (hc : c ≠ 0) : HasIndependentColumns (pad n c B) := by
  refine isBasis_iff_injective.2 ((injective_iff_map_eq_zero (pad n c B).mulVecLin).2 fun x (hx : _ *ᵥ x = 0) => ?_)
  have proj_zero : (incl n n')ᵀ *ᵥ x = 0 := by
    refine isBasis_iff_injective.1 h ?_
    rw [mulVec_mulVec, ← incl_transpose_mul_pad le (c := c), ← mulVec_mulVec, hx, mulVec_zero, mulVec_zero]
  simpa [pad, add_mulVec, smul_mulVec, sub_mulVec, ← mulVec_mulVec, proj_zero, hc] using hx

theorem norm_proj_le (v : RatVector n) : ‖toSpace ((incl n n')ᵀ *ᵥ v)‖ ≤ ‖toSpace v‖ := by
  rw [norm_pt_two, norm_pt_two, incl_transpose_mulVec le]
  refine Real.sqrt_le_sqrt (Rat.cast_le.2 ?_)
  exact (Finset.sum_map _ (Fin.castLEEmb le) fun i => v i * v i).ge.trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ => mul_self_nonneg _)

/-- The projections of `n` linearly independent vectors of `L` contain `n'` linearly independent vectors of `L'`. -/
private theorem isFull_select [Methods] {w : Family n} (hw : AreIndependentLatticeVectors (pad n c B) w) :
    let v := (selectTask n n').run fun i => (incl n n')ᵀ *ᵥ w i
    AreIndependentLatticeVectors B v ∧ ∀ i, ∃ l, ‖toSpace (v i)‖ ≤ ‖toSpace (w l)‖ := by
  have onto : LinearMap.range (incl n n')ᵀ.mulVecLin = ⊤ := LinearMap.range_eq_top.2 fun x =>
    ⟨incl n n' *ᵥ x, by rw [mulVecLin_apply, mulVec_mulVec, incl_transpose_mul le, one_mulVec]⟩
  have spans : span ℚ (Set.range fun i => (incl n n')ᵀ *ᵥ w i) = ⊤ := by
    rw [← onto, ← Submodule.map_top, ← hw.2.span_eq_top_of_card_eq_finrank' (by simp), map_span, ← Set.range_comp]
    rfl
  obtain ⟨indep, among⟩ := Search.Method.spec (A := selectTask n n') _ spans
  choose l hl using among
  refine ⟨⟨fun a => ?_, indep⟩, fun a => ⟨l a, (congrArg _ (congrArg _ (hl a))).ge.trans (norm_proj_le le _)⟩⟩
  obtain ⟨z, hz⟩ := mem_latP.1 (hw.1 (l a))
  refine mem_latP.2 ⟨z ∘ Fin.castLE le, (hl a).symm.trans ?_⟩
  beta_reduce
  rw [hz, mulVec_mulVec, incl_transpose_mul_pad le, ← mulVec_mulVec, incl_transpose_mulVec le]
  rfl

private theorem col_pad_of_lt {j : Fin n} (hj : j.1 < n') : (pad n c B).col j = incl n n' *ᵥ B.col ⟨j, hj⟩ := by
  have unit : (incl n n').col ⟨j, hj⟩ = Pi.single j 1 := funext fun i => by simp [incl, Pi.single_apply, Fin.ext_iff]
  rw [← col_mul_eq_mulVec_col, ← pad_mul_incl le (c := c), col_mul_eq_mulVec_col, unit, mulVec_single_one]

private theorem incl_mem {v : RatVector n'} (hv : toSpace v ∈ latticeOf B) :
    toSpace (incl n n' *ᵥ v) ∈ latticeOf (pad n c B) := by
  obtain ⟨z, rfl⟩ := mem_latP.1 hv
  have extend : ratV (fun i : Fin n => ∑ l : Fin n', if i.1 = l.1 then z l else 0) = incl n n' *ᵥ ratV z := by
    funext i
    simp [incl, mulVec, dotProduct]
  exact mem_latP.2 ⟨_, by rw [extend, mulVec_mulVec, mulVec_mulVec, pad_mul_incl le]⟩

private theorem norm_incl (v : RatVector n') : ‖toSpace (incl n n' *ᵥ v)‖ = ‖toSpace v‖ := by
  rw [norm_pt_two, norm_pt_two, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, incl_transpose_mul le, one_mulVec]

/-- `λ_n(L' ⊕ c ℤ^(n - n')) = λ_n'(L')` for `0 < c ≤ λ₁(L')`. -/
theorem lam_pad (h : HasIndependentColumns B) (hn : 1 ≤ n') (hc : 0 < c) (hc' : c ≤ successiveMinimum (latticeOf B) 1) :
    successiveMinimum (latticeOf (pad n c B)) n = successiveMinimum (latticeOf B) n' := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, full, short⟩ := total_SIVP le_rfl B h
    have basis : HasIndependentColumns (pad n c (of v)ᵀ) := isBasis_pad le full.2 hc.ne'
    refine lam_le_of_linearIndependent (hn.trans le) (by simp) (fun j => ?_) basis.linearIndependent fun j => ?_ <;>
      obtain hj | hj := lt_or_ge j.1 n'
    · exact col_pad_of_lt le hj ▸ incl_mem le (full.1 _)
    · exact (col_pad_of_le hj).trans (col_pad_of_le hj).symm ▸ col_mem_latP (pad n c B) j
    · rw [col_pad_of_lt le hj, norm_incl le]
      exact (short _).trans_eq (one_mul _)
    · rw [col_pad_of_le hj]
      calc ‖toSpace (Pi.single j c)‖ = c := by simp [norm_pt_two, hc.le]
        _ ≤ successiveMinimum (latticeOf B) n' := hc'.trans (lam_mono (isLat_latP B) hn h.rk_latP.ge)
  · obtain ⟨w, full, short⟩ := total_SIVP le_rfl _ (isBasis_pad le h hc.ne')
    obtain ⟨hv, shorter⟩ := isFull_select le full
    exact lam_le_of_linearIndependent hn (by simp) hv.1 (isFull_iff.1 hv).2 fun i =>
      (shorter i).elim fun l hl => hl.trans ((short l).trans_eq (one_mul _))

variable [Methods] (h : HasIndependentColumns B)
include h

private theorem isBasis_padded : HasIndependentColumns (pad n ((belowTask n').run B) B) :=
  isBasis_pad le h (Search.Method.spec (A := belowTask n') B h).1.ne'

private theorem sol_select (hn : 1 ≤ n') {w : Family n}
    (hw : (SIVP n γ).IsSolution (pad n ((belowTask n').run B) B) w) :
    (SIVP n' γ).IsSolution B ((selectTask n n').run fun i => (incl n n')ᵀ *ᵥ w i) := by
  obtain ⟨pos, below⟩ := Search.Method.spec (A := belowTask n') B h
  obtain ⟨full, shorter⟩ := isFull_select le hw.1
  have same := lam_pad le h hn pos (le_lam_one h hn below)
  exact ⟨full, fun i => (shorter i).elim fun l hl => hl.trans ((hw.2 l).trans_eq (congrArg _ same))⟩

end

/-- One query. -/
theorem count_query {B : RatMatrix n n} {ans : AllowedAnswers (SivpAsk n)} :
    (query B).wp ((Laws.on ans).fn queryPrice) 0 0 ≤ 1 :=
  (Laws.fn_le_const (x := 0) fun _ _ => le_rfl).trans (by simp [queryPrice])

/-- The law of the output of `lower`. -/
@[expose]
noncomputable def lowerLaw [Methods] (𝒪 : RandomFunction (RatMatrix n n) fun _ => Family n) :
    RandomFunction (RatMatrix n' n') fun _ => Family n' :=
  fun B => (𝒪 (pad n ((belowTask n').run B) B)).map
    (Option.map fun w => (selectTask n n').run fun i => (incl n n')ᵀ *ᵥ w i)

private theorem dist_projected [Methods] {bd} (𝒪 : RandomFunction (RatMatrix n n) fun _ => Family n)
    (B : RatMatrix n' n') :
    (projected query (pad n ((belowTask n').run B) B)).Dist (askLaws bd 𝒪.spec) (lowerLaw (𝒪.clip bd) B) :=
  (dist_query _).bind fun _ _ => .step _

theorem dist_lower [Methods] {bd} (𝒪 : RandomFunction (RatMatrix n n) fun _ => Family n) (B : RatMatrix n' n') :
    (lower query B).Dist (askLaws bd 𝒪.spec) (lowerLaw (𝒪.clip bd) B) := .step_bind (.step_bind (dist_projected 𝒪 B))

/-- All queries are bases. -/
theorem asks_allRanks [Methods] (le : n' ≤ n) {B : RatMatrix n' n'} (hB : HasIndependentColumns B) (ans) :
    (allRanks (n := n) query B).Asks ans (Sum.elim ⊤ HasIndependentColumns) := by
  refine .bind .step fun _ below => .bind .step fun _ padded => asks_best (.bind (.ask ?_) fun _ _ => .step)
  rw [out_step.1 padded, out_step.1 below]
  exact isBasis_padded le hB

/-- There are `n` queries. -/
theorem count_allRanks [Methods] (B : RatMatrix n' n') (ans) :
    (allRanks (n := n) query B).wp ((Laws.on ans).fn queryPrice) 0 0 ≤ n :=
  (wp_best (t := projected query _) count_query).trans_eq (by simp)

/-- The remark after Definition 20.2: in rank one every basis is a solution. -/
theorem sol_rank_one (hγ : 1 ≤ γ) {B : RatMatrix 1 1} (h : HasIndependentColumns B) :
    (SIVP 1 γ).IsSolution B B.col := by
  refine ⟨h.isFull, fun i => le_trans ?_ (le_mul_of_one_le_left (lam_nonneg ..) hγ)⟩
  refine (isBasis_spannedLattice (h.linearIndependent)).le_lam_one le_rfl fun j => ?_
  obtain rfl : i = 0 := Subsingleton.elim ..
  obtain rfl : j = 0 := Subsingleton.elim ..
  exact (congrArg norm (InnerProductSpace.gramSchmidt_bot ℝ fun j => toSpace (B.col j))).ge

/-! ### Time -/

variable {Γ : Ctx} {n n' g : Γ.ι → ℕ} {γ : Γ.ι → ℝ}

@[poly] theorem poly_maxSq {v : ∀ i, Family (n i)} (hv : Poly Γ v) : Poly Γ fun i => maxSq (v i) :=
  have hn : PolyEnum Γ fun i => Fin (n i) := hv.enum_of_fun
  .finset_fold_max (.finset_univ hn) (by poly) (Poly.var.fst.rat_le Poly.var.snd) (.const 0)

/-- The lattice is formed once, not for each answer. -/
@[poly] theorem poly_pick {B : ∀ i, RatMatrix (n i) (n i)} {l : ∀ i, List (Option (Family (n i)))} (hB : Poly Γ B)
    (hl : Poly Γ l) : Poly Γ fun i => pick (B i) (l i) := by
  refine (poly_qlat hB.enum_of_matrix hB).share ?_
  keep lattice
  poly [pick]

derive_poly best as Brisk given (ht : Brisk Γ ans t)
derive_poly incl pad given unary n, unary n'

variable (hn : PolyU Γ n) (hg : PolyU Γ g) (mem : ∀ i, 1 ≤ n' i ∧ n' i ≤ n i) (le : ∀ i, γ i ≤ 2 ^ g i)
include hn hg mem le

/-- P03 Lemma 19.2 (b); answers are read up to a bound for the size of solutions. -/
theorem lower_spec : P02.Five.Rdx Γ (fun i => SIVP (n' i) (γ i)) (fun i => SIVP (n i) (γ i)) g (fun _ => lower query) ∧
    ∀ i (B : RatMatrix (n' i) (n' i)) ans, (lower (n := n i) query B).wp ((Laws.on ans).fn queryPrice) 0 0 ≤ 1 := by
  refine ⟨⟨?_, fun i B hB _ => ?_, fun i B hB => ?_, fun _ _ => id⟩, fun _ _ _ => count_query⟩
  · have basis (p : (Γ.ext (fun i => RatMatrix (n' i) (n' i)) fun i => (SIVP (n' i) (γ i)).IsInstance).ι) :
        HasIndependentColumns p.2.1 := p.2.2
    refine .bind (.step _ ?_) (.bind (.step _ ?_) (.bind (feas_query .var (polyU_solBd ?_ .var).bd) (.step _ ?_)))
    all_goals poly
  · refine .bind .step fun _ below => .bind .step fun _ padded => .bind (.ask ?_) fun _ _ => .step
    rw [out_step.1 padded, out_step.1 below]
    exact isBasis_padded (mem i).2 hB
  · have padded := isBasis_padded (mem i).2 hB
    have solved := prob_query_le (A := SIVP (n i) (γ i)) (p := 2 / 3) padded fun y => fits_SIVP (le i) _ y padded
    have asked := Rarely.of_spec (Ω := ⊤) solved
    refine fun ω => asked.map (P := fun o => ¬∃ y ∈ o, (SIVP (n' i) (γ i)).IsSolution B y)
      (g := Option.map fun w : Family (n i) => (selectTask _ _).run fun l => (incl (n i) (n' i))ᵀ *ᵥ w l)
      (fun _ => mt ?_) le_rfl ω
    rintro ⟨w, rfl, hw⟩
    exact ⟨_, rfl, sol_select (mem i).2 hB (mem i).1 hw⟩

omit mem le in
theorem brisk_allRanks {B : ∀ i, RatMatrix (n' i) (n' i)} (hB : Poly Γ B) (basis : ∀ i, HasIndependentColumns (B i)) :
    Brisk Γ (fun i => askAns (solBd (g i))) fun i => allRanks (n := n i) query (B i) := by
  refine .bind (.step _ ?_) (.bind (.step _ ?_)
    (Invert.best.brisk ?_ ?_ (.bind (feas_query .var (polyU_solBd ?_ .var).bd) (.step _ ?_))))
  all_goals poly

/-- The remark after Definition 20.2. -/
theorem le_wins_allRanks (i) (hγ : 1 ≤ γ i) {𝒪 : RandomFunction (RatMatrix (n i) (n i)) fun _ => Family (n i)}
    (solves : 𝒪.Solves (SIVP (n i) (γ i)) (2 / 3)) {B : RatMatrix (n' i) (n' i)} (hB : HasIndependentColumns B) :
    ∃ μ, (allRanks query B).Dist (askLaws (solBd (g i)) 𝒪.spec) μ ∧
      1 - 1 / 2 ^ n' i ≤ (SIVP (n' i) (γ i)).wins B μ := by
  have lowered : (lowerLaw (𝒪.clip (solBd (g i)))).Solves (SIVP (n' i) (γ i)) (2 / 3) := fun B hB => by
    have fails := ((lower_spec hn hg mem le).1.wins i B hB).prob ⟨𝒪, solves, rfl⟩
    rw [← askLaws_spec_eq_add, (dist_lower 𝒪 B).prob, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at fails
    exact (sub_le_sub_iff_left 1).1 ((PMF.pr_compl _ _).ge.trans fails)
  refine ⟨_, .step_bind (.step_bind (dist_best (dist_projected 𝒪 B))), le_trans ?_ (le_pr_pick hγ lowered hB)⟩
  gcongr
  exact (pow_le_pow_left₀ zero_le_two (by norm_num) _).trans (pow_le_pow_right₀ (by norm_num) (mem i).2)

end

/-! ## Lemma 19.3 and Corollary 19.4: a solver for LWE from three runs of a solver for SIVP -/

variable {S : Interface} {N k d q p : ℕ} {α γ : ℝ}

/-- The basis of `Λ^⊥(A)` on which the solver is run. -/
noncomputable abbrev perp (A : Matrix (Fin k) (Fin N) (ZMod q)) : RatMatrix N N := (perpTask k N q).run A

/-! ### Laws -/

section
variable (𝒪 : RandomFunction (RatMatrix N N) fun _ => Family N)

/-- The law of the chosen answer; it depends on `A` only. -/
@[expose] noncomputable def chosen (A : Matrix (Fin k) (Fin N) (ZMod q)) : PMF (Option (Family N)) :=
  ((𝒪 (perp A)).samples 3).map (pick (perp A))

/-- The law of the output of `solver`. -/
@[expose]
noncomputable def solverLaw (A : Matrix (Fin N) (Fin k) (ZMod q)) (b : RatVector N) : PMF (Option (Fin k → ZMod q)) :=
  (chosen 𝒪 Aᵀ).map (Option.map (inverted A b))

/-- The law of the output of `solve`. -/
@[expose] noncomputable def solveLaw : RandomFunction (Samples (ZMod q) (ZMod (2 ^ p)) N k) fun _ => Fin k → ZMod q :=
  fun x => solverLaw 𝒪 x.1 (fracVec x.2)

/-- The law of `further`. -/
@[expose] noncomputable def furtherLaw (N d q : ℕ) : PMF (Matrix (Fin N) (Fin d) (ZMod q) × (Fin d → ZMod q)) :=
  let μ : PMF (ZMod q) := (Draw.unifApx q (N + d + 5)).map (↑)
  (iid (iid μ d) N).bind fun A => (iid μ d).map (of A, ·)

/-- The law of the output of `solvePadded`. -/
@[expose]
noncomputable def paddedLaw (d : ℕ) : RandomFunction (Samples (ZMod q) (ZMod (2 ^ p)) N k) fun _ => Fin k → ZMod q :=
  fun x =>
  (furtherLaw N d q).bind fun r =>
    (solverLaw 𝒪 (beside x.1 r.1) (fracVec x.2 + fracVec (r.1 *ᵥ r.2))).map (Option.map (· ∘ Fin.castAdd d))

end

/-- What is known of every query: a basis with integer entries between `0` and `q`. -/
@[expose] def IsQary (q : ℕ) (B : RatMatrix N N) : Prop := HasIndependentColumns B ∧ ∀ i j, ∃ z ≤ q, B i j = (z : ℕ)

/-- The size of the queries. -/
theorem IsQary.leafCount_le {B : RatMatrix N N} (h : IsQary q B) :
    leafCount B ≤ 3 * (N * N) + 1 + N * (3 * (N * N) + 1 + N * (2 * q.size + 8)) := by
  refine leafCount_vector_le (f := B.row) fun i => leafCount_vector_le (f := B i) fun j => ?_
  obtain ⟨z, z_le, entry⟩ := h.2 i j
  rw [entry]
  refine (leafCount_rat_le_of_le (j := 0) (k := q.size) (by simp) ?_).trans (by omega)
  exact_mod_cast z_le.trans (Nat.lt_size_self q).le

section
variable {c : RatMatrix N N → Alg S (Option (Family N))} {𝒪 : RandomFunction (RatMatrix N N) fun _ => Family N}
  {L : Laws S} {ans : AllowedAnswers S} {A : Matrix (Fin N) (Fin k) (ZMod q)} {b : RatVector N}
  {x : Samples (ZMod q) (ZMod (2 ^ p)) N k}

theorem dist_solver (h : (c (perp Aᵀ)).Dist L (𝒪 (perp Aᵀ))) : (solver c A b).Dist L (solverLaw 𝒪 A b) :=
  .step_bind ((dist_best h).bind fun o _ => match o with
    | none => .pure _
    | some _ => (dist_invert.map some).congr (PMF.pure_map ..))

theorem asks_solver {ok} (h : (c (perp Aᵀ)).Asks ans ok) : (solver c A b).Asks ans ok :=
  .bind .step fun _ basis => (asks_best (out_step.1 basis ▸ h)).andThen fun _ _ => asks_invert.bind fun _ _ => .pure

/-- Three runs. -/
theorem wp_solver {p τ T} (h : (c (perp Aᵀ)).wp (L.fn p) τ 0 ≤ T) : (solver c A b).wp (L.fn p) τ 0 ≤ 3 * (T + τ) + τ :=
  (wp_bind_le (r' := 0) (L.good p) (wp_best (j := 3) (B := perp Aᵀ) h) fun | none, _ | some _, _ => le_rfl).trans_eq
    (add_zero _)

theorem dist_further : (further N d q).Dist .fair (furtherLaw N d q) :=
  have one := Draw.dist_unifMod q (N + d + 5)
  (Law.tab fun _ => .tab fun _ => one).bind fun _ _ => (Law.tab fun _ => one).bind fun _ _ => .step _

/-- Three runs. -/
theorem wp_solvePadded {ans : AllowedAnswers (SivpAsk N)} :
    (solvePadded d query x).wp ((Laws.on ans).fn queryPrice) 0 0 ≤ 3 := by
  have free : (further N d q).inl.wp ((Laws.on ans).fn queryPrice) 0 0 ≤ 0 :=
    (wp_subst_le_on (ans := ⊤) (T := 0) (good_on ..) (fun _ _ _ _ => trivial)
      (fun n _ => (Laws.fn_le_const (x := 0) fun _ _ => le_rfl).trans (add_zero _).le) 0).trans wp_zero.le
  refine (wp_bind_le (r' := 3) (good_on ..) free fun _ _ => ?_).trans_eq (zero_add _)
  exact (wp_solver count_query).trans_eq (by simp)

variable [NeZero q]

theorem isPerpBasis (A : Matrix (Fin k) (Fin N) (ZMod q)) : IsPerpBasis A (perp A) :=
  Search.Method.spec (A := perpTask k N q) A (NeZero.ne q)

theorem isQary (A : Matrix (Fin k) (Fin N) (ZMod q)) : IsQary q (perp A) := ⟨(isPerpBasis A).1, (isPerpBasis A).2.2⟩

theorem dist_solvePadded {bd} {L : OracleClass (RatMatrix N N) fun _ => Family N}
    (h : ∀ B, IsQary q B → (query B).Dist (askLaws bd L) (𝒪 B)) :
    (solvePadded d query x).Dist (askLaws bd L) (paddedLaw 𝒪 d x) :=
  dist_further.inl.bind fun _ _ => .step_bind ((dist_solver (h _ (isQary _))).bind fun _ _ => .step _)

section
variable {basis : Matrix (Fin k) (Fin N) (ZMod q) → RatMatrix N N} (spans : ∀ A, IsPerpBasis A (basis A)) (hγ : 1 ≤ γ)
include spans

omit [NeZero q]

private theorem sol_perp {A : Matrix (Fin k) (Fin N) (ZMod q)} {z : Family N} :
    (SIVP N γ).IsSolution (basis A) z ↔ IsSIVP γ (kernelLattice A) z := by
  rw [← (spans A).2.1]
  rfl

include hγ

/-- Theorem C is applied «to this answer if it is a solution, and otherwise to a solution that depends only on `A`». -/
private theorem exists_fix (A : Matrix (Fin k) (Fin N) (ZMod q)) : ∃ fix : Option (Family N) → Family N,
    ∀ o, IsSIVP γ (kernelLattice A) (fix o) ∧ (Solved γ (basis A) o → o = some (fix o)) := by
  classical
  obtain ⟨z₀, default⟩ := total_SIVP hγ _ (spans A).1
  refine ⟨fun o => if h : Solved γ (basis A) o then h.choose else z₀, fun o => ?_⟩
  beta_reduce
  split_ifs with solved
  · exact ⟨(sol_perp spans).1 solved.choose_spec.2, fun _ => solved.choose_spec.1⟩
  · exact ⟨(sol_perp spans).1 default, fun h => absurd h solved⟩

/-- The proof of Lemma 19.3, for any law `ν` and any map `f` for which the conclusion of Theorem C holds: the chosen
answer is a solution except with probability `1/27`. -/
private theorem le_pr_chosen (h : 𝒪.Solves (SIVP N γ) (2 / 3)) {s : Fin k → ZMod q} {X : Type} {ν : PMF X} {r : ℝ}
    {A : X → Matrix (Fin k) (Fin N) (ZMod q)} {f : X → Family N → Fin k → ZMod q}
    (inverts : ∀ Z : Matrix (Fin k) (Fin N) (ZMod q) → PMF (Family N),
      (∀ A, ∀ z ∈ (Z A).support, IsSIVP γ (kernelLattice A) z) →
      r ≤ (ν.bind fun x => (Z (A x)).map (f x)).prob {o | o = s}) :
    r - 1 / 27 ≤ (ν.bind fun x =>
      (((𝒪 (basis (A x))).samples 3).map (pick (basis (A x)))).map (Option.map (f x))).prob {some s} := by
  choose fix fix_spec using exists_fix spans hγ
  let chosen A := ((𝒪 (basis A)).samples 3).map (pick (basis A))
  have unsolved A : (chosen A).prob {o | Solved γ (basis A) o}ᶜ ≤ 1 / 27 := by
    rw [PMF.pr_compl, sub_le_comm]
    exact le_trans (by norm_num) (le_pr_pick hγ h (spans A).1)
  have solutions (A z) (hz : z ∈ ((chosen A).map (fix A)).support) : IsSIVP γ (kernelLattice A) z := by
    obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    exact (fix_spec A o).1
  have same_unless_failed (x) : (((chosen (A x)).map (fix (A x))).map (f x)).prob {o | o = s} ≤
      ((chosen (A x)).map (Option.map (f x))).prob {some s} + 1 / 27 := by
    grw [← unsolved (A x)]
    simp only [PMF.pr_map]
    refine le_trans (PMF.pr_mono _ fun o found => or_iff_not_imp_right.2 fun solved => ?_) (PMF.pr_union_le ..)
    rw [Set.mem_preimage, (fix_spec (A x) o).2 (not_not.1 solved)]
    exact congrArg some found
  have fixed := inverts (fun A => (chosen A).map (fix A)) solutions
  grw [PMF.pr_bind_le_pr_bind_add fun x _ => same_unless_failed x] at fixed
  linarith

end

/-- The same for the text `solver`. -/
private theorem InvertRange.le_pr_solver (H : InvertRange (2 ^ 8) N k q p α γ (1 / 4))
    (h : 𝒪.Solves (SIVP N γ) (2 / 3)) {s : Fin k → ZMod q} {X : Type} {ν : PMF X}
    {A : X → Matrix (Fin N) (Fin k) (ZMod q)} {b : X → RatVector N}
    (inverts : ∀ Z : Matrix (Fin k) (Fin N) (ZMod q) → PMF (Family N),
      (∀ A, ∀ z ∈ (Z A).support, IsSIVP γ (kernelLattice A) z) →
      1 - (1 / 4 + 2 ^ (-N / 8 : ℝ)) ≤ (ν.bind fun x => (Z (A x)ᵀ).map (inverted (A x) (b x))).prob {o | o = s}) :
    1 - (1 / 4 + 2 ^ (-N / 8 : ℝ) + 1 / 27) ≤ (ν.bind fun x => solverLaw 𝒪 (A x) (b x)).prob {some s} :=
  (sub_add_eq_sub_sub ..).trans_le (le_pr_chosen isPerpBasis H.one_le_factor h inverts)

omit [NeZero q] in
/-- `1/4 + 2^(-N/8) + 1/27 + 1/32 ≤ 1/2`, with room for the errors of gates. -/
private theorem InvertRange.failure_le (H : InvertRange (2 ^ 8) N k q p α γ (1 / 4)) :
    1 / 4 + 2 ^ (-N / 8 : ℝ) + 1 / 27 + 1 / 32 ≤ (1 / 2 - 0.01 : ℝ) := by
  have small : (2 : ℝ) ^ (-N / 8 : ℝ) ≤ 1 / 8 := by logs [H.le_rank]
  linarith

private theorem le_finds {I T : Type} [Fintype T] [Nonempty T] {W : RandomFunction I fun _ => T} {ν : T → PMF I} {r : ℝ}
    (h : ∀ s, r ≤ ((ν s).bind W).prob {some s}) : r ≤ W.finds (uniformLaw _) ν := by
  rw [RandomFunction.finds_eq_ex]
  exact PMF.le_ex fun s _ => PMF.pr_singleton .. ▸ h s

/-- Lemma 19.3: the probability of success, with room for the errors of gates. -/
theorem InvertRange.finds_solve (H : InvertRange (2 ^ 8) N k q p α γ (1 / 4)) (h : 𝒪.Solves (SIVP N γ) (2 / 3)) :
    0.51 ≤ (solveLaw 𝒪).finds (uniformLaw (Fin k → ZMod q)) (lweTorusAt N q p α) :=
  le_finds fun s => le_trans (by linarith [H.failure_le]) (H.le_pr_solver h (inversion.finds H s))

omit [NeZero q] in
theorem threeRuns_eq (M : Invert.LinearAlgebra) : M.threeRuns 𝒪 x =
    let B := (M.perp k N q).out x.1ᵀ; (((𝒪 B).samples 3).map (pick B)).map (Option.map (M.inversion x)) := by
  simp only [PMF.samples, PMF.map_comp]
  rfl

omit [NeZero q] in
theorem threeRuns_used : usedAlgebra.threeRuns 𝒪 x = solveLaw 𝒪 x := by
  rw [threeRuns_eq, inversion_used]
  rfl

/-- Lemma 19.3 holds for all methods of linear algebra. -/
theorem InvertRange.finds_threeRuns (H : InvertRange (2 ^ 8) N k q p α γ (1 / 4)) (h : 𝒪.Solves (SIVP N γ) (2 / 3))
    (M : Invert.LinearAlgebra) : 1 / 2 ≤ (M.threeRuns 𝒪).finds (uniformLaw (Fin k → ZMod q)) (lweTorusAt N q p α) := by
  rw [funext fun x => threeRuns_eq (𝒪 := 𝒪) (x := x) M]
  exact le_finds fun s => le_trans (by linarith [H.failure_le])
    (le_pr_chosen (fun A => (M.perp k N q).spec A (NeZero.ne q)) H.one_le_factor h (H.le_pr_inversion M s))

/-! ### Smaller dimensions -/

/-- The further coordinates are within statistical distance `1/32` of uniform. -/
theorem tv_furtherLaw : (furtherLaw N d q).totalVariation ((uniformLaw _).bind fun A => (uniformLaw _).map (A, ·)) ≤
    1 / 32 := by
  let μ : PMF (ZMod q) := (Draw.unifApx q (N + d + 5)).map (↑)
  have entry : μ.totalVariation (uniformLaw _) ≤ 2⁻¹ ^ (N + d + 5) := Draw.tv_unifMod ..
  have row : (iid μ d).totalVariation (uniformLaw _) ≤ d * 2⁻¹ ^ (N + d + 5) := by
    simpa [PMF.pi_uniform] using PMF.tv_pi_le_card_mul fun _ : Fin d => entry
  have rows : (iid (iid μ d) N).totalVariation (.pi fun _ => uniformLaw _) ≤ N * (d * 2⁻¹ ^ (N + d + 5)) := by
    simpa using PMF.tv_pi_le_card_mul fun _ : Fin N => row
  rw [uniformLaw_rows, PMF.bind_map]
  calc _ ≤ N * (d * 2⁻¹ ^ (N + d + 5)) + d * (2⁻¹ : ℝ) ^ (N + d + 5) :=
        PMF.tv_bind_bind_le rows fun _ _ => (PMF.tv_map_le ..).trans row
    _ = (N + 1) * (d * 2⁻¹ ^ (N + d + 5)) := by ring
    _ ≤ 1 / 32 := by logs [N + 1 ≤ 2 ^ N, d ≤ 2 ^ d]

/-- The first `k` and the last `d` coordinates contribute separately to the centers, modulo one. -/
private theorem center_append (A : Matrix (Fin N) (Fin (k + d)) (ZMod q)) (s s') (i) : ∃ m : ℤ,
    fracVec (A.submatrix id (Fin.castAdd d) *ᵥ s) i + fracVec (A.submatrix id (Fin.natAdd k) *ᵥ s') i =
      fracVec (A *ᵥ Fin.append s s') i + m := by
  have split : A *ᵥ Fin.append s s' = A.submatrix id (Fin.castAdd d) *ᵥ s + A.submatrix id (Fin.natAdd k) *ᵥ s' := by
    ext
    simp [mulVec, dotProduct, Fin.sum_univ_add]
  obtain ⟨m, sum⟩ := exists_fracVec_add (A.submatrix id (Fin.castAdd d) *ᵥ s) (A.submatrix id (Fin.natAdd k) *ᵥ s')
  exact ⟨m i, split ▸ congrFun sum i⟩

/-- For uniform further coordinates `A'` and any further secret `s'`, the extended samples are samples for `(s, s')`. -/
private theorem InvertRange.le_pr_padded (H : InvertRange (2 ^ 8) N (k + d) q p α γ (1 / 4))
    (h : 𝒪.Solves (SIVP N γ) (2 / 3)) (s : Fin k → ZMod q) (s' : Fin d → ZMod q) :
    1 - (1 / 4 + 2 ^ (-N / 8 : ℝ) + 1 / 27) ≤ ((uniformLaw _).bind fun A' => (lweTorusAt N q p α s).bind fun x =>
      (solverLaw 𝒪 (beside x.1 A') (fracVec x.2 + fracVec (A' *ᵥ s'))).map (Option.map (· ∘ Fin.castAdd d))).prob
        {some s} := by
  let first (A : Matrix (Fin N) (Fin (k + d)) (ZMod q)) := fracVec (A.submatrix id (Fin.castAdd d) *ᵥ s)
  let b (A : Matrix (Fin N) (Fin (k + d)) (ZMod q)) (n : Fin N → ℤ) :=
    fracVec (fun i => (n i : ZMod (2 ^ p))) + fracVec (A.submatrix id (Fin.natAdd k) *ᵥ s')
  have errors (A n i) : ∃ m : ℤ, b A n i = fracVec (A *ᵥ Fin.append s s') i + truncErr p (first A) n i + m := by
    obtain ⟨m, hm⟩ := fracVec_cast (p := p) (first A) n i
    obtain ⟨m', hm'⟩ := center_append A s s' i
    exact ⟨m + m', by simp only [b, Pi.add_apply, hm, Int.cast_add]; linarith⟩
  have extended := H.le_pr_solver h (ν := (uniformLaw _).bind fun A => (truncLaw p α (first A)).map (A, ·)) (A := (·.1))
    (b := fun x => b x.1 x.2) fun Z hZ => by
      simpa only [PMF.bind_bind, PMF.bind_map, Function.comp_def] using H.le_pr_inverted _ first b errors Z hZ
  have left (A₁ : Matrix (Fin N) (Fin k) (ZMod q)) (A₂) : (beside A₁ A₂).submatrix id (Fin.castAdd d) = A₁ := by
    ext
    simp [beside]
  have right (A₁ : Matrix (Fin N) (Fin k) (ZMod q)) (A₂) : (beside A₁ A₂).submatrix id (Fin.natAdd (m := d) k) =
      A₂ := by
    ext
    simp [beside]
  rw [PMF.bind_comm, lweTorusAt_eq]
  simp only [uniformLaw_eq_beside, PMF.bind_bind, PMF.bind_map, Function.comp_def, first, b, left, right] at extended ⊢
  simp only [← PMF.map_bind, PMF.pr_map]
  refine extended.trans (le_of_eq_of_le ?_ (PMF.pr_mono (A := {some (Fin.append s s')}) _ ?_))
  · same_draws
  · rintro _ rfl
    simp

/-- Proof of Theorem 20.1 (c): the solver in dimension `k + d` yields one in dimension `k`. -/
theorem InvertRange.finds_solvePadded (H : InvertRange (2 ^ 8) N (k + d) q p α γ (1 / 4))
    (h : 𝒪.Solves (SIVP N γ) (2 / 3)) :
    0.51 ≤ (paddedLaw 𝒪 d).finds (uniformLaw (Fin k → ZMod q)) (lweTorusAt N q p α) := le_finds fun s => by
  let run (r : Matrix (Fin N) (Fin d) (ZMod q) × (Fin d → ZMod q)) := (lweTorusAt N q p α s).bind fun x =>
    (solverLaw 𝒪 (beside x.1 r.1) (fracVec x.2 + fracVec (r.1 *ᵥ r.2))).map (Option.map (· ∘ Fin.castAdd d))
  let ideal : PMF (Matrix (Fin N) (Fin d) (ZMod q) × (Fin d → ZMod q)) :=
    (uniformLaw _).bind fun A => (uniformLaw _).map (A, ·)
  have ideal_run : 1 - (1 / 4 + 2 ^ (-N / 8 : ℝ) + 1 / 27) ≤ (ideal.bind run).prob {some s} := by
    simp only [ideal, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm]
    exact PMF.le_pr_bind_of_forall fun s' _ => H.le_pr_padded h s s'
  have close : (ideal.bind run).totalVariation ((furtherLaw N d q).bind run) ≤ 1 / 32 :=
    (PMF.tv_bind_left ..).trans ((PMF.tv_comm ..).trans_le tv_furtherLaw)
  unfold paddedLaw
  rw [PMF.bind_comm]
  linarith [PMF.pr_le_add_tv (ideal.bind run) ((furtherLaw N d q).bind run) {some s}, H.failure_le]

end

/-! ### The parameters of Corollary 19.4 -/

/-- The hypotheses of Corollary 19.4, with `lq = ℓ_q` and `lα = ℓ_α`. -/
structure RankRange (N k q : ℕ) (α lq lα : ℝ) : Prop where
  dim : 1 ≤ k
  modulus : 2 ≤ q
  rate_pos : 0 < α
  lq_eq : lq = logb 2 q
  lα_eq : lα = logb 2 (1 / α)
  rank_eq : N = ⌈2 * k * lq / lα⌉₊
  le_rank : (2 ^ 8 : ℝ) ≤ N
  le_lα : logb 2 (N * log N) + 18 ≤ lα
  lα_le : lα ≤ lq
  lq_le : lq ≤ 2 ^ N
  sq_le : lα ^ 2 ≤ 2 * k * lq

namespace RankRange

variable {lq lα : ℝ} (H : RankRange N k q α lq lα)
include H

private theorem rank_pos : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) H.le_rank

private theorem one_le_log : 1 ≤ log N := Real.one_le_log (by linarith [H.le_rank])

private theorem eighteen_le : 18 ≤ lα := by
  have : 1 ≤ N * log N := one_le_mul_of_one_le_of_one_le (by linarith [H.le_rank]) H.one_le_log
  linarith [logb_nonneg one_lt_two this, H.le_lα]

private theorem le_inv : 2 ^ 18 * (N * log N) ≤ 1 / α := by
  logs [H.le_lα, H.lα_eq, H.rate_pos, H.rank_pos, H.one_le_log]

/-- `N ℓ_α - ℓ_α ≤ 2 k ℓ_q ≤ N ℓ_α`, as `N = ⌈N_*⌉`. -/
private theorem star_mem : (N - 1) * lα ≤ 2 * k * lq ∧ 2 * k * lq ≤ N * lα := by
  have lα_pos : 0 < lα := by linarith [H.eighteen_le]
  have star_nonneg : 0 ≤ 2 * k * lq / lα := div_nonneg ((sq_nonneg _).trans H.sq_le) lα_pos.le
  rw [← le_div_iff₀ lα_pos, ← div_le_iff₀ lα_pos, sub_le_iff_le_add]
  exact ⟨H.rank_eq ▸ (Nat.ceil_lt_add_one star_nonneg).le, H.rank_eq ▸ Nat.le_ceil _⟩

/-- `N ≥ 2 k`, as `ℓ_q ≥ ℓ_α`. -/
private theorem two_mul_dim_le : 2 * k ≤ (N : ℝ) := by
  refine le_of_mul_le_mul_right (le_trans ?_ H.star_mem.2) (by linarith [H.eighteen_le])
  gcongr
  exact H.lα_le

/-- `q^(k/N) ≤ α^(-1/2)`, as `k ℓ_q/N ≤ ℓ_α/2`. -/
private theorem root_le : (q : ℝ) ^ (k / N : ℝ) ≤ √(1 / α) := by
  have exponent : k * lq / N ≤ lα / 2 := by logs [H.star_mem.2, H.rank_pos]
  logs [H.lq_eq, H.lα_eq, H.rate_pos, H.modulus]

/-- `k ℓ_q/N ≥ (ℓ_α/2) (1 - 1/N_*) ≥ ℓ_α/2 - 1/2`, so that `q^(k/N) ≥ 2^((ℓ_α - 1)/2) ≥ C √N`. -/
private theorem le_root : 2 ^ 8 * √N ≤ (q : ℝ) ^ (k / N : ℝ) := by
  have lα_pos : 0 < lα := by linarith [H.eighteen_le]
  have prod_pos : 0 < 2 * k * lq := (pow_pos lα_pos 2).trans_le H.sq_le
  have ratio_le : lα / (2 * k * lq / lα) ≤ 1 :=
    calc lα / (2 * k * lq / lα) = lα ^ 2 / (2 * k * lq) := by rw [div_div_eq_mul_div, sq]
      _ ≤ 1 := (div_le_one prod_pos).2 H.sq_le
  have inv_le : 1 / (N : ℝ) ≤ 1 / (2 * k * lq / lα) :=
    one_div_le_one_div_of_le (div_pos prod_pos lα_pos) ((div_le_iff₀ lα_pos).2 H.star_mem.2)
  have exponent : lα / 2 - 1 / 2 ≤ k * lq / N :=
    calc lα / 2 - 1 / 2 ≤ lα / 2 - lα / (2 * k * lq / lα) / 2 := by linarith
      _ = lα / 2 * (1 - 1 / (2 * k * lq / lα)) := by ring
      _ ≤ lα / 2 * (1 - 1 / N) := by gcongr
      _ = (N - 1) * lα / 2 / N := by have := H.rank_pos; field
      _ ≤ k * lq / N := by gcongr; linarith [H.star_mem.1]
  calc 2 ^ 8 * √N ≤ 2 ^ ((lα - 1) / 2) := by logs [H.le_lα, H.one_le_log, H.rank_pos]
    _ ≤ _ := by logs [H.lq_eq, H.modulus]

/-- The proof of Corollary 19.4: the hypotheses of Lemma 19.3 hold. -/
private theorem invertRange (hp : logb 2 (2 ^ 8 * N / α) ≤ p) :
    InvertRange (2 ^ 8) N k q p α (α ^ (-1 / 2 : ℝ) / (2 ^ 9 * √(N * log N))) (1 / 4) := by
  have α_pos := H.rate_pos
  have N_pos := H.rank_pos
  have one_le_log := H.one_le_log
  have one_le_log_four : 1 ≤ log (N / (1 / 4)) := by logs [H.le_rank]
  have log_four_le : log (N / (1 / 4)) ≤ 2 * log N := by logs [H.le_rank]
  have one_le : 1 ≤ α ^ (-1 / 2 : ℝ) / (2 ^ 9 * √(N * log N)) := by logs [H.le_inv]
  have noise : 2 ^ 8 * (α ^ (-1 / 2 : ℝ) / (2 ^ 9 * √(N * log N))) * √(N * log (N / (1 / 4))) * q ^ (k / N : ℝ) ≤
      1 / α :=
    calc _ ≤ 2 ^ 8 * (α ^ (-1 / 2 : ℝ) / (2 ^ 9 * √(N * log N))) * √(N * (2 * log N)) * √(1 / α) := by
          gcongr
          exact H.root_le
      _ ≤ 1 / α := by logs
  exact ⟨H.le_rank, ⟨H.dim, by linarith [H.two_mul_dim_le]⟩, ⟨H.modulus, H.le_root, H.lq_eq ▸ H.lq_le⟩,
    ⟨α_pos, one_le, by norm_num, by norm_num⟩, noise, hp⟩

end RankRange

/-- Corollary 19.4 follows from Lemma 19.3. -/
theorem InRange.atRank {Φ} (h : InRange (2 ^ 8) Φ) : AtRank (2 ^ 8) 18 (2 ^ 9) (2 ^ 8) Φ :=
  fun k q p α hk hq hα _ hN le_lα lα_le lq_le sq_le hp =>
    h _ k q p α _ (RankRange.invertRange ⟨hk, hq, hα, rfl, rfl, rfl, hN, le_lα, lα_le, lq_le, sq_le⟩ hp)

/-! ### Time -/

variable {Γ : Ctx} {N k d q p g : Γ.ι → ℕ}

theorem brisk_solver {A : ∀ i, Matrix (Fin (N i)) (Fin (k i)) (ZMod (q i))} {b : ∀ i, RatVector (N i)}
    (hk : PolyEnum Γ fun i => Fin (k i)) (hq : Poly Γ q) (hg : PolyU Γ g) (hA : Poly Γ A) (hb : Poly Γ b) :
    Brisk Γ (fun i => askAns (solBd (g i))) fun i => solver query (A i) (b i) := by
  refine .bind (.step _ (by poly)) (.andThen (Invert.best.brisk (.un_const 3) .var ?_) (.bind ?_ (.pure (by poly))))
  · exact feas_query .var (polyU_solBd hg.weaken .var).bd
  · exact inversion.time (by poly) (by poly) (by poly) (by poly) .var

theorem brisk_solvePadded {x : ∀ i, Samples (ZMod (q i)) (ZMod (2 ^ p i)) (N i) (k i)}
    (hk : PolyEnum Γ fun i => Fin (k i)) (hd : PolyU Γ d) (hq : Poly Γ q) (hg : PolyU Γ g) (hx : Poly Γ x) :
    Brisk Γ (fun i => askAns (solBd (g i))) fun i => solvePadded (d i) query (x i) := by
  have draw : Brisk Γ (fun _ => ⊤) fun i => further (N i) (d i) (q i) := by poly [further]
  refine .bind (.inl draw) (.bind (.step _ (by poly [beside])) (.bind ?_ (.step _ (by poly))))
  poly [brisk_solver]

end QL.P03
