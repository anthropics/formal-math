/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Untold
public import QL.P03.Sivp.Time
import QL.P03.Transfer.Spans
import QL.Prob.Test.Solvers
import QL.P03.Sivp.Hsvp
import QL.P03.Sivp.Lemmas
import QL.P02.Cut.Alg
import QL.Num.Logs.Basic
import QL.Lattice.Reduce.Reduced

/-! # Paper 3, Theorem 18.6: the number of runs, correctness, the program -/

public section

namespace QL.P03

open P02 Euclid Real MeasureTheory
open QL.Common (askLaws queryPrice told Made PolyOracleProgram)
open scoped ENNReal

variable {n k : ℕ} {p : SivpPar} {B Θ : RatMatrix n n} {A H : EReal} {𝒪 : Common.RandomFunction TransQ TransA}
  {P : List (QVec n) → List (QVec n) → ℕ → Alg TransAsk (Option (List (QVec n)))}

/-- The methods of the library. -/
@[expose, reducible] noncomputable def sivpMethods : SivpMethods :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

private theorem Large.levels (h : Large p k B) (hΘ : Indep (cols Θ)) :
    Levels p.g p.g' (slack * p.g) p.g' (normalizedDet (latL (cols Θ))) (levelT p.g p.g' (cols Θ)) :=
  levels_levelT h.ok.g h.ok.g' hΘ

/-! ## The number of runs -/

/-- The largest number of runs of the algorithm `ℛ`, over all runs and oracles. -/
private noncomputable abbrev runs {α : Type} (t : Alg TransAsk α) : ℝ≥0∞ := t.wp ((Laws.on ⊤).fn queryPrice) 0 0

private theorem runs_transVia {j : ℕ} {C : List (QVec n)} {T : ℚ} : runs (transVia j C T) ≤ 1 :=
  (wp_transVia_le (p := queryPrice) (y := 1) fun _ => le_rfl).trans_eq (by simp)

private theorem runs_coined {α : Type} (t : Alg coinSig α) : runs t.coined ≤ 0 :=
  (Alg.wp_subst_le_on (ans := ⊤) (T := 0) (Alg.good_on ..) (fun _ _ _ _ => trivial)
    (fun _ _ => Alg.wp_ask_le (S := TransAsk) _ queryPrice ..) 0).trans Alg.wp_zero.le

/-- `O(n²)` runs of Algorithm 18.2, each with at most `n²` runs of `𝒜` and `O(n²)` runs of `ℛ`. -/
private theorem runs_solveBy (h : Large p k B) {c : ℕ} (hc : 1 ≤ c)
    (oracle : ∀ Θ, Indep (cols Θ) → runs (p.oracle P Θ) ≤ n * (n * c + (2 * n : ℕ) * 1)) :
    runs (solveBy p B P) ≤ (3033 * p.nb ^ 4 * c : ℕ) := by
  have le : n ≤ p.nb := h.le
  have queries : ⌊(cQuery * n ^ 2 / 0.99 : ℚ)⌋₊ ≤ 1011 * n ^ 2 := Nat.floor_le_of_le (by logs [cQuery])
  refine (viaHaar_wp h.haarOk (fun _ => Alg.wp_ask_le ..) fun Θ query => oracle Θ (indep_cols.2 query.1)).trans ?_
  grw [queries]
  norm_cast
  calc n * (n * c + 2 * n * 1) * (1011 * n ^ 2) ≤ p.nb * (p.nb * c + 2 * p.nb * c) * (1011 * p.nb ^ 2) := by gcongr
    _ = 3033 * p.nb ^ 4 * c := by ring

/-- P03 Section 14.2 (the induction) and proof of Theorem 18.6 (the running time): a step of the induction multiplies
the number of runs of the algorithm `ℛ` by `O(nb⁴)`. -/
theorem levelText_count_succ {c : ℕ} (hc : 1 ≤ c)
    (below : ∀ {n} {B : RatMatrix n n}, Treated p k B → (levelText p k n B).wp ((Laws.on ⊤).fn queryPrice) 0 0 ≤ c)
    (hB : Treated p (k + 1) B) :
    (levelText p (k + 1) n B).wp ((Laws.on ⊤).fn queryPrice) 0 0 ≤ (3033 * p.nb ^ 4 * c : ℕ) := by
  have pos : 0 < p.nb := two_pos.trans_le hB.ok.nb
  simp only [levelText_succ, Alg.wp_bind, Alg.wp_step]
  split_ifs with top
  · exact (below { hB with top }).trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by positivity)))
  refine hB.orDirect_cases (Φ := (runs · ≤ _)) (fun _ => Alg.wp_compute_zero.trans_le zero_le) fun h => ?_
  refine runs_solveBy h hc fun Θ hΘ => ?_
  refine level_step_wp (SivpPar.valid h.ok h.le (not_le.1 top) h.top) hΘ List.length_ofFn h.ok.g h.ok.g'
    (h.levels hΘ) (fun _ _ => runs_transVia) (fun _ _ => runs_coined _) (fun _ => runs_coined _)
    fun C hC ne le => (Alg.wp_bind ..).trans_le ((always_cholText hC.posDef).wp_laws.trans_le ?_)
  exact below (.of_le_rbar h.ok (isBasis_chol hC (by have := h.pos; omega)) (List.length_pos_iff.2 ne) le)

private theorem cRuns_succ (k : ℕ) : cRuns (k + 1) = 20 + cRuns k := by
  rw [cRuns, cRuns, show cQuery.size = 10 from by decide]
  ring

/-- The number of runs of the algorithm `ℛ`, in every run and for every oracle. -/
theorem levelText_count (hB : Treated p k B) :
    (levelText p k n B).wp ((Laws.on ⊤).fn queryPrice) 0 0 ≤ (p.nb ^ cRuns k : ℕ) := by
  have factor_le : 3033 * p.nb ^ 4 ≤ p.nb ^ 20 := by logs [hB.ok.nb]
  induction k generalizing n with
  | zero =>
    refine hB.orDirect_cases (Φ := (runs · ≤ _)) (fun _ => Alg.wp_compute_zero.trans_le zero_le) fun h => ?_
    refine (runs_solveBy h le_rfl fun Θ hΘ => ?_).trans (Nat.cast_le.2 ((mul_one _).trans_le factor_le))
    exact hermite_wp hΘ h.ok.g h.ok.g' (h.levels hΘ) (fun _ _ _ => zero_le) fun _ _ => runs_transVia
  | succ k ih =>
    refine (levelText_count_succ (Nat.one_le_pow _ _ (two_pos.trans_le hB.ok.nb)) ih hB).trans (Nat.cast_le.2 ?_)
    rw [cRuns_succ, pow_add]
    gcongr

/-! ## The direct methods -/

/-- In a rank `n ≤ a_*` an LLL-reduced basis solves SIVP. -/
private theorem sol_lll (hB : Common.HasIndependentColumns B) (hn : n ≤ p.nb) (le : n ≤ astar p.g p.g') :
    (Common.SIVP n p.γ).IsSolution B (toFn (lll (cols B))) := by
  have indep : Indep (cols B) := indep_cols.2 hB
  obtain ⟨lll_indep, lll_spans, lll_length, reduced, -⟩ := indep.lll
  have len : (lll (cols B)).length = n := lll_length.trans (length_cols B)
  have basis : IsBasis (fam (lll (cols B))) (Common.latticeOf B) := ⟨lll_indep, lll_spans.trans (lat_eq_latL B).symm⟩
  refine ⟨IsFull.toFn hB ⟨lll_indep, basis.mem, basis.latticeRank_eq.symm⟩, fun i => ?_⟩
  have minimum_nonneg : 0 ≤ successiveMinimum (latL (cols B)) n := lam_nonneg ..
  have power_le : √2 ^ (n - 1) ≤ (2 : ℝ) ^ astar p.g p.g' :=
    (pow_le_pow_right₀ (one_le_sqrt.2 one_le_two) (n.sub_le 1)).trans (by logs)
  rw [toFn, ← List.getElem_eq_getD (h := by omega), lat_eq_latL]
  refine (reduced.size.norm_le ⟨i, by omega⟩).trans ?_
  grw [gsMax_lll_le_succMin indep (length_cols B), len, power_le, hn]
  logs [SivpPar.γ, cOne]

/-- The output is not a solution of `SIVP_γ`. -/
private abbrev Misses (γ : ℝ) (B : RatMatrix n n) (o : Option (Fin n → QVec n)) : Prop :=
  ¬∃ v ∈ o, (Common.SIVP n γ).IsSolution B v

private theorem orDirect_prob {S : Interface} {L : Laws S} {t} (hB : Treated p k B)
    (h : Large p k B → t.prob L (Misses p.γ B) ≤ 2⁻¹ ^ n) : (orDirect p B t).prob L (Misses p.γ B) ≤ 2⁻¹ ^ n := by
  have direct {l v} (sol : (Common.SIVP n p.γ).IsSolution B v) :
      (Alg.step l (some v)).prob L (Misses p.γ B) ≤ 2⁻¹ ^ n :=
    (ite_eq_right fun miss => miss ⟨v, rfl, sol⟩).trans_le zero_le
  unfold orDirect
  split_ifs with small lll
  · exact direct (sivp_mono (Common.Search.Method.spec B hB.basis) (SivpPar.one_le_γ hB.ok))
  · exact ((indep_cols.2 hB.basis).out_lllList.computed.prob_bind ..).trans_le
      (direct (sol_lll hB.basis hB.le lll))
  · exact h ⟨hB, not_lt.1 small, not_le.1 lll⟩

/-! ## From `HSVP^±` to SIVP -/

/-- The laws of the coins and of the algorithm `ℛ`. -/
private noncomputable abbrev laws (p : SivpPar) (𝒪 : Common.RandomFunction TransQ TransA) : Laws TransAsk :=
  askLaws (transBd p.g p.g') 𝒪.spec

private theorem laws_eq : laws p 𝒪 = .one (besideBits (𝒪.clip (transBd p.g p.g'))) :=
  funext fun | .inl _ => rfl | .inr x => answersBy_askLaws x

/-- An algorithm that runs in polynomial time has a distribution. -/
private theorem exists_dist {β : Type} [Enc β] {t : Alg TransAsk β} (h : Brisk (.of Unit) (fun _ => p.ans) fun _ => t) :
    ∃ μ, t.Dist (laws p 𝒪) μ :=
  have ⟨_, _, events⟩ := h.events
  Common.exists_dist_ask (events ()) 𝒪

/-- The probability that Algorithm 18.2 returns `⊥` on `Θ`. -/
private noncomputable abbrev failure (p : SivpPar) (𝒪 : Common.RandomFunction TransQ TransA)
    (P : List (QVec n) → List (QVec n) → ℕ → Alg TransAsk (Option (List (QVec n)))) (Θ : RatMatrix n n) : ℝ≥0∞ :=
  (hermite (transVia (5 * n)) p.g p.g' (slack * p.g) p.g' (2 * n) (P (cols Θ)) (levelT p.g p.g' (cols Θ))
    (cols Θ)).prob (laws p 𝒪) (· = none)

/-- The oracle answers with a solution of `HSVP^±` unless Algorithm 18.2 returns `⊥`. -/
private theorem oracle_prob (h : Large p k B) (hΘ : Indep (cols Θ)) :
    (p.oracle P Θ).prob (laws p 𝒪) (fun o => ¬∃ y ∈ o, (HermiteSVPOrDual n (gZero p.g p.g')).IsSolution Θ y) ≤
      failure p 𝒪 P Θ := by
  classical
  refine Alg.prob_mono (t := hermite ..) ?_
  rintro (_ | a) out bad
  · rfl
  obtain ⟨x, hx, mem, ne, short⟩ := ((hermiteOutput n h.sixteen_le _ _ h.ok.g h.ok.g').1 _ _ _ Θ _ _ (indep_cols.1 hΘ)
    (.inr ⟨rfl, rfl⟩)).1 _ _ a out
  have le_factor : 1.01 * 2 ^ astar p.g p.g' ≤ (gZero p.g p.g' : ℝ) := (gZero_mem ..).1
  have solves : IsHsvpPm (gZero p.g p.g') (latL (cols Θ)) x :=
    ⟨mem, ne, short.trans (by cases x.1 <;> simp only [cond] <;> gcongr)⟩
  have found : (a.vectors.find? fun x => IsHsvpPm (gZero p.g p.g') (latL (cols Θ)) x).isSome :=
    List.find?_isSome.2 ⟨x, hx, decide_eq_true solves⟩
  obtain ⟨⟨b, v⟩, hv⟩ := Option.isSome_iff_exists.1 found
  obtain ⟨v_mem, v_ne, v_short⟩ := of_decide_eq_true (List.find?_some hv :)
  refine (bad ⟨(v, !b), by simp [hv], ?_⟩).elim
  rw [← lat_eq_latL] at v_mem v_short
  cases b <;> exact ⟨v_mem, v_ne, v_short⟩

/-- Corollary 4.4 applies if Algorithm 18.2 returns `⊥` with probability at most `0.01`. -/
private theorem solveBy_prob
    (h : Large p k B) (dist : ∀ Θ, Common.HasIndependentColumns Θ → ∃ μ, (p.oracle P Θ).Dist (laws p 𝒪) μ)
    (rare : ∀ ν : PMF (QMat n), End.Perturbed ν → ∑' Θ, ν Θ * failure p 𝒪 P Θ ≤ .ofReal 0.01) :
    (solveBy p B P).prob (laws p 𝒪) (Misses p.γ B) ≤ 2⁻¹ ^ n := by
  let O : Common.RandomFunction (QMat n) fun _ => QVec n × Bool := fun Θ => Alg.law (laws p 𝒪) (p.oracle P Θ)
  have law_O (Θ) (basis : Common.HasIndependentColumns Θ) : (p.oracle P Θ).Dist (laws p 𝒪) (O Θ) :=
    Alg.Lawful.dist (dist Θ basis)
  refine le_trans (Alg.prob_mono (t := viaHaar ..) ?_)
    (viaHaar_prob h.haarOk Common.fair_ask (fun Θ query => law_O Θ query.1) fun ν hν basis => ?_)
  · exact fun _ _ bad ⟨v, hv, solves⟩ => bad ⟨v, hv, sivp_mono solves (SivpPar.haar_le_γ h.le)⟩
  let F (M : QMat n) := (O M).toOuterMeasure {o | ¬∃ y ∈ o, (HermiteSVPOrDual n (gZero p.g p.g')).IsSolution M y}
  have le_failure (M) (mem : M ∈ ν.support) : F M ≤ failure p 𝒪 P M := by
    refine le_trans (le_of_eq ?_) (oracle_prob h (indep_cols.2 (basis M mem)))
    rw [(law_O _ (basis M mem)).prob, PMF.ofReal_pr]
  have fails : ∑' M, ν M * F M ≤ .ofReal 0.01 := (PMF.tsum_mul_mono le_failure).trans (rare ν hν)
  rw [Common.RandomFunction.success, ← compl_compl {z | _}, PMF.pr_compl, PMF.prob, PMF.toOuterMeasure_bind_apply]
  simp only [PMF.toOuterMeasure_map_apply]
  refine le_trans ?_ (sub_le_sub_left (ENNReal.toReal_le_of_le_ofReal (by norm_num) fails) 1)
  norm_num

/-! ## The induction -/

section
variable (h𝒪 : 𝒪.Solves (TransferUpTo p.g p.g' A H p.nb) (1 / 2)) (hA : IsFloor A p.A)
include h𝒪

/-- The setting of Proposition 18.4; the answers of `ℛ` are read up to the size of a solution. -/
private theorem setting (h : Large p k B) {ν : PMF (QMat n)} (hν : End.Perturbed ν) :
    LevelSetting p.g p.g' A H (𝒪.clip (transBd p.g p.g')) ν :=
  ⟨h.sixteen_le, h.ok.g, h.ok.g', fun x hx => solves_clip h𝒪 x ⟨hx.1 ▸ ⟨h.pos, h.le⟩, hx.2⟩, hν⟩

include hA

/-- «The base case» -/
private theorem base_prob (hH : p.H₀ ≤ H) (h : Large p 0 B) :
    (solveBy p B fun _ => trivialP).prob (laws p 𝒪) (Misses p.γ B) ≤ 2⁻¹ ^ n := by
  refine solveBy_prob h (fun Θ basis => exists_dist ?_) fun ν hν => ?_
  · exact brisk_baseOracle (.const p) (.const (UnaryNumber.mk n)) (.const _) (.const Θ) fun _ => { h with basis }
  · have fit : BaseFit n p.g A H :=
      ⟨(EReal.coe_le_coe (SivpPar.le_H₀ h.ok)).trans hH, SivpPar.base_le h.ok hA h.pos h.top⟩
    have level := (hermiteSucceeds_base (setting h𝒪 h hν) fit).2
    rwa [meanBot_eq, ← laws_eq] at level

/-- «The induction step» -/
private theorem step_prob (hH : p.H₀ ≤ H) (h : NewRank p k B) (ih : ∀ r (M : RatMatrix r r), Treated p k M →
      (levelText p k r M).prob (laws p 𝒪) (Misses p.γ M) ≤ 2⁻¹ ^ r) :
    (solveBy p B (peelP p k (levelText p k))).prob (laws p 𝒪) (Misses p.γ B) ≤ 2⁻¹ ^ n := by
  have valid : (p.peelPar k n).Valid := SivpPar.valid h.ok h.le h.lt h.top
  refine solveBy_prob h.toLarge (fun Θ basis => exists_dist ?_) fun ν hν => ?_
  · obtain ⟨_, size, inputs⟩ := exists_solverInputs (Γ := .of Unit) (p := fun _ => p) (Θ := fun _ => Θ)
      (.const (UnaryNumber.mk n)) (.const _) (.const _) fun _ => { h.toLarge with basis }
    exact brisk_stepOracle (𝒜 := (levelText · k)) (.const (UnaryNumber.mk n))
      ⟨.const p, .const _, .const _, .const _, .const _⟩ (.const _) (.const Θ) (fun _ => { h with basis }) size inputs
      (brisk_level k)
  have below : SolvesSivpWith (𝒪.clip (transBd p.g p.g')) (levelText p k) p.γ (p.rbar k) := by
    intro r M pos le basis
    have treated : Treated p k M := .of_le_rbar h.ok basis pos le
    obtain ⟨μ, dist⟩ := exists_dist (𝒪 := 𝒪) (brisk_levelText ⟨.const p, .const _, .const _, .const _, .const _⟩
      (.const (UnaryNumber.mk r)) (.const M) fun _ => treated)
    exact ⟨μ, (laws_eq ▸ dist :).distributed, dist.below.le_pr (sub_le_self _ (by positivity))
      ((ih r M treated).trans_eq (by rw [sub_sub_cancel, ofReal_inv_two_pow]))⟩
  have level := (@peelLevelByRules sivpMethods n _ p.W _ _ A H _ ν (setting h𝒪 h.toLarge hν) valid (SivpPar.W_pos h.ok)
    rfl (SivpPar.fit h.ok hA hH h.le h.lt h.top)).1 _ below
  rwa [meanBot_eq, ← laws_eq] at level

/-- The claim that is proved by induction. -/
private theorem level_prob (hH : p.H₀ ≤ H) (k n : ℕ) (B : RatMatrix n n) (hB : Treated p k B) :
    (levelText p k n B).prob (laws p 𝒪) (Misses p.γ B) ≤ 2⁻¹ ^ n := by
  induction k generalizing n with
  | zero => exact orDirect_prob hB (base_prob h𝒪 hA hH)
  | succ k ih =>
    change Alg.prob _ (if n ≤ p.top k then _ else _) _ ≤ _
    split_ifs with top
    · exact ih n B { hB with top }
    · exact orDirect_prob hB fun h => step_prob h𝒪 hA hH ⟨h, not_le.1 top⟩ ih

end

/-- The hypotheses of Theorem 18.6 on the numbers and the input, for `ξ ≤ ξ_k`. -/
structure SivpIn (k : ℕ) (ξ : ℝ) (p : SivpPar) (A H : EReal) (B : RatMatrix n n) : Prop where
  level : 1 ≤ ξ ∧ ξ ≤ xi k
  ok : p.Ok
  floor : IsFloor A p.A
  height : hSivp cSivp p.nb p.g ≤ H
  basis : Common.HasIndependentColumns B
  pos : 1 ≤ n
  le : n ≤ p.nb
  area : ((n / ξ + cSlack * √p.nb) * hSivp cSivp p.nb p.g : ℝ) ≤ A

/-- P03 Theorem 18.6 for the text with `k` steps of the induction: output, number of runs, time, and the sizes of the
inputs of the algorithm `ℛ`. -/
theorem sivpText_spec (k : ℕ) :
    (∀ {ξ p A H n} {B : RatMatrix n n}, SivpIn k ξ p A H B →
      (∀ 𝒪 : Common.RandomFunction TransQ TransA, 𝒪.Solves (TransferUpTo p.g p.g' A H p.nb) (1 / 2) →
        (sivpText p k n B).prob (askLaws (transBd p.g p.g') 𝒪.spec)
          (fun o => ¬∃ v ∈ o, (Common.SIVP n (cSivp * √(p.nb * p.g * p.g'))).IsSolution B v) ≤ 2⁻¹ ^ n) ∧
      (sivpText p k n B).wp ((Laws.on ⊤).fn queryPrice) 0 0 ≤ (p.nb ^ cRuns k : ℕ)) ∧
    (∀ {Γ : Ctx} {p : Γ.ι → SivpPar} {n : Γ.ι → ℕ} {B : ∀ i, RatMatrix (n i) (n i)}, Poly Γ p → PolyU Γ n → Poly Γ B →
      (∀ i, ∃ ξ A H, SivpIn k ξ (p i) A H (B i)) →
        Brisk Γ (fun i => (p i).ans) fun i => sivpText (p i) k (n i) (B i)) ∧
    ∃ s, PBd toldRank s ∧ ∀ {ξ p A H n} {B : RatMatrix n n}, SivpIn k ξ p A H B →
      (sivpText p k n B).Asks p.ans (Sum.elim ⊤ (p.Input (s p))) := by
  have treated {ξ p A H n} {B : RatMatrix n n} (h : SivpIn k ξ p A H B) : Treated p k B :=
    ⟨h.ok, h.basis, h.pos, h.le, SivpPar.le_top h.ok h.level h.floor h.le h.area⟩
  refine ⟨fun h => ⟨fun 𝒪 h𝒪 => le_trans (Alg.prob_mono (t := levelText ..) ?_)
    (level_prob h𝒪 h.floor ?_ k _ _ (treated h)), levelText_count (treated h)⟩,
    fun hp hn hB h => brisk_sivpText hp hn hB fun i => ?_,
    (exists_inputSize k).imp fun _ => .imp_right fun size _ _ _ _ _ _ h =>
      .step_bind (size _ _ _ (treated h))⟩
  · exact fun _ _ bad ⟨v, hv, solves⟩ => bad ⟨v, hv, sivp_mono solves (SivpPar.γ_le h.ok)⟩
  · exact (EReal.coe_le_coe (SivpPar.H₀_le h.ok)).trans h.height
  · obtain ⟨_, _, _, range⟩ := h i
    exact treated range

/-! ## The program -/

/-- An input of the program: the parameters and the basis. -/
private structure SivpCase (k : ℕ) : Type where
  p : SivpPar
  n : ℕ
  B : RatMatrix n n
  range : ∃ ξ A H, SivpIn k ξ p A H B

/-- Theorem 18.6 for the program with `k` steps of the induction. -/
theorem exists_sivpByTransfer_level (k : ℕ) :
    ∃ᵈ s : Common.MadeAfter, ∀ ξ, 1 ≤ ξ → IsLevel ξ k → SivpByTransfer s.oalg cSivp (cRuns k) ξ := by
  obtain ⟨spec, time, inputs⟩ := sivpText_spec k
  let Γ := told (fun i : SivpCase k => i.p.nb) fun i => (i.p.nb, i.p.g, i.p.g', i.p.A, i.B)
  have given : Poly Γ fun i => (UnaryNumber.mk i.p.nb, i.p.nb, i.p.g, i.p.g', i.p.A, i.B) := .given
  have hp : Poly Γ (·.p) := given.fst.mk (by poly)
  have hB : Poly Γ (·.B) := given.snd.snd.snd.snd.snd
  have fast := Common.Fast.of_brisk (time hp hB.enum_of_matrix.un hB (·.range))
    (readable_transBd (SivpPar.poly_g hp) (SivpPar.poly_g' hp))
  obtain ⟨s, hs⟩ := fast.exists_untold (Common.of_input (·.fst))
  refine ⟨s, fun ξ hξ hξ' => ⟨rfl, k, sivpMethods, hξ',
    fun nb hnb g g' hg hg' A H a hA hH 𝒪 h𝒪 n hn le hr B basis => ?_⟩⟩
  have range : SivpIn k ξ ⟨nb, g, g', a⟩ A H B :=
    ⟨⟨hξ, hξ'.le⟩, ⟨hnb, hg, hg'⟩, hA, hH, basis, hn, le, hr⟩
  obtain ⟨solves, runs⟩ := spec range
  have carries := hs ⟨_, n, B, ξ, A, H, range⟩
  refine ⟨carries.runs _ _ _ _ ?_ ?_ fun μ hμ => hμ.le_pr (sub_le_self _ (by positivity)) ?_, carries.executes⟩
  · obtain ⟨_, -, asks⟩ := inputs
    exact fun
      | .inl _, _ => trivial
      | .inr _, asked => (asks range _ (asked.mono Common.askAns_of_laws)).2
  · exact (Alg.wp_mono_laws (L' := .on ⊤) (fun _ _ _ _ _ => trivial) le_rfl le_rfl).trans runs
  · rw [sub_sub_cancel, ofReal_inv_two_pow]
    exact solves 𝒪 h𝒪

/-- The form with one constant. -/
theorem SivpByTransfer.oneConstant {P : PolyOracleProgram} {e C : ℕ} {ξ : ℝ} (h : SivpByTransfer P cSivp e ξ)
    (hξ : 1 ≤ ξ) (le : max cSivp e ≤ C) : SivpByTransfer P C C ξ C := by
  obtain ⟨untold, i, methods, level, solves⟩ := h
  refine ⟨untold, i, methods, level, fun nb hnb g g' hg hg' A H a hA hH 𝒪 h𝒪 n hn le_nb hr B basis => ?_⟩
  have factor_le : (cSivp : ℝ) ≤ C := mod_cast le_of_max_le_left le
  have slack_le : (cSlack : ℝ) ≤ C := le_trans (by norm_num [cSlack, cSivp, cOne]) factor_le
  have ok : SivpPar.Ok ⟨nb, g, g', a⟩ := ⟨hnb, hg, hg'⟩
  have height_nonneg : 0 ≤ hSivp cSivp nb g := zero_le_one.trans ((SivpPar.one_le_H₀ ok).trans (SivpPar.H₀_le ok))
  have height_le : hSivp cSivp nb g ≤ hSivp C nb g := by
    have log_pos : 0 < log nb := log_pos (mod_cast hnb)
    have constant_pos : (0 : ℝ) < cSivp := by norm_num [cSivp, cOne]
    unfold hSivp
    gcongr
    norm_num
  have area_le : (n / ξ + cSlack * √nb) * hSivp cSivp nb g ≤ (n / ξ + C * √nb) * hSivp C nb g := by gcongr
  obtain ⟨runs, executes⟩ := solves nb hnb g g' hg hg' A H a hA ((EReal.coe_le_coe height_le).trans hH) 𝒪 h𝒪 n hn le_nb
    ((EReal.coe_le_coe area_le).trans hr) B basis
  have := runs.total
  refine ⟨runs.mono (fun _ => le_rfl) (fun _ => id) ?_ fun μ wins => wins.trans ?_, executes⟩
  · exact_mod_cast Nat.pow_le_pow_right (by omega) (le_of_max_le_right le)
  · exact PMF.pr_mono _ fun _ ⟨v, hv, solves⟩ => ⟨v, hv, sivp_mono solves (by gcongr)⟩

end QL.P03
