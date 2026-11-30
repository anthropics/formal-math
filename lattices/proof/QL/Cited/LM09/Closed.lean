/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LM09.Main
public import QL.Cited.LM09.Gap
public import QL.Algo.Lattice.Data.Size
import QL.Algo.Problems.DetClose
import QL.Algo.Lattice.Basis.Solve
import QL.Lattice.Euclid.Short.Minima

/-! # [LM09], the self-reduction of BDD and Theorems 1, 2 and 4 on the trusted machine -/

public section

namespace QL.LM09

open Common Euclid

private theorem runs {α γ I O : Type} [Enc α] [Enc γ] [Enc I] [Enc O] {t : Alg (askSig I fun _ => O) (Option γ)}
    {B : Search I fun _ => O} {ok : I → Prop} {good : γ → Prop} {P : PolyOracleProgram} {u Q : ℕ} {x : α} {bd : I → ℕ}
    (hP : Carries P u x bd t.inr) (asked : Queries t ok Q) (h : Det t B 1 (∃ y ∈ ·, good y))
    (fits : B.Fits bd) (total : B.Total) :
    P.NoCoin u x ∧ ∀ p ≤ 1, P.Runs u x (B.spec p) ok Q fun μ => p ≤ μ.prob {o | ∃ y ∈ o, good y} :=
  ⟨hP.noCoin (asks_inr_elim (asked.asks.mono fun _ _ => trivial)), fun _ hp =>
    have := total.spec hp
    hP.runs _ _ _ _ (asks_inr_elim asked.asks) (asked.inr_le _) fun _ hμ =>
      hμ.le_pr hp ((h.prob_inr fits).trans_eq (by simp))⟩

private theorem fast {Γ : Ctx} {I : Γ.ι → Type} [∀ i, Enc (I i)] {d d' : Γ.ι → ℕ} {ok : ∀ i, I i → Prop}
    {t : ∀ i, Alg (askSig (I i) fun _ => RatVector (d' i)) (Option (RatVector (d i)))}
    (h : Brisk Γ (fun _ => Common.shortAns (solBd 0)) t) (asks : ∀ i, (t i).Asks ⊤ (ok i)) (hd : PolyFin Γ d') :
    Fast Γ (fun _ => solBd 0) fun i => (t i).inr := by poly [polyDec_vec, fast_inr]

private theorem total_uSVP' {d n : ℕ} {γ : ℝ} (hγ : 1 ≤ γ) : (uSVP' (n + 1) γ d).Total :=
  fun B hB => total_SVP n.succ_pos hγ B hB.1

private theorem fits_uSVP' {d n : ℕ} {γ : ℝ} : (uSVP' n γ d).Fits (solBd 0) := fun B v hB hv => by
  refine le_solBd le_rfl hv.1 (hv.2.2.trans (hB.2.le.trans ?_))
  rw [zero_add]
  rcases le_or_gt 2 n with h | h
  · exact hB.1.lam_le_leafCount h
  · rw [lam_of_rk_lt (isLat_latP B) (hB.1.rk_latP.trans_lt h)]
    positivity

/-- The inputs of the reductions from `BDD`. -/
private abbrev Target : Type := Σ k : ℕ × ℕ, {x : RatMatrix k.1 k.2 × RatVector k.1 // HasIndependentColumns x.1}

private theorem poly_target : Poly (told (ι := Target) (fun _ => 0) fun i => ((), i.2.1)) fun i => i.2.1 :=
  (poly_told (ι := Target) (x := fun i => ((), i.2.1))).2.snd

/-- The reduction of [LM09] Corollary 2 on the machine. -/
theorem exists_selfReduction (c : ℕ) : ∃ᵈ s : Made, SelfReduction c s.oalg := by
  have hx := poly_target
  obtain ⟨s, hs⟩ := (fast (brisk_selfRounds (6 * c) (.of_bd (by poly)) hx fun i => i.2.2)
    (fun i => (queries_selfRounds i.2.2).asks.mono fun _ e => e ▸ i.2.2) hx.snd.enum_of_fun).exists_oalg
  exact ⟨s, fun d n x h => (hs ⟨(d, n), x, h⟩).executes, fun d n α hd hα x hx => runs (hs ⟨(d, n), x, hx.1⟩)
    (queries_selfRounds hx.1) (det_selfRounds hd hα hx) fits_BDD total_BDD⟩

/-- [LM09] Theorem 1 on the machine. -/
theorem exists_theorem1 : ∃ᵈ s : Made, Theorem1 s.oalg := by
  have hx := poly_target
  obtain ⟨s, hs⟩ := (fast (brisk_bddUnique (.of_bd (by poly)) hx fun i => i.2.2)
    (fun i => (queries_bddUnique i.2.2).asks) (by poly)).exists_oalg
  exact ⟨s, fun d n x h => (hs ⟨(d, n), x, h⟩).executes, fun d n γ hγ x hx => runs (hs ⟨(d, n), x, hx.1⟩)
    (queries_bddUnique hx.1) (det_bddUnique hγ hx) fits_uSVP total_uSVP⟩

/-- [LM09] Theorem 1 with Lemma 1 on the machine. -/
theorem exists_theorem1Relaxed : ∃ᵈ s : Made, Theorem1Relaxed s.oalg := by
  have hx := poly_target
  obtain ⟨s, hs⟩ := (fast (brisk_bddVia (.of_bd (by poly)) hx fun i => i.2.2)
    (fun i => (queries_bddVia i.2.2).asks) (by poly)).exists_oalg
  refine ⟨s, fun d n x h => (hs ⟨(d, n), x, h⟩).executes, fun d n γ hγ => ?_⟩
  have relaxed : Cook s.oalg () (BDDIn n (1 / (2 * γ)) d) (uSVP' (n + 1) γ (d + 1)) (fun _ => HasIndependentColumns)
      (shiftCount d n * (d * n + 1)) := fun x hx =>
    runs (hs ⟨(d, n), x, hx.1⟩) (queries_bddVia hx.1) (det_bddVia hγ hx) fits_uSVP' (total_uSVP' hγ)
  refine ⟨relaxed, fun x hx => ⟨(relaxed x hx).1, fun p hp => ?_⟩⟩
  have := (total_SVP (d := d + 1) n.succ_pos hγ).spec hp
  exact ((relaxed x hx).2 p hp).mono (fun _ _ wins inst => wins inst.1) (fun _ => id) le_rfl fun _ => id

/-- [LM09] Theorem 2 on the machine. -/
theorem exists_theorem2 : ∃ᵈ s : Made, Theorem2 s.oalg := by
  let ι := Σ k : ℕ × ℕ × ℕ, {B : RatMatrix k.1 k.2.1 // HasIndependentColumns B}
  have inp := (poly_told (ι := ι) (u := fun _ => 0) (x := fun i => (unary i.1.2.2, i.2.1))).2
  have hg : PolyU _ fun i : ι => i.1.2.2 := inp.fst.un_length.congr fun _ => by simp [unary]
  have hB := inp.snd
  obtain ⟨s, hs⟩ := (fast (brisk_usvpVia (.of_bd (by poly)) hg hB fun i => i.2.2) (fun i => asks_usvpVia i.2.2)
    hB.enum_of_matrix).exists_oalg
  exact ⟨s, fun d n g B h => (hs ⟨(d, n, g), B, h⟩).executes, fun d n g γ hγ hg B hB => runs
    (hs ⟨(d, n, g), B, hB.1⟩) ((((queries_usvpVia g B).and_asks (asks_usvpVia hB.1)).and_asks asks_inside).weaken
      fun _ h => ⟨h.1.2, h.2⟩)
    (det_usvpVia hγ hg hB) fits_BDD total_BDD⟩

/-- [LM09] Theorem 4 on the machine. -/
theorem exists_theorem4 : ∃ᵈ s : Made, Theorem4 s.oalg := by
  obtain ⟨s, hs⟩ := (fast_gapVia (poly_told (ι := Σ n, RatMatrix n n × ℚ) (u := fun _ => 0) (x := (·.2))).2).exists_oalg
  refine ⟨s, fun n γ hn hγ => ⟨total_BDD.exists_orc, fun 𝒪 h𝒪 x hx => ⟨(hs ⟨n, x⟩).executes,
    (hs ⟨n, x⟩).runs _ _ _ _ spends_gapVia.asks spends_gapVia.cost fun μ hμ => ⟨hμ.le_pr (sub_le_self _
      (by positivity)) ?_, fun no => (PMF.pr_le_one ..).antisymm (hμ.le_pr le_rfl ?_)⟩⟩⟩⟩
  · rw [sub_sub_cancel]
    exact prob_gapVia (ε := 0) hn hγ.le le_rfl (by simp) (by rwa [sub_zero]) hx
  · have ⟨hB, hd⟩ : HasIndependentColumns x.1 ∧ 0 < x.2 :=
      hx.elim (fun yes => ⟨yes.1, yes.2.1⟩) fun no => ⟨no.1, no.2.1⟩
    exact (prob_gapVia_no (ε := 0) hn hγ.le (by rwa [sub_zero]) hB hd no).trans_eq (by simp)

end QL.LM09
