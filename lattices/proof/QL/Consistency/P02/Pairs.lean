/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Lemmas.Facts
public import QLStatement.P03.Lemmas.Peel.Induction
public import QLStatement.P03.Side.TwoCalls
import QL.Algo.Lattice.Basis.Solve
import QL.Lattice.Geometry.Transference
import QL.P02.Haar.Typical
import QL.Text.Alg.Law.Chance
import QL.Consistency.Circuits.Given

/-! # Papers 2 and 3: pairs of bases, the algorithms of Proposition 18.4 and callers of two circuits exist -/

public section

namespace QL.Consistency

open Common P02 P03 Real

/-- Lemma 2.2 of paper 2: a lattice is primitive in itself. -/
theorem exists_basesOfPair {n : ℕ} {B : List (QVec n)} (h : Indep B) : ∃ x : End.BasesOfPair, x.n = n ∧ HEq x.B B :=
  ⟨⟨n, B, B, h, h, (⊤ : Sat _).2⟩, rfl, .rfl⟩

/-- By the transference theorem every input has a solution if `g g' ≥ n`. -/
theorem total_transfer {n : ℕ} (hn : 1 ≤ n) {g g' : ℝ} (hg : 0 < g) (product : n ≤ g * g') (A H : EReal) :
    (Transfer g g' A H n).Total := by
  rintro ⟨B, T⟩ ⟨basis, (pos : 0 < T), -⟩
  have T_pos : (0 : ℝ) < T := mod_cast pos
  have lattice := isLat_latP B
  obtain short | long := le_or_gt (Euclid.successiveMinimum (latticeOf B) n) (g * T)
  · obtain ⟨v, mem, indep, norms⟩ := basis.exists_minima
    exact ⟨.inl v, ⟨mem, indep⟩, fun i => (norms i).trans_le
      ((Euclid.lam_mono lattice i.2 basis.rk_latP.ge).trans short)⟩
  · obtain ⟨y, mem, ne, norm⟩ := basis.isBasis_dualOf.exists_shortest hn
    refine ⟨.inr y, basis.lat_dualOf ▸ mem, ne, (le_div_iff₀ T_pos).2 (le_of_mul_le_mul_left ?_ hg)⟩
    have bound := Euclid.lam_mul_lam_one_dual_le lattice
    rw [basis.rk_latP, ← basis.lat_dualOf, ← norm] at bound
    nlinarith [norm_nonneg (toSpace y)]

/-- The setting of Proposition 18.4 of paper 3, with the hypotheses of part (a). -/
theorem exists_levelSetting {n : ℕ} (hn : 16 ≤ n) :
    ∃ ℛ, ∃ ν : PMF (QMat n), LevelSetting n 1 ⊤ ⊤ ℛ ν ∧ BaseFit n n ⊤ ⊤ := by
  obtain ⟨ν, perturbed⟩ := Rand.exists_perturbed_any (n := n) (by omega)
  have total : (Search.all (· = n) (Transfer ((n : ℚ) : ℝ) ((1 : ℚ) : ℝ) ⊤ ⊤)).Total :=
    Search.total_all fun _ rank => total_transfer (by omega) (mod_cast (by omega : 0 < n)) (by simp [rank]) ⊤ ⊤
  obtain ⟨ℛ, solves⟩ := total.exists_orc (p := 1 / 2)
  exact ⟨ℛ, ν, ⟨hn, mod_cast (by omega : 1 ≤ n), le_rfl, solves, perturbed⟩, le_top, le_top⟩

/-- A text that returns vectors attaining the successive minima is an algorithm `𝒜` as in part (b). -/
theorem exists_solvesSivpWith (ℛ : RandomFunction TransQ TransA) {γ : ℝ} (hγ : 1 ≤ γ) (r₁ : ℕ) :
    ∃ 𝒜, SolvesSivpWith ℛ 𝒜 γ r₁ := by
  choose! v hv using fun r (M : QMat r) (basis : Common.HasIndependentColumns M) =>
    total_SIVP (n := r) (d := r) hγ M basis
  refine ⟨fun r M => .pure (some (v r M)), fun r M _ _ basis => ⟨_, (Alg.Law.pure _).distributed, ?_⟩⟩
  simp [Search.wins, PMF.pr_pure, hv r M basis]

/-- The program that runs one of two circuits on a given input and returns the outcome meets `CallingTwo`. -/
theorem exists_callingTwo {C D : Common.QuantumCircuit} (hC : C.WellFormed) (hD : D.WellFormed) (x : List Bool) :
    ∃ (P : PolyOracleProgram) (μ : PMF (Option (List Bool))), CallingTwo C D P 0 x 1 1 (· = μ) := by
  let _ : HMode := ⟨True, ⊥, False⟩
  let _ := Phase.all
  have total := QuantumCircuit.total_servingTwo hC hD .trivial trivial
  let bd (_ : Request Crypto.Gate) := 2 * (C.outputQubits + D.outputQubits) + 1
  let t : Alg (Ask (Request Crypto.Gate) fun _ => List Bool) (Option (List Bool)) := query (.run x)
  have fast : Fast (told (fun _ : Unit => 0) fun _ => x) (fun _ => bd) fun _ => t :=
    ⟨feas_query (.const _) (.const _), .un_const _, .list .bool⟩
  obtain ⟨s, carries⟩ := fast.exists_oalg
  have once (p : Request Crypto.Gate → ℕ) (one : p (.run x) = 1) : s.oalg.Spends 0 x (servingTwo C D) p 1 :=
    (carries ()).spends _ p 1 (by simp [t, query, Alg.wp, Laws.fn, one])
  have runs :=
    (carries ()).runs (servingTwo C D) (·.WF (C.inputQubits + D.inputQubits) (C.outputQubits + D.outputQubits)) ⊤
      (t.Below (askLaws bd (servingTwo C D)))
    (.ask trivial) (by simp) fun _ => id
  refine ⟨s.oalg, _, runs.calls.mono (fun _ => subset_rfl) fun _ => And.right, once _ rfl, once _ rfl,
    runs.output.mono (fun _ => id) fun μ below => below.eq_of_dist (.ask Set.image_singleton)⟩

end QL.Consistency
