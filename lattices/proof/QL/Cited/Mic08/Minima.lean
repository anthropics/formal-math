/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.Mic08.Adapt
import QL.Algo.Lattice.Basis.Solve
import QL.Algo.Lattice.Data.Size
import QL.Lattice.Euclid.Short.Minima
import QLStatement.Base.Number.Places

/-! # [Mic08], Theorems 2 and 3, Corollaries 4 and 5: SMP, SIVP, SAP and SVP' reduce to CVP

The outputs are correct if the oracle answers instances by solutions; the form of the queries does not depend on the
answers. The reduction from SMP is fast if the answers are solutions for a factor of polynomial bit length, or if
all answers have polynomial size. -/

public section

namespace QL.Common.Mic08

open Matrix Alg GMSS99 Euclid

variable {d n : ℕ} {γ : ℝ} {B : RatMatrix d n}

/-! ## Oracles for SVP' exist: it is a special case of SAP -/

/-- The columns other than the `i`-th. -/
private def others (B : RatMatrix d n) (i : Fin n) : List (RatVector d) := ((List.finRange n).filter (· ≠ i)).map B.col

private theorem avoids_others_iff (hB : HasIndependentColumns B) {i : Fin n} {v : RatVector d} :
    toSpace v ∈ (latticeOf B : Set _) \ Submodule.span ℝ (toSpace '' {w | w ∈ others B i}) ↔ Uses B i v := by
  have avoids (z : Fin n → ℤ) : B *ᵥ ratV z ∉ Submodule.span ℚ {w | w ∈ others B i} ↔ z i ≠ 0 :=
    (mulVec_mem_others hB).not.trans (by simp)
  simp only [Set.mem_sdiff, SetLike.mem_coe, pt_mem_span, mem_latP]
  constructor
  · rintro ⟨⟨z, rfl⟩, out⟩
    exact ⟨z, (avoids z).1 out, rfl⟩
  · rintro ⟨z, ne, rfl⟩
    exact ⟨⟨z, rfl⟩, (avoids z).2 ne⟩

private theorem inst_others (hB : HasIndependentColumns B) (i : Fin n) : (SAPIn n γ d).IsInstance (B, others B i) :=
  ⟨hB, Set.not_subset.2 ⟨_, (avoids_others_iff hB).2 (uses_col B i)⟩⟩

private theorem sol_of_sol_others (hB : HasIndependentColumns B) {i : Fin n} {v : RatVector d}
    (h : (SAPIn n γ d).IsSolution (B, others B i) v) :
    (SVP' n γ d).IsSolution (B, i) v :=
  ⟨(avoids_others_iff hB).1 h.1, fun _ uses => h.2 _ ((avoids_others_iff hB).2 uses)⟩

/-- Oracles for `SVP'_γ` exist. -/
theorem total_SVP' (hγ : 1 ≤ γ) : (SVP' n γ d).Total := fun x hx =>
  (total_SAP hγ _ (inst_others hx x.2)).imp fun _ => sol_of_sol_others hx

/-! ## From SVP' to CVP -/

/-- The answers `v` of a CVP oracle to the queries `q i = (C, t)` are moved by `u - t`, and the one closest to `u` is
chosen. -/
theorem sure_closest {J : Type} {l : List J} {q : J → RatMatrix d n × RatVector d} {f : J → RatVector d → RatVector d}
    {u : RatVector d} {F : RatVector d → Prop} {j : J} (basis : ∀ i ∈ l, HasIndependentColumns (q i).1) (hj : j ∈ l)
    (moved : ∀ v, f j v - u = v - (q j).2) (feasible : ∀ i ∈ l, ∀ v ∈ qlat (q i).1, F (f i v)) :
    (cands l q fun i v => some (f i v)).Sure (CVPIn n γ d).ans
      fun s => ∃ w ∈ closest u s,
        F w ∧ ‖toSpace w - toSpace u‖ ≤ γ * Metric.infDist (toSpace (q j).2) (latticeOf (q j).1) := by
  refine sure_cands.mono fun s ⟨origin, answered⟩ => ?_
  obtain ⟨_, answer, mem⟩ := answered j hj
  obtain ⟨v, hv, -, near⟩ := answer (basis j hj)
  obtain ⟨w, hw, mem_s, le⟩ := exists_closest_list u (mem v hv _ rfl)
  obtain ⟨i, hi, v', answer', ⟨⟩⟩ := origin w mem_s
  obtain ⟨_, ⟨⟩, mem', -⟩ := answer' (basis i hi)
  refine ⟨_, hw, feasible i hi v' (mem_latP_iff_qlat.1 mem'), ?_⟩
  calc ‖toSpace (f i v') - toSpace u‖ ≤ ‖toSpace (f j v) - toSpace u‖ := le
    _ = ‖toSpace v - toSpace (q j).2‖ := by rw [← map_sub toSpace, moved, map_sub toSpace]
    _ ≤ γ * Metric.infDist (toSpace (q j).2) (latticeOf (q j).1) := near

/-- [Mic08, Theorem 3], the queries. -/
theorem asks_svp' {x : RatMatrix d n × Fin n} (hx : HasIndependentColumns x.1) {ans} : (svp' x).Asks ans (Inside x.1) :=
  .step_bind <| .step_bind <| .bind (asks_cands (List.forall_mem_map.2 fun j _ => inside_pow hx x.2 j)) fun _ _ => .step

/-- [Mic08, Theorem 3], the output. -/
theorem sure_svp' (hγ : 1 ≤ γ) {x : RatMatrix d n × Fin n} (hx : HasIndependentColumns x.1) :
    (svp' x).Sure (CVPIn n γ d).ans fun o => ∃ v ∈ o, (SVP' n γ d).IsSolution x v := by
  obtain ⟨B, i⟩ := x
  obtain ⟨a, uses, optimal⟩ := total_SVP' (le_refl 1) (B, i) hx
  simp only [one_mul] at optimal
  obtain ⟨j, hj, mem, -⟩ := uses.exists_mem_exps hx (norm_pt_le_iff_dot.1 (optimal _ (uses_col B i)))
  have best := sure_closest (γ := γ) (u := 0) (q := id) (f := fun q v => v - q.2) (F := Uses B i)
    (by simpa using fun _ _ => isBasis_powBasis hx)
    (List.mem_map_of_mem (f := fun j => (powBasis B i j, powCol B i j)) hj) (fun _ => sub_zero _)
    (by simpa using fun _ _ _ => uses_sub_powCol)
  simp only [closest, sub_zero, map_zero toSpace] at best
  refine .step_bind (.step_bind (best.bind fun _ ⟨w, hw, uses_w, short⟩ => .step ⟨w, hw, uses_w, fun y uses_y => ?_⟩))
  calc ‖toSpace w‖ ≤ γ * Metric.infDist (toSpace (powCol B i j)) (latticeOf (powBasis B i j)) := short
    _ ≤ γ * ‖toSpace (a + powCol B i j) - toSpace (powCol B i j)‖ := by
      gcongr
      exact distanceTo_le (mem_latP_iff_qlat.2 mem) _
    _ = γ * ‖toSpace a‖ := by rw [map_add toSpace, add_sub_cancel_right]
    _ ≤ γ * ‖toSpace y‖ := by
      gcongr
      exact optimal y uses_y

private theorem asks_onCvp {α : Type} {t : Alg (Svp' d n) α} (asks : t.Asks ⊤ (SameLat B)) {ans} :
    (t.subst svp').Asks ans (Inside B) :=
  .subst (ans := ⊤) (fun _ _ _ => trivial) asks fun _ same =>
    (asks_svp' same.1).mono fun _ inside => ⟨inside.1, same.2 ▸ inside.2⟩

private theorem sure_onCvp {α : Type} {t : Alg (Svp' d n) α} (hγ : 1 ≤ γ) {P} (sure : t.Sure (SVP' n γ d).ans P) :
    (t.subst svp').Sure (CVPIn n γ d).ans P :=
  sure.subst_asked fun _ _ o out basis => sure_svp' hγ basis o out

/-! ## From SAP to SVP' -/

section
variable [∀ r ν, (smithTask r ν).Method] {x : RatMatrix d n × List (RatVector d)}

/-- [Mic08, Corollary 5], the queries. -/
theorem asks_sap (hx : HasIndependentColumns x.1) {ans} : (sap x).Asks ans (SameLat x.1) :=
  .step_bind <| .bind .none fun _ out => .bind .step fun _ _ => .bind
    (asks_cands fun _ _ => sure_adaptKer _ out ▸ ⟨isBasis_adapt hx, lat_adapt hx⟩) fun _ _ => .step

theorem asks_sapCvp (hx : HasIndependentColumns x.1) {ans} : (sapCvp x).Asks ans (Inside x.1) :=
  asks_onCvp (asks_sap hx)

/-- [Mic08, Corollary 5], from SAP to SVP'. -/
theorem sure_sap (hx : (SAPIn n γ d).IsInstance x) :
    (sap x).Sure (SVP' n γ d).ans fun o => ∃ v ∈ o, (SAPIn n γ d).IsSolution x v := by
  obtain ⟨B, G⟩ := x
  obtain ⟨hB, not_subset⟩ := hx
  have basis : HasIndependentColumns (adapt B (listSpan ℚ G)) := isBasis_adapt hB
  refine .step_bind (sure_adaptKer.bind ?_)
  rintro _ rfl
  refine .step_bind (sure_cands.bind fun s ⟨origin, answered⟩ => .step ?_)
  have beats y (mem : y ∈ latticeOf B) (out : y ∉ Submodule.span ℝ (toSpace '' {v | v ∈ G})) :
      ∃ v ∈ s, ‖toSpace v‖ ≤ γ * ‖y‖ := by
    obtain ⟨u, rfl⟩ := exists_pt_of_mem mem
    obtain ⟨i, hi, uses⟩ := (notMem_iff_uses hB (mem_latP_iff_qlat.1 mem)).1 (mt pt_mem_span.2 out)
    obtain ⟨_, answer, mem_s⟩ := answered i hi
    obtain ⟨v, hv, -, short⟩ := answer basis
    exact ⟨v, mem_s v hv v rfl, short u uses⟩
  obtain ⟨y₀, mem₀, out₀⟩ := Set.not_subset.1 not_subset
  obtain ⟨v₀, hv₀, -⟩ := beats y₀ mem₀ out₀
  obtain ⟨w, hw, mem_s, -⟩ := exists_shortest_list hv₀
  obtain ⟨i, hi, _, answer, ⟨⟩⟩ := origin w mem_s
  obtain ⟨_, ⟨⟩, uses, -⟩ := answer basis
  have mem : w ∈ qlat B := (qlat_adapt hB).le uses.mem
  have out : toSpace w ∉ Submodule.span ℝ (toSpace '' {v | v ∈ G}) :=
    mt pt_mem_span.1 ((notMem_iff_uses hB mem).2 ⟨i, hi, uses⟩)
  refine ⟨w, hw, ⟨mem_latP_iff_qlat.2 mem, out⟩, fun y hy => ?_⟩
  obtain ⟨v, hv, short⟩ := beats y hy.1 hy.2
  exact (norm_shortest_le hw hv).trans short

/-- [Mic08, Corollary 5 and Theorem 3], from SAP to CVP. -/
theorem sure_sapCvp (hγ : 1 ≤ γ) (hx : (SAPIn n γ d).IsInstance x) :
    (sapCvp x).Sure (CVPIn n γ d).ans fun o => ∃ v ∈ o, (SAPIn n γ d).IsSolution x v := sure_onCvp hγ (sure_sap hx)

end

/-! ## From SMP and SIVP to SVP' -/

section
variable {S : List (RatVector d)}

/-- [Mic08, Theorem 2], the queries. -/
theorem asks_smp [∀ r ν, (smithTask r ν).Method] (hB : HasIndependentColumns B) {ans} : (smp B).Asks ans (SameLat B) :=
  .bind (.forEach ⊤ trivial (fun _ _ _ _ _ _ _ _ => trivial) fun _ _ _ S _ _ =>
    (asks_sap (x := (B, S)) hB).bind fun _ _ => .step) fun _ _ => .pure

/-- [Mic08, Corollary 4], the queries. -/
theorem asks_smpCvp [∀ r ν, (smithTask r ν).Method]
    (hB : HasIndependentColumns B) {ans} : (smpCvp B).Asks ans (Inside B) := asks_onCvp (asks_smp hB)

/-- Below full rank a round finds a vector outside the span, of norm at most `γ λ_(k+1)`. -/
private theorem sure_sap_lam [∀ r ν, (smithTask r ν).Method] (hγ : 1 ≤ γ) (hB : HasIndependentColumns B)
    (lt : S.length + 1 ≤ n) :
    (sap (B, S)).Sure (SVP' n γ d).ans fun o => ∃ w ∈ o, toSpace w ∈ latticeOf B ∧ w ∉ listSpan ℚ S ∧
      ‖toSpace w‖ ≤ γ * successiveMinimum (latticeOf B) (S.length + 1 :) := by
  have rank_lt : Module.finrank ℝ (Submodule.span ℝ (toSpace '' {x | x ∈ S})) < S.length + 1 := by
    rw [finrank_span_pt, ← Set.range_list_get]
    exact (finrank_range_le_card _).trans_lt (by simp)
  obtain ⟨y, mem, out, short⟩ :=
    exists_notMem_norm_le_lam (isLat_latP B) (lt.trans_eq hB.rk_latP.symm) rank_lt
  refine (sure_sap (x := (B, S)) ⟨hB, fun subset => out (subset mem)⟩).mono ?_
  rintro _ ⟨w, hw, ⟨mem_w, out_w⟩, optimal⟩
  exact ⟨w, hw, mem_w, mt pt_mem_span.2 out_w, (optimal y ⟨mem, out⟩).trans (by gcongr)⟩

/-- The invariant of Theorem 2: independent lattice vectors `s_1, …, s_k` with `‖s_i‖ ≤ γ λ_i`. -/
private structure Found (γ : ℝ) (B : RatMatrix d n) (k : ℕ) (S : List (RatVector d)) : Prop where
  length : S.length = k
  mem (i : Fin k) : toSpace (S.getD i 0) ∈ latticeOf B
  indep : LinearIndependent ℚ fun i : Fin k => S.getD i 0
  short (i : Fin k) : ‖toSpace (S.getD i 0)‖ ≤ γ * successiveMinimum (latticeOf B) (i + 1)

/-- A short lattice vector outside the span of `S` extends the invariant. -/
private theorem Found.snoc {w : RatVector d} (h : Found γ B S.length S) (mem : toSpace w ∈ latticeOf B)
    (out : w ∉ listSpan ℚ S) (short : ‖toSpace w‖ ≤ γ * successiveMinimum (latticeOf B) (S.length + 1 :)) :
    Found γ B (S.length + 1) (S ++ [w]) where
  length := by simp
  mem i := by
    induction i using Fin.lastCases with
    | last => simpa using mem
    | cast i => simpa using h.mem i
  indep := by
    have entries : (fun i : Fin (S.length + 1) => (S ++ [w]).getD i 0) = Fin.snoc (fun i => S.getD i 0) w := by
      ext1 i
      induction i using Fin.lastCases <;> simp
    have range : Set.range (fun i : Fin S.length => S.getD i 0) = {x | x ∈ S} := by
      ext
      simp [List.mem_iff_getElem, Fin.exists_iff]
    rw [entries, linearIndependent_finSnoc, range]
    exact ⟨h.indep, out⟩
  short i := by
    induction i using Fin.lastCases with
    | last => simpa using short
    | cast i => simpa using h.short i

private theorem found_nil : Found γ B 0 [] :=
  { length := rfl, mem := nofun, indep := linearIndependent_empty_type (ι := Fin 0), short := nofun }

private theorem Found.round [∀ r ν, (smithTask r ν).Method]
    (hγ : 1 ≤ γ) (hB : HasIndependentColumns B) {u v : List ℕ} {a : ℕ} (split : List.range n = u ++ a :: v)
    (h : Found γ B u.length S) : (smpRound B S).Sure (SVP' n γ d).ans (Found γ B (u ++ [a]).length) := by
  have rank : n = u.length + (v.length + 1) := by simpa using congrArg List.length split
  rw [List.length_append, List.length_singleton, ← h.length] at *
  refine (sure_sap_lam hγ hB (by omega)).bind ?_
  rintro _ ⟨w, rfl, mem, out, short⟩
  exact .step (h.snoc mem out short)

/-- [Mic08, Theorem 2], the output. -/
theorem sure_smp [∀ r ν, (smithTask r ν).Method] (hγ : 1 ≤ γ) (hB : HasIndependentColumns B) :
    (smp B).Sure (SVP' n γ d).ans fun o => ∃ v ∈ o, (SMPIn n γ d).IsSolution B v := by
  have rounds : (forEach (List.range n) [] fun _ => smpRound B).Sure (SVP' n γ d).ans
      (Found γ B (List.range n).length) :=
    .forEach (fun u => Found γ B u.length) found_nil fun _ _ _ _ split found => found.round hγ hB split
  rw [List.length_range] at rounds
  exact rounds.bind fun _ found => .pure ⟨_, rfl, ⟨found.mem, found.indep⟩, found.short⟩

/-- [Mic08, Corollary 4], for SMP. -/
theorem sure_smpCvp [∀ r ν, (smithTask r ν).Method] (hγ : 1 ≤ γ) (hB : HasIndependentColumns B) :
    (smpCvp B).Sure (CVPIn n γ d).ans fun o => ∃ v ∈ o, (SMPIn n γ d).IsSolution B v := sure_onCvp hγ (sure_smp hγ hB)

/-- The vectors found have norm at most `2^(g + 2 leafCount B)`, since `‖s_i‖ ≤ γ λ_i` and `γ ≤ 2^g`. -/
private theorem Found.norm_le {g k : ℕ} (hγ : γ ≤ 2 ^ g) (hB : HasIndependentColumns B) (le : k ≤ n)
    (h : Found γ B k S) :
    ∀ v ∈ S, toSpace v ∈ latticeOf B ∧ ‖toSpace v‖ ≤ 2 ^ (g + 2 * leafCount B) := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have lt : i < k := h.length ▸ hi
  rw [show S[i] = S.getD i 0 by simp [hi], pow_add]
  exact ⟨h.mem ⟨i, lt⟩, (h.short ⟨i, lt⟩).trans
    (mul_le_mul hγ (hB.lam_le_leafCount (j := i + 1) (lt.trans_le le)) (lam_nonneg ..) (by positivity))⟩

end

/-- The output of Corollary 5 is one of the answers. -/
private theorem sure_sap_answer {x : RatMatrix d n × List (RatVector d)} {ans} :
    (sap x).Sure ans fun o => ∀ v ∈ o, ∃ q, ans q (some v) := by
  refine .step_bind (Sure.bind (P := ⊤) (fun _ _ => trivial) fun C _ =>
    .step_bind (sure_cands.bind fun l found => .step ?_))
  intro v shortest
  obtain ⟨i, -, _, answer, ⟨⟩⟩ := found.1 v (mem_of_shortest shortest)
  exact ⟨_, answer⟩

/-- The output of Theorem 3 is the difference of an answer and its target. -/
private theorem sure_svp'_answer {x : RatMatrix d n × Fin n} {ans} :
    (svp' x).Sure ans fun o => ∀ v ∈ o, ∃ p : (RatMatrix d n × RatVector d) × RatVector d,
      ans p.1 (some p.2) ∧ v = p.2 - p.1.2 := by
  refine .step_bind (.step_bind (sure_cands.bind fun l found => .step ?_))
  intro v shortest
  obtain ⟨j, -, w, answer, ⟨⟩⟩ := found.1 v (mem_of_shortest shortest)
  exact ⟨(_, w), answer, rfl⟩

/-! ## Time -/

variable {Γ : Ctx} {d n g : Γ.ι → ℕ} {B : ∀ i, RatMatrix (d i) (n i)} {γ : Γ.ι → ℝ}

section
variable {ans : ∀ i, AllowedAnswers (Svp' (d i) (n i))} (h : Short Γ (fun _ q => HasIndependentColumns q.1) ans)
  (hn : PolyU Γ n)
include h hn

@[poly] theorem brisk_sap {x : ∀ i, RatMatrix (d i) (n i) × List (RatVector (d i))} (hx : Poly Γ x)
    (b : ∀ i, HasIndependentColumns (x i).1) :
    Brisk Γ ans fun i => sap (x i) := by
  have dim := hx.fst.enum_of_matrix
  refine .bind (.step _ ?_) (.bind (brisk_adaptKer (.fin hn.weaken) hx.fst.weaken .var) (.bind (.step _ ?_)
    (.bind (h.weaken.weaken.weaken.cands .var ?_ (fun p _ _ => (isBasis_adaptFrom (b _)).step_bind _ p.1.2.2) ?_)
      (.step _ ?_)))) <;> poly

/-- [Mic08, Theorem 2], the time: the answers are solutions for a factor `γ ≤ 2^g`. -/
theorem brisk_smp (hg : PBd Γ g) (one : ∀ i, 1 ≤ γ i) (le : ∀ i, γ i ≤ 2 ^ g i) (hB : Poly Γ B)
    (b : ∀ i, HasIndependentColumns (B i)) (solved : ∀ i q o, ans i q o → (SVP' (n i) (γ i) (d i)).ans q o) :
    Brisk Γ ans fun i => smp (B i) := by
  have small : Small Γ (fun i => List (RatVector (d i))) fun i S =>
      S.length ≤ n i ∧ ∀ v ∈ S, toSpace v ∈ latticeOf (B i) ∧ ‖toSpace v‖ ≤ 2 ^ (g i + 2 * leafCount (B i)) :=
    (small_latP hB.leafCount (hg.add ((PBd.const 2).mul hB.leafCount))).list hn.bd
  refine .bind (.forEach (fun i u => Found (γ i) (B i) u.length) (fun _ => found_nil) ?_ (small.mono ?_)
    (by poly) .nil ?_) (.pure (by poly))
  · exact fun i _ _ _ _ split found _ out => found.round (one i) (b i) split _ (out.mono (solved i))
  · rintro i S ⟨u, v, split, found⟩
    have rank : u.length ≤ n i := by
      simpa using (List.sublist_append_left u v).length_le.trans_eq (congrArg List.length split).symm
    exact ⟨found.length.trans_le rank, found.norm_le (le i) (b i) rank⟩
  · exact .bind (brisk_sap h.weaken hn.weaken (hB.weaken.mk Poly.var.snd) fun _ => b _) (.step _ (by poly))

/-- The time of Theorem 2 if the answers, right or wrong, have polynomial size. -/
private theorem brisk_smp_of_small (hB : Poly Γ B) (b : ∀ i, HasIndependentColumns (B i))
    (small : Small Γ (fun i => RatVector (d i)) fun i v => ∃ q, ans i q (some v)) : Brisk Γ ans fun i => smp (B i) := by
  refine .bind (.forEach (fun i u S => S.length ≤ u.length ∧ ∀ v ∈ S, ∃ q, ans i q (some v))
    (fun _ => ⟨le_rfl, nofun⟩) ?_ ((small.list hn.bd).mono ?_) (by poly) .nil ?_) (.pure (by poly))
  · rintro i u _ _ S - ⟨length, answers⟩
    refine sure_sap_answer.bind fun o answer => .step ⟨?_, List.forall_mem_append.2 ⟨answers, by simpa using answer⟩⟩
    cases o <;> simp <;> omega
  · rintro i S ⟨u, v, split, length, answers⟩
    refine ⟨length.trans ?_, answers⟩
    simpa using (List.sublist_append_left u v).length_le.trans_eq (congrArg List.length split).symm
  · exact .bind (brisk_sap h.weaken hn.weaken (hB.weaken.mk Poly.var.snd) fun _ => b _) (.step _ (by poly))

end

variable {ans : ∀ i, AllowedAnswers (Cvp (d i) (n i))} (h : Short Γ (fun _ q => HasIndependentColumns q.1) ans)
  (hn : PolyU Γ n)
include h hn

@[poly] theorem brisk_svp' {x : ∀ i, RatMatrix (d i) (n i) × Fin (n i)} (hx : Poly Γ x)
    (b : ∀ i, HasIndependentColumns (x i).1) :
    Brisk Γ ans fun i => svp' (x i) := by
  let l i := exps ((x i).1.col (x i).2 ⬝ᵥ (x i).1.col (x i).2 / gapSq (x i).1 (x i).2)
  let Δ := Γ.ext (fun _ => List ℕ) fun i => (Alg.step [2008, 3, 0] (l i)).Out (ans i)
  have exponent : PolyU (Δ.ext (fun _ => ℕ) fun p j => j ∈ p.2.1) fun p => p.2.1 :=
    .of_le .var Poly.var.un_length.weaken fun ⟨⟨_, _, out⟩, _, mem⟩ => by
      obtain rfl := out_step.1 out
      exact (lt_length_of_mem_exps mem).le
  refine .bind (.step _ ?_) (.bind (.step _ (.list_map .var ?_))
    (.bind (h.weaken.weaken.cands .var .var ?basis ?_) (.step _ ?_)))
  case basis =>
    rintro ⟨_, _, out⟩
    obtain rfl := out_step.1 out
    exact List.forall_mem_map.2 fun _ _ => isBasis_powBasis (b _)
  all_goals poly

/-- The queries to SVP' of a text `t` are answered by the reduction of Theorem 3. -/
private theorem brisk_onCvp {α : Γ.ι → Type} [∀ i, Enc (α i)] {t : ∀ i, Alg (Svp' (d i) (n i)) (α i)}
    (asks : ∀ i, (t i).Asks ⊤ (SameLat (B i)))
    (time : Short Γ (O := fun i _ => RatVector (d i)) (fun _ q => HasIndependentColumns q.1)
      (fun i q => (svp' q).Out (ans i)) →
      Brisk Γ (fun i q => (svp' q).Out (ans i)) t) : Brisk Γ ans fun i => (t i).subst svp' := by
  have answer : Brisk (Γ.ext (fun i => RatMatrix (d i) (n i) × Fin (n i)) fun _ q => HasIndependentColumns q.1)
      (fun p => ans p.1)
      fun p => svp' p.2.1 := brisk_svp' h.weaken hn.weaken .var fun p => p.2.2
  exact brisk_subst (time (.out answer.feas)) (fun i => (asks i).mono fun _ => And.left) answer fun _ _ => trivial

derive_poly sapCvp [brisk_onCvp, asks_sap] as Brisk given (HasIndependentColumns x.1)

/-- [Mic08, Corollary 4], the time. -/
theorem brisk_smpCvp (hg : PBd Γ g) (one : ∀ i, 1 ≤ γ i) (le : ∀ i, γ i ≤ 2 ^ g i) (hB : Poly Γ B)
    (b : ∀ i, HasIndependentColumns (B i)) (solved : ∀ i q o, ans i q o → (CVPIn (n i) (γ i) (d i)).ans q o) :
    Brisk Γ ans fun i => smpCvp (B i) :=
  brisk_onCvp h hn (fun i => asks_smp (b i)) fun short => brisk_smp short hn hg one le hB b
    fun i _ o out basis => sure_svp' (one i) basis o (out.mono (solved i))

/-- The time of Corollary 4 if the queries that are answered and the answers, right or wrong, have polynomial size. -/
theorem brisk_smpCvp_of_small (hB : Poly Γ B) (b : ∀ i, HasIndependentColumns (B i))
    (small : Small Γ (fun i => (RatMatrix (d i) (n i) × RatVector (d i)) × RatVector (d i)) fun i p =>
      ans i p.1 (some p.2)) :
    Brisk Γ ans fun i => smpCvp (B i) := by
  refine brisk_onCvp h hn (fun i => asks_smp (b i)) fun short => brisk_smp_of_small short hn hB b ?_
  exact (small.image (f := fun _ p => p.2 - p.1.2) (by poly)).mono fun _ v ⟨_, out⟩ => sure_svp'_answer _ out v rfl

end QL.Common.Mic08
