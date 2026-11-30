/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.SharpEnds.Close
import QL.P01.Eight.Isometry.Solved
import QL.P01.Sharp.Circuit.Bridge
import QL.P01.Sharp.Circuit.Written
import QL.P01.LongCircuits.Bridge
import QL.P01.Adjoint.Poly.Params
import QL.P01.Adjoint.Chains.ParamsTime
import QL.Machine.Runs.Halting
import QL.P01.SharpEnds.Words
import QL.P01.Adjoint.Chains.Params

/-! # Theorems 31.1, 31.2 and 38.3 (d) on the trusted machine -/

public section

namespace QL.Iso

open QL.Sharp QL.Long QL.Pair Real

/-- A number between `(k m)^(lg R)` and a bound `S`, up to polynomial factors, is computed. -/
theorem gauge_leadAt {Γ : Ctx} {k m p : Γ.ι → ℕ} {R : Γ.ι → ℚ} {S : Γ.ι → ℝ} (hk : PolyU Γ k) (hm : PolyU Γ m)
    (lead : Poly Γ fun i => powLog (k i * m i) (R i)) (pos : ∀ i, 1 ≤ k i ∧ 1 ≤ m i) (one_le_R : ∀ i, 1 ≤ R i)
    (hp : PBd Γ p) (one_le : ∀ i, 1 ≤ S i)
    (le : ∀ i, leadAt (k i) (m i) (R i) ≤ p i * S i) (same : Γ.ι → Γ.ι → Prop := ⊥)
    (blind : Indifferent same fun i => (k i, m i, R i) := by nofun) :
    Gauge Γ (fun i => leadAt (k i) (m i) (R i)) S same := by
  have base i : 1 ≤ k i * m i := Nat.mul_pos (pos i).1 (pos i).2
  have lower i := (powLog_le (base i) (one_le_R i)).trans (le i)
  have positive i : (1 : ℝ) ≤ powLog (k i * m i) (R i) := mod_cast Nat.one_le_pow _ _ (base i)
  refine (Gauge.of_le lead hp (fun i => (positive i).trans (lower i)) lower same
    (blind.comp fun (k, m, R) => powLog (k * m) R)).absorb (hk.bd.mul hm.bd)
    (fun i => (le_mul_powLog (base i) (one_le_R i)).trans (by gcongr; simp)) fun i => ?_
  exact le_mul_of_one_le_left (zero_le_one.trans (one_le i)) (mod_cast base i)

private theorem T_zero_one (m : ℕ) : T 0 0 m 1 = 1 := by simp [T]

theorem steps_eq (q : UnitsQuery) (C τ β) : dualSteps C q τ β = dualSteps 0 q τ 1 * β ^ C := by
  simp only [dualSteps, T]; split <;> simp

theorem IsDualInput.one_le_steps {q : UnitsQuery} (h : IsDualInput q) (τ : ℚ) : 1 ≤ dualSteps 0 q τ 1 := by
  simp only [dualSteps, T_zero_one, mul_one]
  split
  · exact one_le_T_zero
  · exact one_le_rpow (mod_cast Nat.mul_pos (Nat.succ_pos _) h.rank)
      (logb_nonneg one_lt_two (Rat.cast_one.ge.trans (Rat.cast_le.2 (le_max_of_le_left h.one_le))))

/-- The bounds of Theorem 38.3, from `(k m)^(lg R)`. -/
theorem leadAt_le_steps {q : UnitsQuery} (hm : 1 ≤ q.r) (τ : ℚ) :
    leadAt (kForm q.G) q.r (bigR q.r τ q.R) ≤ ((q.r + 2) ^ 24 : ℕ) * dualSteps 0 q τ 1 := by
  simp only [dualSteps, T_zero_one, mul_one]
  split
  · rename_i e
    rw [e.1, e.2]
    exact leadAt_bigR_zero_le hm (Nat.succ_pos _) kForm_le
  · exact le_mul_of_one_le_left (by positivity) (mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _))

open scoped Function

variable [Lagrange.Program] {𝒞 : Circuits} (h : 𝒞.Good)
include h

/-- Theorem 31.1 on the machine. -/
theorem exists_decomposes : ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C ≥ C₀, Decomposes s.prog C := by
  let ι := {q : GramQuery // q.Valid}
  have input := Poly.given (x := fun q : ι => (q.1.G, q.1.ε))
  have hq : Poly (.given _) fun q : ι => q.1 := GramQuery.poly_of input.fst.enum_of_matrix.un input.fst input.snd
  have hm := GramQuery.polyU_m hq
  obtain ⟨steps, space, le⟩ := gauges_front hm hm (fun q => ⟨q.2.pos, q.2.pos⟩) (same := Eq on (·.1.m))
    fun _ _ e => congrArg₂ _ e e
  obtain ⟨P, C₀, books, H⟩ := h.solvesTask _ Circuits.via_decompose h.solves_decompose hq (·.2) steps space le
  exact ⟨P, C₀, fun C hC => ⟨books, fun q hm hG hε => H C hC ⟨q, hm, hG, hε⟩⟩⟩

/-- Theorem 31.2 (a), on the machine. -/
theorem exists_summandsFromFrames : ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C ≥ C₀, SummandsFromFrames s.prog C := by
  let ι := {x : FrameData // x.query.Valid}
  have hx := FrameData.of_input (Poly.given (x := fun x : ι => x.1.input))
  have pair := FrameData.poly_toPairData hx
  have hr := PairData.polyU_r pair
  have pos (x : ι) : 1 ≤ x.1.r := Fin.pos_iff_nonempty.2 x.2.pair.pos
  obtain ⟨c, printed⟩ := exists_szK_le_framesSteps
  have both : Poly (.given fun x : ι => x.1.input) fun x => (x.1.query, x.1.query.prepared) :=
    (FrameData.poly_query hx).mk (FrameQuery.poly_prepared (FrameData.poly_query hx) (·.2))
  have held := both.held
  have hn := poly_szNat held.snd.snd (hr.le .holding) (GenPar.poly_Rsq (GenQuery.poly_par held.snd.fst))
  have bounds (x : ι) := szNat_bounds x.2.toGen.one_le (pos x) (Rsq := x.1.query.RSq) (le_max_left ..)
  let S (x : ι) := framesSteps c x.1.r (kOf x.1.query.L x.1.query.N) x.1.query.R 1
  have one_le x : 1 ≤ S x := (Four.one_le_szK x.2.toGen.one_le (pos x)).trans (printed x.2)
  let key (x : ι) :=
    (x.1.r, max 1 (rankTwo x.1.B), Adjoint.lam x.1.r x.1.query.RSq, Adjoint.kap x.1.query.RSq)
  have k (x : ι) : kOf x.1.query.L x.1.query.N = _ := kOf_rows
  have size := Gauge.of_le hn (.const 3) (S := S)
    (fun x => one_le_mul_of_one_le_of_one_le (by simp) (one_le x))
    (fun x => (bounds x).2.trans (mul_le_mul_of_nonneg_left (printed x.2) zero_le_three)) (Eq on key) fun x y e => by
      beta_reduce
      rw [k x, k y]
      exact congrArg (fun (r, k, l, a) =>
        min (r ^ 2 + 1) (Four.C₄ * (k * r) + sqrtUp (Four.C₄ ^ 2 * (k * r) * l ^ 2 : ℕ)) ^ (a + Four.C₄)) e
  let := preparedFrames
  obtain ⟨P, C₀, books, H⟩ := h.findsSummands key Circuits.via_frames (solves_prepared_szK h.split) (.holding both)
    (q := fun x : ι => x.1.query) held (·.2)
    (size.mono (fun x => (bounds x).1.trans (le_add_of_nonneg_right zero_le_one)) fun _ => le_rfl) (.one _) one_le
    (hr.le .holding) (l := fun _ l => l) .var (fun _ _ => id) fun _ _ => id
  refine ⟨P, C₀ + (c + 1), fun C hC => ⟨books, fun x R₁sq R₂sq v => ?_⟩⟩
  obtain ⟨q, hR⟩ := v.query
  have le := (framesSteps_mono (C := c) (C' := C) (β := 1) (by omega) (by omega) q.toGen.one_le (pos ⟨x, q⟩)
    (one_le_sqrt.2 (mod_cast le_max_left ..)) hR le_rfl).2
  refine (H C (by omega) ⟨x, q⟩).mono (fun β _ => ?_) fun _ _ => (one_mul _).le
  rw [← k ⟨x, q⟩]
  simp only [S, framesSteps, Nat.cast_one, one_pow, mul_one] at le ⊢
  exact mul_le_mul_of_nonneg_right le (by positivity)

/-- Theorem 31.2 (b), on the machine. -/
theorem exists_summands : ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C ≥ C₀, Summands s.prog C := by
  let ι := {x : PairData // x.Valid}
  have hx := PairData.of_input (Poly.given (x := fun x : ι => x.1.input))
  have hr := PairData.polyU_r hx
  have both := (PairData.poly_query hx).mk (PairData.un_kOf hx)
  have held := both.held
  obtain ⟨steps, space, le⟩ := gauges_front held.snd (hr.le .holding) (fun x => ⟨le_max_left .., x.2.1⟩)
    (same := Eq on fun x => (x.1.r, rankTwo x.1.B))
    fun _ _ e => by
      simpa only [PairData.query, kOf_rows] using congrArg (fun (r, rank) => (max 1 rank, r)) e
  let := Eight.preparedSummands
  obtain ⟨P, C₀, books, H⟩ := h.findsSummands _ Circuits.via_summands
    (Eight.solves_preparedSummands h.solves_hull h.split) (.holding both) (q := fun x : ι => x.1.query) held
    (·.2.query) steps space le (hr.le .holding) (l := fun _ l => l) .var (fun _ _ => id) fun _ _ => id
  refine ⟨P, C₀, fun C hC => ⟨books, fun x v => ?_⟩⟩
  rw [← kOf_rows]
  exact (H C hC ⟨x, v⟩).mono (fun _ _ => le_rfl) fun _ _ => le_rfl

open IntLat in
/-- Theorem 38.3, part (d) and the last sentence, on the machine. -/
theorem exists_unimodularSummands : ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C ≥ C₀, UnimodularSummands s.prog C := by
  let ι := {q : UnitsQuery // IsDualInput q}
  have input := Poly.given (x := fun q : ι => (q.1.G, q.1.W, q.1.R, q.1.ε))
  have hm := input.fst.enum_of_matrix.un
  have hq : Poly (.given _) fun q : ι => q.1 :=
    Sieve.UnitsQuery.poly_of hm input.fst input.snd.fst input.snd.snd.fst input.snd.snd.snd
  have hk := un_kForm hm (Sieve.UnitsQuery.poly_G hq)
  have one (q : ι) := le_min (q.2.one_le_steps 1) (q.2.one_le_steps 0)
  have printed (q : ι) (τ : ℚ) : leadAt (kForm q.1.G) q.1.r q.1.R ≤ ((q.1.r + 2) ^ 24 : ℕ) * dualSteps 0 q.1 τ 1 :=
    (leadAt_mono (Nat.succ_pos _) q.2.rank q.2.one_le (le_max_left ..)).trans (leadAt_le_steps q.2.rank τ)
  have size := gauge_leadAt hk hm (poly_powLog (hk.un_mul hm).toPoly (Sieve.UnitsQuery.poly_R hq))
    (fun q => ⟨Nat.succ_pos _, q.2.rank⟩) (·.2.one_le) ((hm.bd.add (.const 2)).pow 24) one
    (fun q => (le_min (printed q 1) (printed q 0)).trans_eq (mul_min_of_nonneg _ _ (Nat.cast_nonneg _)).symm)
    (Eq on fun q => (q.1.r, rankTwo q.1.G, q.1.R)) fun _ _ => congrArg fun p : ℕ × ℕ × ℚ => (p.2.1 + 1, p.1, p.2.2)
  have sure (q : ι) := h.solves_units.implements.sure _ q.2
  have same (q : ι) : (List.map toInt <$> Five.calls.units q.1).subst 𝒞.run =
      (𝒞.units q.1).bind fun l => .pure (l.map toInt) := Circuits.via_units _ ▸ rfl
  have timed := (h.solves_units.served.call hq (·.2)).map (f := fun _ => List.map toInt)
    (Poly.var.list_map (poly_toInt hm.weaken.weaken .var fun p => (sure _ _ p.1.2.2).le _ p.2.2))
  let Sound (q : ι) (l : List (Submodule ℤ (Fin q.1.r → ℤ))) := (∀ N ∈ l, IsUnimodularSummand q.1.G N) ∧
    l.Pairwise fun N N' => ∀ u ∈ N, ∀ v ∈ N', (ratM q.1.G).bilin (ratV u) (ratV v) = 0
  have summands (q : ι) l (ok : unitsTask.Ok q.1 l) : Sound q (l.map toInt) :=
    ⟨List.forall_mem_map.2 fun N mem =>
      ((isSummand_dualLat_iff q.2.form (ok.le N mem)).1 (ok.summand N mem)),
      List.pairwise_map.2 (ok.orth.imp fun le u hu v hv => le hv (ratV u) hu)⟩
  have complete (q : ι) l (all : unitsTask.Good q.1 l) : IsFullList q.1.G (l.map toInt) :=
    unitsAll_map_toInt q.2.form all
  obtain ⟨P, C₀, books, H⟩ := h.exists_solves _ .now (funext same ▸ timed) size (.one _) one
    (·.2.eps.1.le) (ok := Sound) (good := fun q => IsFullList q.1.G)
    (fun q => same q ▸ (sure q).bind fun l ok => .pure (summands q l ok))
    fun q => same q ▸ (Alg.prob_bind_pure _).trans_le
      ((Alg.prob_mono fun l _ => mt (complete q l)).trans (h.solves_units.implements.prob _ q.2))
  refine ⟨P, C₀,
    fun C le => ⟨books, fun q ok => (H C le ⟨q, ok⟩).mono (fun β _ => le_of_eq ?_) fun _ _ => (one_mul _).le⟩⟩
  rw [steps_eq q C 1, steps_eq q C 0, ← min_mul_of_nonneg _ _ (by positivity)]

end QL.Iso
