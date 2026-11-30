/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Peel.Unfold
import QL.Lattice.Smoothing.Smooth
import QL.Lattice.Geometry.Transference
import QL.Lattice.Haar.Short
import QL.Num.Logs.Basic
import QL.Lattice.Gauss.Tail.Basic
import QL.Gauss.Continuous.Tail

/-! # Paper 3, Lemmas 17.5 and 17.6

A peeling of a Haar-random lattice is dominated by the comparison process; this bounds the probabilities of the bad
events of one step. -/

public section

namespace QL.P03

open MeasureTheory Module Euclid Haar Submodule Real
open scoped ENNReal

variable {E : Type} {α β Ω : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω] {i r : ℕ} {C : ℝ≥0∞}

open Classical in
theorem tsum_mul_ite {γ : Type} (κ : PMF γ) (A : γ → Prop) :
    (∑' x, κ x * if A x then 1 else 0) = κ.toOuterMeasure {x | A x} := by
  simp [PMF.toOuterMeasure_apply, Set.indicator]

open Classical in
private theorem ite_go_le {c : Strategy E} {h : Hist E} {B : ℝ≥0∞} (bound : c.go h → B ≤ C) :
    (if c.go h then B else 0) ≤ C := by
  split_ifs with go
  exacts [bound go, zero_le]

private theorem exists_ofFn_eq {h : Hist E} (len : h.length = i) : ∃ f : Fin i → Bool × E, List.ofFn f = h :=
  len ▸ ⟨_, List.ofFn_get h⟩

/-- A function of a point and of a sign that depends measurably on the point. -/
theorem measurable_at_sign {F : Bool → α → β} (hF : ∀ ς, Measurable (F ς)) {g : α → Bool} (hg : Measurable g) :
    Measurable fun a => F (g a) a :=
  (measurable_from_prod_countable_left (f := fun p : α × Bool => F p.2 p.1) hF).comp (measurable_id.prodMk hg)

theorem StratMeas.comap [MeasurableSpace E] {c : α → Strategy E} (hc : StratMeas c) {g : β → α} (hg : Measurable g) :
    StratMeas fun b => c (g b) where
  go i := hg.prodMap measurable_id (hc.go i)
  sign i := (hc.sign i).comp (hg.prodMap measurable_id)
  s i := (hc.s i).comp (hg.prodMap measurable_id)

variable [NormedAddCommGroup E]

/-- Widths are positive. -/
abbrev Strategy.Pos (c : Strategy E) : Prop := ∀ h, c.go h → (∀ p ∈ h, p.2 ≠ 0) → 0 < c.s h

@[sign] theorem vol_pos {v : ℝ} (hv : 0 < v) : ∀ {h : Hist E}, (∀ p ∈ h, p.2 ≠ 0) → 0 < vol v h
  | [], _ => hv
  | (ς, x) :: h, ne => by
    have before := vol_pos hv fun p hp => ne p (.tail _ hp)
    have norm_pos : 0 < ‖x‖ := norm_pos_iff.2 (ne _ (.head _))
    cases ς
    exacts [mul_pos before norm_pos, div_pos before norm_pos]

open Classical in
private theorem gaussEx_ite {X : Submodule ℤ E} {s : ℝ} (hs : 0 < s) (A : E → Prop) :
    (gaussEx X s fun x => if A x then 1 else 0) = (cosetLaw X s 0).toOuterMeasure {x | A x} :=
  (ite_eq_left hs).trans (tsum_mul_ite _ _)

variable [InnerProductSpace ℝ E] {W : Submodule ℝ E} {v : ℝ}

/-! ## Measurable conditions; peelings of a random lattice -/

section
variable [MeasurableSpace E] {g : β → α}

theorem latMeas_comap {F : α → Submodule ℤ E → ℝ≥0∞} (hF : LatMeas F) (hg : Measurable g) :
    LatMeas fun b => F (g b) := fun r => (hF r).comp (hg.prodMap measurable_id)

theorem PtMeas.comap {G : α → Submodule ℤ E → E → ℝ≥0∞} (hG : PtMeas G) (hg : Measurable g) :
    PtMeas fun b => G (g b) := fun r z => (hG r z).comp (hg.prodMap measurable_id)

/-- `R` is a measurable condition on a lattice, a width and a vector of the lattice. -/
@[expose] def EvMeas (R : Submodule ℤ E → ℝ → E → Prop) : Prop :=
  ∀ r (z : Fin r → ℤ), MeasurableSet {p : ℝ × Bases E r | R (spannedLattice p.2.1) p.1 (latticePoint p.2.1 z)}

open Classical in
private theorem EvMeas.ptMeas {R : Submodule ℤ E → ℝ → E → Prop} {c : α → Strategy E} (hR : EvMeas R)
    (hc : StratMeas c) :
    PtMeas fun (p : α × (Fin i → Bool × E)) Λ x => if R Λ ((c p.1).s (List.ofFn p.2)) x then 1 else 0 :=
  fun r z => .ite ((hc.s i).prodMap measurable_id (hR r z)) measurable_const measurable_const

open Classical in
/-- The indicator of the event that the peeling ends and `R` holds of the block. -/
private noncomputable def endedEx (R : Submodule ℤ E → Prop) (c : Strategy E) (h : Hist E) (M : Submodule ℤ E) :
    ℝ≥0∞ := if ¬c.go h ∧ R M then 1 else 0

private theorem histMeas_endedEx {c : α → Strategy E} {R : Submodule ℤ E → Prop} (hc : StratMeas c)
    (hR : ∀ r, MeasurableSet {b : Bases E r | R (spannedLattice b.1)}) : HistMeas i fun a => endedEx R (c a) :=
  fun r => .ite ((measurable_fst (hc.go i)).compl.inter (measurable_snd (hR r))) measurable_const measurable_const

variable {P : Measure Ω} {Y : Ω → Submodule ℤ E} {Q : Measure α} {c : ℝ × α → Strategy E} (h : Peeling P Y Q c)
include h

private theorem Peeling.two_le_top : 2 ≤ finrank ℝ (⊤ : Submodule ℝ E) := (finrank_top ℝ E).symm ▸ h.two_le

private theorem Peeling.valid_top (hv : 0 < v) (a : α) : (c (v, a)).Valid (finrank ℝ (⊤ : Submodule ℝ E)) :=
  (finrank_top ℝ E).symm ▸ h.valid v a hv

end

/-! ## The histories of the comparison process -/

/-- A step of the comparison process: a nonzero vector of the space `E_i`. -/
private structure RegularStep (W : Submodule ℝ E) (c : Strategy E) (h : Hist E) (x : E) : Prop where
  go : c.go h
  mem : x ∈ space W h
  ne_zero : x ≠ 0

/-- The histories that the comparison process produces almost surely. -/
private def Regular (W : Submodule ℝ E) (c : Strategy E) : Hist E → Prop := Hist.All fun h _ x => RegularStep W c h x

private theorem Regular.ne_zero {c : Strategy E} : ∀ {h : Hist E}, Regular W c h → ∀ p ∈ h, p.2 ≠ 0
  | [], _ => nofun
  | _ :: _, ⟨earlier, step⟩ => List.forall_mem_cons.2 ⟨step.ne_zero, ne_zero earlier⟩

variable [FiniteDimensional ℝ E] {μ : ∀ k, Measure (LatticeSpace k)}

/-! ## One step of a peeling -/

open Classical in
/-- The conditional expectation of `G` over the next step, given the history and the block. -/
@[expose] noncomputable def stepEx (c : Strategy E) (G : Hist E → Bool → Submodule ℤ E → E → ℝ≥0∞) (h : Hist E)
    (M : Submodule ℤ E) : ℝ≥0∞ :=
  if c.go h then gaussEx (side M (c.sign h)) (c.s h) (G h (c.sign h) (side M (c.sign h))) else 0

open Classical in
/-- `ψ` after a primitive vector is drawn from `Λ`. -/
@[expose] noncomputable def next (ψ : Hist E → Submodule ℤ E → ℝ≥0∞) (h : Hist E) (ς : Bool) (Λ : Submodule ℤ E)
    (x : E) : ℝ≥0∞ :=
  if IsPrim Λ x then ψ ((ς, x) :: h) (side (quotientLattice (span ℤ {x}) Λ) ς) else 0

open Classical in
/-- The conditional probability of the event `R`, given the history and the block. -/
private noncomputable def drawnEx (R : Submodule ℤ E → ℝ → E → Prop) (c : Strategy E) :
    Hist E → Submodule ℤ E → ℝ≥0∞ :=
  stepEx c fun h _ Λ x => if R Λ (c.s h) x then 1 else 0

section
variable {X : Submodule ℤ E} {c : Strategy E} {h : Hist E}

/-- A history that occurs is short, and its signs are those that the strategy chooses. -/
theorem of_mem_traj (hh : h ∈ (traj X c i).support) : h.length ≤ i ∧ h.All fun h ς _ => ς = c.sign h := by
  induction i generalizing h with
  | zero => exact (PMF.mem_support_pure_iff ..).1 hh ▸ ⟨le_rfl, trivial⟩
  | succ i ih =>
    rw [traj, markov_succ, PMF.mem_support_bind_iff] at hh
    obtain ⟨h', earlier, step⟩ := hh
    obtain ⟨short, signs⟩ := ih earlier
    unfold peelStep at step
    split_ifs at step
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 step
      exact ⟨Nat.succ_le_succ short, signs, rfl⟩
    · exact (PMF.mem_support_pure_iff ..).1 step ▸ ⟨short.trans i.le_succ, signs⟩

/-- The expectation of a function of the step `i + 1`, by conditioning on the first `i` steps. -/
private theorem tsum_traj_eq (pos : c.Pos) {f : Hist E → ℝ≥0∞} {G} (other : ∀ h, h.length ≠ i + 1 → f h = 0)
    (hG : ∀ h x, h.length = i → Defined X h → f ((c.sign h, x) :: h) = G h (c.sign h) (side (block X h) (c.sign h)) x) :
    ∑' h, traj X c (i + 1) h * f h = peelEx X c i (stepEx c G) := by
  rw [traj, markov_succ, PMF.tsum_bind_mul]
  refine tsum_congr fun h => ?_
  by_cases hh : h ∉ (traj X c i).support
  · rw [← traj, (PMF.apply_eq_zero_iff _ _).2 hh, zero_mul, zero_mul]
  have stay : f h = 0 := other h (Nat.lt_succ_of_le (of_mem_traj (not_not.1 hh)).1).ne
  refine congrArg _ ?_
  unfold peelStep
  split_ifs with step len len
  · rw [PMF.tsum_map_mul]
    simp [stepEx, gaussEx, pos h step.2 step.1.ne_zero, step.2, hG, len]
  · have late (p) : f (p :: h) = 0 := other _ fun e => len ⟨Nat.succ_injective e, step.1⟩
    simp only [PMF.tsum_map_mul, late, mul_zero, tsum_zero]
  · rw [PMF.tsum_pure_mul, stay, stepEx, ite_eq_right fun go => step ⟨len.2, go⟩]
  · rw [PMF.tsum_pure_mul, stay]

private theorem peelEx_zero (ψ) : peelEx X c 0 ψ = ψ [] X := (PMF.tsum_pure_mul ..).trans (ite_eq_left ⟨rfl, trivial⟩)

open Classical in
private theorem peelEx_succ (hX : IsDiscreteLattice X) (pos : c.Pos) (ψ) :
    peelEx X c (i + 1) ψ = peelEx X c i (stepEx c (next ψ)) := by
  refine tsum_traj_eq pos (fun h len => ite_eq_right fun both => len both.1) fun h x len defined => ?_
  generalize c.sign h = ς
  have prim_iff : ((ς, x) :: h).length = i + 1 ∧ Defined X ((ς, x) :: h) ↔ IsPrim (side (block X h) ς) x :=
    ⟨fun ⟨_, _, prim⟩ => prim, fun prim => ⟨congrArg (· + 1) len, defined, prim⟩⟩
  exact if_ctx_congr prim_iff (fun prim => congrArg _ (peelOff_eq_side (defined.block_spec hX).1 prim)) fun _ => rfl

private theorem peelEx_le {ψ} (bound : ∀ h, h.length = i → Defined X h → ψ h (block X h) ≤ C) :
    peelEx X c i ψ ≤ C := by
  calc peelEx X c i ψ ≤ ∑' h, traj X c i h * C := by
        refine ENNReal.tsum_le_tsum fun h => mul_le_mul_right ?_ _
        split_ifs with hh
        exacts [bound h hh.1 hh.2, zero_le]
    _ = C := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

open Classical in
private theorem drawn_eq {R} (pos : c.Pos) :
    (traj X c (i + 1)).toOuterMeasure {h | Drawn i R c X h} = peelEx X c i (drawnEx R c) := by
  rw [← tsum_mul_ite]
  refine tsum_traj_eq pos (fun h len => ite_eq_right ?_) fun h x len _ => if_congr ⟨?_, fun event => ?_⟩ rfl rfl
  · rintro ⟨_, _, _, rfl, rfl, -⟩
    exact len rfl
  · rintro ⟨_, _, _, ⟨⟩, -, event⟩
    exact event
  · exact ⟨_, x, h, rfl, len, event⟩

open Classical in
private theorem ended_eq {R : Submodule ℤ E → Prop} :
    (traj X c i).toOuterMeasure {h | Ended i R c X h} = peelEx X c i (endedEx R c) := by
  simp only [← tsum_mul_ite, peelEx, endedEx, Ended, ← ite_and, and_assoc]
  congr!

private theorem Regular.finrank_add : ∀ {h : Hist E}, Regular W c h → finrank ℝ (space W h) + h.length = finrank ℝ W
  | [], _ => rfl
  | (ς, x) :: h, ⟨earlier, step⟩ => by
    have drop : 1 + finrank ℝ (space W ((ς, x) :: h)) = finrank ℝ (space W h) := by
      rw [← finrank_add_inf_finrank_orthogonal ((span_singleton_le_iff_mem _ _).2 step.mem),
        finrank_span_singleton step.ne_zero, inf_comm]
      rfl
    rw [← finrank_add earlier, ← drop, List.length_cons]
    omega

private theorem Regular.three_le (hh : Regular W c h) (val : c.Valid (finrank ℝ W)) (go : c.go h) :
    3 ≤ finrank ℝ (space W h) := by
  have rank : h.length + 3 ≤ finrank ℝ W := val.rank h go
  rw [← hh.finrank_add] at rank
  omega

private theorem Regular.two_le (val : c.Valid (finrank ℝ W)) (hW : 2 ≤ finrank ℝ W) :
    ∀ {h : Hist E}, Regular W c h → 2 ≤ finrank ℝ (space W h)
  | [], _ => hW
  | p :: h, hh => by
    have rank : h.length + 3 ≤ finrank ℝ W := val.rank h hh.2.go
    rw [← finrank_add hh, List.length_cons] at rank
    omega

end

/-! ## Lemma 17.6: the events that are rare for every lattice -/

/-- If `λ₁(Λ^*) ≥ vol_r^(-1/r)/(2 nd(Λ))`, then `λ_r(Λ) ≤ r/λ₁(Λ^*) ≤ 2 √(2πe r) nd(Λ)`. -/
private theorem lam_le_of_le_dual {M : Submodule ℤ E} (hM : IsDiscreteLattice M) (rank : latticeRank M = r)
    (pos : 1 ≤ r) (long : 1 / 2 * (ballVol r ^ (r : ℝ)⁻¹)⁻¹ / normalizedDet M ≤ successiveMinimum (dual M) 1) :
    successiveMinimum M r ≤ 8.27 * √r * normalizedDet M := by
  have nd_pos := hM.nd_pos
  have vol_pos := ballVol_pos r
  have root : ballVol r ^ (r : ℝ)⁻¹ ≤ √(2 * π * exp 1 / r) :=
    (rpow_le_rpow vol_pos.le ((ballVol_le pos).trans_eq (rpow_half (by positivity) r)) (by positivity)).trans_eq
      (pow_rpow_inv_natCast (sqrt_nonneg _) (by omega))
  have constant : 2 * √(2 * π * exp 1) ≤ 8.27 := by interval
  calc successiveMinimum M r ≤ r / successiveMinimum (dual M) 1 :=
        (le_div_iff₀' (lt_of_lt_of_le (by positivity) long)).2 (rank ▸ (minkowski_transference hM (rank ▸ pos)).2.2)
    _ ≤ r / (1 / 2 * (√(2 * π * exp 1 / r))⁻¹ / normalizedDet M) := by gcongr; exact le_trans (by gcongr) long
    _ = 2 * √(2 * π * exp 1 * r) * normalizedDet M := by logs
    _ ≤ 8.27 * √r * normalizedDet M := by rw [sqrt_mul (by positivity), ← mul_assoc]; gcongr

variable [MeasurableSpace E]

section
variable {P : Measure Ω} {Y : Ω → Submodule ℤ E} {Q : Measure α} {c : ℝ × α → Strategy E}
  {R : Submodule ℤ E → ℝ → E → Prop} (h : Peeling P Y Q c)
include h

theorem Peeling.isLat (ω : Ω) : IsDiscreteLattice (Y ω) ∧ latticeRank (Y ω) = finrank ℝ E := by
  obtain ⟨_, ι, v, x, -, -, -, place_eq, -⟩ := h.haar
  obtain ⟨pos, eq⟩ := place_eq ω
  exact eq ▸ ⟨isLat_place ι pos _, rk_place ι pos _⟩

private theorem Peeling.valid_covol (ω : Ω) (a : α) : (c (covolume (Y ω), a)).Valid (finrank ℝ E) :=
  h.valid _ a (h.isLat ω).1.covol_pos

private theorem Peeling.drawn_eq : peelPr P Y Q c (i + 1) (Drawn i R) =
    ∫⁻ ω, ∫⁻ a, peelEx (Y ω) (c (covolume (Y ω), a)) i (drawnEx R (c (covolume (Y ω), a))) ∂Q ∂P :=
  lintegral_congr fun ω => lintegral_congr fun a => P03.drawn_eq (h.valid_covol ω a).pos

/-- A bound for the probability of an event that holds for every lattice. -/
private theorem Peeling.drawn_le_of_lat (hr : r + i = finrank ℝ E)
    (bound : ∀ Λ s, IsDiscreteLattice Λ → latticeRank Λ = r → 0 < s →
      (cosetLaw Λ s 0).toOuterMeasure {x | R Λ s x} ≤ C) :
    peelPr P Y Q c (i + 1) (Drawn i R) ≤ C := by
  have probP := h.probP
  have probQ := h.probQ
  have each (ω a) : peelEx (Y ω) (c (covolume (Y ω), a)) i (drawnEx R (c (covolume (Y ω), a))) ≤ C := by
    refine peelEx_le fun g len defined => ite_go_le fun go => ?_
    generalize (c (covolume (Y ω), a)).sign g = ς
    obtain ⟨isLat, rank, -⟩ := defined.block_spec (h.isLat ω).1
    have width_pos : 0 < (c (covolume (Y ω), a)).s g := (h.valid_covol ω a).pos g go defined.ne_zero
    rw [(h.isLat ω).2, len, ← hr, ← rk_side isLat ς] at rank
    exact (gaussEx_ite width_pos _).trans_le (bound _ _ (isLat_side isLat ς) (Nat.add_right_cancel rank) width_pos)
  calc _ ≤ ∫⁻ _, ∫⁻ _, C ∂Q ∂P := h.drawn_eq.trans_le (lintegral_mono fun ω => lintegral_mono (each ω))
    _ = C := by simp

omit h

/-- PAPER. P03 Lemma 17.6 (a), for the step `i + 1`, in rank `r`. -/
theorem Peeling.zero (h : Peeling P Y Q c) (hr : r + i = finrank ℝ E) :
    peelPr P Y Q c (i + 1) (Drawn i fun Λ s x => 8 * normalizedDet Λ ≤ s ∧ x = 0) ≤ 8⁻¹ ^ r := by
  refine h.drawn_le_of_lat hr fun Λ s hΛ rank hs => ?_
  by_cases wide : 8 * normalizedDet Λ ≤ s
  · have mass : (8 : ℝ) ^ r ≤ gaussianMass s (Λ : Set E) :=
      calc (8 : ℝ) ^ r ≤ (s / normalizedDet Λ) ^ r := by gcongr; rwa [le_div_iff₀ hΛ.nd_pos]
        _ = s ^ latticeRank Λ / covolume Λ := by rw [div_pow, ← rank, hΛ.nd_pow]
        _ ≤ _ := pow_div_covol_le_gaussianMass hΛ hs
    rw [← PMF.ofReal_pr, pr_cosetLaw hΛ hs, tsum_eq_single 0 fun y hy => by simp [hy], rhoCoset_zero,
      ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_pow (by norm_num), inv_pow]
    exact ENNReal.ofReal_le_ofReal (by simpa [wide] using inv_anti₀ (by positivity) mass)
  · simp [wide]

/-- PAPER. P03 Lemma 17.6 (c). -/
theorem Peeling.long (h : Peeling P Y Q c) (hr : r + i = finrank ℝ E) :
    peelPr P Y Q c (i + 1) (Drawn i fun _ s x => 0.99 * s * √r < ‖x‖) ≤ .ofReal (0.2 ^ r) := by
  refine h.drawn_le_of_lat hr fun Λ s hΛ rank hs => (PMF.ofReal_pr ..).ge.trans (ENNReal.ofReal_le_ofReal ?_)
  have tail : tailFn 0.99 ≤ 0.2 := by unfold tailFn; interval
  calc _ ≤ (cosetLaw Λ s 0).prob {x | 0.99 * √r * s ≤ ‖x‖} :=
        PMF.pr_mono _ fun x long => (mul_right_comm ..).trans_le (le_of_lt long)
    _ ≤ tailFn 0.99 ^ r := pr_cosetLaw_zero_norm_tail hΛ hs rank.le (inv_sqrt_two_pi_lt.le.trans (by norm_num))
    _ ≤ _ := pow_le_pow_left₀ (tailFn_nonneg (by norm_num)) tail _

end

variable [BorelSpace E]

/-- The lower tail of a chi-squared variable: `(0.26 e^0.74)^(r/2) ≤ 0.74^r`. -/
private theorem gaussianMeasure_short_le {s : ℝ} (hs : 0 < s) :
    gaussianMeasure E s {x | ‖x‖ ^ 2 ≤ 0.26 * s ^ 2 * finrank ℝ E / (2 * π)} ≤ .ofReal (0.74 ^ finrank ℝ E) := by
  have base : √((1 - 0.74) * exp 0.74) ≤ 0.74 := by interval
  have tail := gaussianMeasure_short_tail (F := E) hs (y := 0.74) (by norm_num) (by norm_num)
  rw [show (1 - 0.74) * finrank ℝ E * (s ^ 2 / (2 * π)) = 0.26 * s ^ 2 * finrank ℝ E / (2 * π) by ring] at tail
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (tail.trans (by gcongr))

/-! ## Measurability -/

section
variable {c : α → Strategy E} {ψ : α → Hist E → Submodule ℤ E → ℝ≥0∞}

theorem histMeas_stepEx (hc : StratMeas c) {G : α → Hist E → Bool → Submodule ℤ E → E → ℝ≥0∞}
    (hG : ∀ ς, PtMeas fun p : α × (Fin i → Bool × E) => G p.1 (List.ofFn p.2) ς) :
    HistMeas i fun a => stepEx (c a) (G a) := by
  intro r
  have fixed (ς) := latMeas_side (latMeas_gaussEx (hG ς) (hc.s i)) ς r
  exact .ite (measurable_fst (hc.go i)) (measurable_at_sign fixed ((hc.sign i).comp measurable_fst)) measurable_const

private theorem latMeas_cons (hψ : HistMeas (i + 1) ψ) (ς : Bool) :
    LatMeas fun (p : (α × (Fin i → Bool × E)) × E) M => ψ p.1.1 ((ς, p.2) :: List.ofFn p.1.2) (side M ς) := by
  have cons : Measurable fun p : (α × (Fin i → Bool × E)) × E =>
      (Fin.cons (ς, p.2) p.1.2 : Fin (i + 1) → Bool × E) := by
    refine measurable_pi_iff.2 (Fin.cases ?_ fun j => ?_)
    · simp only [Fin.cons_zero]
      fun_prop
    · simp only [Fin.cons_succ]
      fun_prop
  simp only [← List.ofFn_cons]
  exact latMeas_side (latMeas_comap hψ (measurable_fst.fst.prodMk cons)) ς

private theorem ptMeas_next (hψ : HistMeas (i + 1) ψ) (ς : Bool) :
    PtMeas fun p : α × (Fin i → Bool × E) => next (ψ p.1) (List.ofFn p.2) ς :=
  ptMeas_along (F := fun (p : α × (Fin i → Bool × E)) x M => ψ p.1 ((ς, x) :: List.ofFn p.2) (side M ς))
    (latMeas_cons hψ ς)

/-- The expectation over a peeling is a measurable function of the coins and the lattice. -/
theorem latMeas_peelEx (hc : StratMeas c) (pos : ∀ a, (c a).Pos) (hψ : HistMeas i ψ) :
    LatMeas fun a X => peelEx X (c a) i (ψ a) := by
  induction i generalizing ψ with
  | zero =>
    simp only [peelEx_zero]
    exact latMeas_comap hψ (g := fun a => (a, Fin.elim0)) (by fun_prop)
  | succ i ih =>
    intro r
    simp only [fun p : α × Bases E r => peelEx_succ (X := spannedLattice p.2.1) (i := i) (isLat_span p.2.2) (pos p.1)]
    exact ih (ψ := fun a => stepEx (c a) (next (ψ a))) (histMeas_stepEx hc (ptMeas_next hψ)) r

private theorem EvMeas.histMeas {R : Submodule ℤ E → ℝ → E → Prop} (hR : EvMeas R) (hc : StratMeas c) :
    HistMeas i fun a => drawnEx R (c a) := histMeas_stepEx hc fun _ => hR.ptMeas hc

end

theorem evMeas_zero : EvMeas fun (Λ : Submodule ℤ E) s x => 8 * normalizedDet Λ ≤ s ∧ x = 0 := fun _ _ =>
  (measurableSet_le ((measurable_nd.comp measurable_snd).const_mul _) measurable_fst).inter
    (measurableSet_eq_fun (by fun_prop) measurable_const)

theorem evMeas_prim : EvMeas fun (Λ : Submodule ℤ E) _ x => x ≠ 0 ∧ ¬IsPrim Λ x := fun _ z =>
  (measurableSet_eq_fun (by fun_prop) measurable_const).compl.inter (measurable_snd (measurableSet_isPrim z)).compl

theorem evMeas_long : EvMeas fun (_ : Submodule ℤ E) s x => 0.99 * s * √r < ‖x‖ := fun _ _ =>
  measurableSet_lt (by fun_prop) (by fun_prop)

theorem evMeas_short :
    EvMeas fun (Λ : Submodule ℤ E) s x => IsPrim Λ x ∧ ‖x‖ ^ 2 ≤ 0.26 * s ^ 2 * r / (2 * π) := by
  intro k z
  have short : MeasurableSet {p : ℝ × Bases E k | ‖latticePoint p.2.1 z‖ ^ 2 ≤ 0.26 * p.1 ^ 2 * r / (2 * π)} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  exact (measurable_snd (measurableSet_isPrim z)).inter short

theorem measurableSet_bal (k : ℕ) :
    MeasurableSet {b : Bases E k | 8.27 * √r * normalizedDet (spannedLattice b.1) <
      successiveMinimum (spannedLattice b.1) r} :=
  measurableSet_lt (measurable_nd.const_mul _) (Haar.measurable_lam r)

theorem evMeas_bal : EvMeas fun (Λ : Submodule ℤ E) _ _ => 8.27 * √r * normalizedDet Λ < successiveMinimum Λ r :=
  fun k _ =>
  measurable_snd (measurableSet_bal k)

/-! ## Lemma 17.5 -/

section
variable {c : Strategy E} {h : Hist E} {φ φ' : Hist E → ℝ≥0∞}

private theorem Regular.ae_cons (hh : Regular W c h) (val : c.Valid (finrank ℝ W)) (go : c.go h) (ς : Bool) :
    ∀ᵐ x : space W h ∂gaussianMeasure _ (c.s h), Regular W c ((ς, x) :: h) := by
  have nontrivial : Nontrivial (space W h) := nontrivial_of_finrank_pos (three_pos.trans_le (hh.three_le val go))
  refine (gaussianMeasure_absolutelyContinuous (val.pos h go hh.ne_zero)).ae_le ?_
  filter_upwards [volume.ae_ne 0] with x hx
  exact ⟨hh, go, x.2, fun zero => hx (Subtype.ext zero)⟩

private theorem cmpVec_mono (val : c.Valid (finrank ℝ W)) (le : ∀ h, h.length = i → Regular W c h → φ h ≤ φ' h) :
    cmpVec W c i φ ≤ cmpVec W c i φ' := by
  induction i generalizing φ φ' with
  | zero => exact le [] rfl trivial
  | succ i ih =>
    refine ih fun h len hh => ?_
    split_ifs with go
    · exact lintegral_mono_ae ((hh.ae_cons val go _).mono fun x hx => le _ (congrArg (· + 1) len) hx)
    · rfl

private theorem cmpVec_le (val : c.Valid (finrank ℝ W)) (bound : ∀ h, h.length = i → Regular W c h → φ h ≤ C) :
    cmpVec W c i φ ≤ C := by
  induction i generalizing φ with
  | zero => exact bound [] rfl trivial
  | succ i ih =>
    refine ih fun h len hh => ite_go_le fun go => ?_
    calc _ ≤ ∫⁻ _, C ∂gaussianMeasure (space W h) (c.s h) :=
          lintegral_mono_ae ((hh.ae_cons val go _).mono fun x hx => bound _ (congrArg (· + 1) len) hx)
      _ = C := by simp

/-- If `M` is Haar-random up to scaling, then so is `M^ς`. -/
private theorem mean_side (hμ : Family μ) (hW : 1 ≤ finrank ℝ W) (hv : 0 < v) {F : Submodule ℤ E → ℝ≥0∞}
    (hF : LatMeas fun _ : Unit => F) (ς : Bool) :
    mean μ W v (fun M => F (side M ς)) = mean μ W (bif ς then v else v⁻¹) F := by
  cases ς
  exacts [mean_dual hμ hW hv hF, rfl]

open Classical in
private theorem mean_stepEx_le (hμ : Family μ) (hW : 1 ≤ finrank ℝ W) (hv : 0 < v) {G}
    (hG : PtMeas fun _ : Unit => G h (c.sign h)) {B : ℝ≥0∞}
    (bound : c.go h → ∀ u, 0 < u → (bif c.sign h then v else v⁻¹) = u →
      mean μ W u (fun Λ => gaussEx Λ (c.s h) (G h (c.sign h) Λ)) ≤ B) :
    mean μ W v (stepEx c G h) ≤ if c.go h then B else 0 := by
  unfold stepEx
  split_ifs with go
  · refine (mean_side hμ hW hv (latMeas_gaussEx hG measurable_const) _).trans_le (bound go _ ?_ rfl)
    cases c.sign h
    exacts [inv_pos.2 hv, hv]
  · exact (mean_const hμ hW 0).le

/-- After the step with the sign `ς` and the vector `x`, the block has the determinant `v_(i+1)`. -/
private theorem mean_next_eq (hμ : Family μ) (val : c.Valid (finrank ℝ W)) (hW : 2 ≤ finrank ℝ W) (hv : 0 < v) {ς x}
    {ψ : Hist E → Submodule ℤ E → ℝ≥0∞} (hψ : HistMeas (h.length + 1) fun _ : Unit => ψ)
    (hx : Regular W c ((ς, x) :: h)) :
    mean μ (space W ((ς, x) :: h)) ((bif ς then vol v h else (vol v h)⁻¹) / ‖x‖) (fun M => ψ ((ς, x) :: h) (side M ς)) =
      mean μ (space W ((ς, x) :: h)) (vol v ((ς, x) :: h)) (ψ ((ς, x) :: h)) := by
  cases ς
  · obtain ⟨f, hf⟩ := exists_ofFn_eq (h := (false, x) :: h) rfl
    have latMeas : LatMeas fun _ : Unit => ψ ((false, x) :: h) :=
      hf ▸ latMeas_comap hψ (g := fun _ : Unit => ((), f)) measurable_const
    have det_pos : 0 < (vol v h)⁻¹ / ‖x‖ :=
      div_pos (inv_pos.2 (vol_pos hv (Regular.ne_zero hx.1))) (norm_pos_iff.2 hx.2.ne_zero)
    refine (mean_dual hμ (one_le_two.trans (hx.two_le val hW)) det_pos latMeas).trans ?_
    rw [inv_div, div_inv_eq_mul, mul_comm]
    rfl
  · rfl

/-- Lemma 17.5 for fixed coins. -/
theorem chain_le (hμ : Family μ) (hW : 2 ≤ finrank ℝ W) (hv : 0 < v) {c : Strategy E}
    (hc : StratMeas fun _ : Unit => c) (val : c.Valid (finrank ℝ W)) {ψ : Hist E → Submodule ℤ E → ℝ≥0∞}
    (hψ : HistMeas i fun _ : Unit => ψ) : mean μ W v (fun X => peelEx X c i ψ) ≤ cmpEx μ W v c i ψ := by
  induction i generalizing ψ with
  | zero =>
    simp only [peelEx_zero]
    rfl
  | succ i ih =>
    calc mean μ W v (fun X => peelEx X c (i + 1) ψ) ≤ mean μ W v fun X => peelEx X c i (stepEx c (next ψ)) :=
          mean_mono hv (one_le_two.trans hW) fun M hM _ _ => (peelEx_succ hM val.pos ψ).le
      _ ≤ cmpEx μ W v c i (stepEx c (next ψ)) := ih (histMeas_stepEx hc (ptMeas_next hψ))
      _ ≤ cmpEx μ W v c (i + 1) ψ := cmpVec_mono val fun h len hh => ?_
    obtain ⟨f, rfl⟩ := exists_ofFn_eq len
    refine mean_stepEx_le hμ (one_le_two.trans (hh.two_le val hW)) (vol_pos hv hh.ne_zero)
      ((ptMeas_next hψ _).comap (g := fun _ => ((), f)) measurable_const) ?_
    generalize c.sign (List.ofFn f) = ς
    rintro go _ det_pos rfl
    have width_pos : 0 < c.s (List.ofFn f) := val.pos _ go hh.ne_zero
    have latMeas : LatMeas fun x M => ψ ((ς, x) :: List.ofFn f) (side M ς) :=
      latMeas_comap (latMeas_cons hψ ς) (g := fun x => (((), f), x)) (by fun_prop)
    simp only [gaussEx, ite_eq_left width_pos]
    refine (gaussVector_le hμ (hh.three_le val go) det_pos width_pos latMeas).trans (lintegral_mono_ae ?_)
    exact (hh.ae_cons val go ς).mono fun x hx => (mean_next_eq hμ val hW hv (len.symm ▸ hψ) hx).le

end

/-- PAPER. P03 Lemma 17.5; the coins have the distribution `Q`. -/
theorem lintegral_chain_le (hμ : Family μ) (hW : 2 ≤ finrank ℝ W) (hv : 0 < v) (Q : Measure α)
    [IsProbabilityMeasure Q] {c : α → Strategy E} (hc : StratMeas c) (val : ∀ a, (c a).Valid (finrank ℝ W))
    {ψ : α → Hist E → Submodule ℤ E → ℝ≥0∞} (hψ : HistMeas i ψ) :
    mean μ W v (fun X => ∫⁻ a, peelEx X (c a) i (ψ a) ∂Q) ≤ ∫⁻ a, cmpEx μ W v (c a) i (ψ a) ∂Q := by
  have prob := (hμ _ (one_le_two.trans hW)).isProbability
  have meas : Measurable fun p : LatticeSpace (finrank ℝ W) × α => peelEx (place (frame W) v p.1) (c p.2) i (ψ p.2) :=
    latMeas_place (latMeas_peelEx hc (fun a => (val a).pos) hψ) (frame W) measurable_snd measurable_const
      (fun _ => hv) measurable_fst
  refine (lintegral_lintegral_swap meas.aemeasurable).trans_le (lintegral_mono fun a => ?_)
  exact chain_le hμ hW hv (hc.comap (g := fun _ => a) measurable_const) (val a)
    (latMeas_comap hψ (g := fun p : Unit × _ => (a, p.2)) (by fun_prop))

/-! ## Lemma 17.6: the events that depend on the distribution of the lattice -/

/-- Lemma 17.6 (e) for a Haar-random lattice: by Siegel's mean value theorem, `λ₁(Λ^*) ≥ vol_r^(-1/r)/(2
nd(Λ))` except with probability at most `2^(-r)`. -/
private theorem mean_bal_le (hμ : Family μ) (hW : finrank ℝ W = r) (hr : 2 ≤ r) (hv : 0 < v) :
    mean μ W v (fun Λ => if 8.27 * √r * normalizedDet Λ < successiveMinimum Λ r then 1 else 0) ≤ 2⁻¹ ^ r := by
  subst hW
  have vol_pos := ballVol_pos (finrank ℝ W)
  let t := 1 / 2 * (ballVol (finrank ℝ W) ^ (finrank ℝ W : ℝ)⁻¹)⁻¹ / v ^ (finrank ℝ W : ℝ)⁻¹
  have latMeas : LatMeas fun (_ : Unit) (M : Submodule ℤ E) => if successiveMinimum M 1 < t then (1 : ℝ≥0∞) else 0 :=
    fun k =>
    .ite (measurableSet_lt ((Haar.measurable_lam 1).comp measurable_snd) measurable_const) measurable_const
      measurable_const
  have siegel : 1 / 2 * ballVol (finrank ℝ W) * t ^ finrank ℝ W / v⁻¹ = 1 / 2 * 2⁻¹ ^ finrank ℝ W := by
    simp only [t, div_pow, mul_pow, inv_pow, one_pow, rpow_inv_natCast_pow hv.le (by omega : finrank ℝ W ≠ 0),
      rpow_inv_natCast_pow vol_pos.le (by omega : finrank ℝ W ≠ 0)]
    field_simp
  have volume := siegel.trans_le (mul_le_of_le_one_left (by positivity) (by norm_num))
  calc _ ≤ mean μ W v fun M => if successiveMinimum (dual M) 1 < t then 1 else 0 := by
        refine mean_mono hv (by omega) fun M hM space det => ?_
        have rank : latticeRank M = finrank ℝ W := by rw [hM.rk_eq_finrank_linearSpan, space]
        by_cases large : 8.27 * √(finrank ℝ W) * normalizedDet M < successiveMinimum M (finrank ℝ W)
        · have short : successiveMinimum (dual M) 1 < t := not_le.1 fun long =>
            large.not_ge (lam_le_of_le_dual hM rank (by omega) (by rwa [normalizedDet, det, rank]))
          rw [ite_eq_left large, ite_eq_left short]
        · simp [large]
    _ = mean μ W v⁻¹ fun M => if successiveMinimum M 1 < t then 1 else 0 := mean_dual hμ (by omega) hv latMeas
    _ ≤ _ := (mean_short_le hμ hr (inv_pos.2 hv) (by positivity)).trans
        ((ENNReal.ofReal_le_ofReal volume).trans_eq (ofReal_inv_two_pow _))

variable {P : Measure Ω} {Y : Ω → Submodule ℤ E} {Q : Measure α} {c : ℝ × α → Strategy E}
  {R : Submodule ℤ E → ℝ → E → Prop} {ψ : ℝ × α → Hist E → Submodule ℤ E → ℝ≥0∞} (h : Peeling P Y Q c)
include h

private theorem Peeling.latMeas (hψ : HistMeas i ψ) :
    LatMeas fun (_ : Unit) X => ∫⁻ a, peelEx X (c (covolume X, a)) i (ψ (covolume X, a)) ∂Q := by
  intro r
  have probQ := h.probQ
  have forget : Measurable fun p : {v : ℝ // 0 < v} × α => (p.1.1, p.2) := by fun_prop
  have positive : LatMeas fun (p : {v : ℝ // 0 < v} × α) X => peelEx X (c (p.1.1, p.2)) i (ψ (p.1.1, p.2)) :=
    latMeas_peelEx (h.meas.comap forget) (fun p => (h.valid _ _ p.1.2).pos)
      (latMeas_comap hψ (forget.prodMap measurable_id))
  have point : Measurable fun p : (Unit × Bases E r) × α =>
      ((⟨covolume (spannedLattice p.1.2.1), (isLat_span p.1.2.2).covol_pos⟩, p.2) : {v : ℝ // 0 < v} × α) :=
    .prodMk (measurable_covol.comp measurable_fst.snd).subtype_mk measurable_snd
  exact Measurable.lintegral_prod_right' (positive.comp point (by fun_prop) fun p => p.1.2.2)

/-- The probability of an event of one step is a random variable. -/
theorem Peeling.measurable_drawn (hR : EvMeas R) : Measurable fun ω =>
    ∫⁻ a, (traj (Y ω) (c (covolume (Y ω), a)) (i + 1)).toOuterMeasure {g | Drawn i R (c (covolume (Y ω), a)) (Y ω) g}
    ∂Q := by
  simp only [fun ω a => P03.drawn_eq (X := Y ω) (i := i) (R := R) (h.valid_covol ω a).pos]
  exact measurable_of_upToScaling h.haar (h.latMeas (hR.histMeas h.meas))

theorem Peeling.measurable_ended {R : Submodule ℤ E → Prop}
    (hR : ∀ r, MeasurableSet {b : Bases E r | R (spannedLattice b.1)}) :
    Measurable fun ω =>
      ∫⁻ a, (traj (Y ω) (c (covolume (Y ω), a)) i).toOuterMeasure {g | Ended i R (c (covolume (Y ω), a)) (Y ω) g}
      ∂Q := by
  simp only [ended_eq]
  exact measurable_of_upToScaling h.haar (h.latMeas (histMeas_endedEx h.meas hR))

/-- We condition on `det M₀`, so that Lemma 17.5 applies. -/
private theorem Peeling.lintegral_le (hμ : Family μ) (hψ : HistMeas i ψ)
    (bound : ∀ v a, 0 < v → cmpEx μ ⊤ v (c (v, a)) i (ψ (v, a)) ≤ C) :
    ∫⁻ ω, ∫⁻ a, peelEx (Y ω) (c (covolume (Y ω), a)) i (ψ (covolume (Y ω), a)) ∂Q ∂P ≤ C := by
  have probP := h.probP
  have probQ := h.probQ
  refine h.haar.lintegral_le hμ (one_le_two.trans h.two_le) (h.latMeas hψ) fun v hv => ?_
  calc _ ≤ mean μ ⊤ v fun X => ∫⁻ a, peelEx X (c (v, a)) i (ψ (v, a)) ∂Q :=
        mean_mono hv (one_le_two.trans h.two_le_top) fun M _ _ det => by rw [det]
    _ ≤ ∫⁻ a, cmpEx μ ⊤ v (c (v, a)) i (ψ (v, a)) ∂Q :=
        lintegral_chain_le hμ h.two_le_top hv Q (h.meas.comap measurable_prodMk_left) (h.valid_top hv)
          (latMeas_comap hψ (measurable_prodMk_left.prodMap measurable_id))
    _ ≤ ∫⁻ _, C ∂Q := lintegral_mono fun a => bound v a hv
    _ = C := by simp

variable (hμ : Family μ) (hr : r + i = finrank ℝ E)
include hμ hr

/-- A bound for the conditional expectation that holds for all Haar-random blocks. -/
private theorem Peeling.le_of_mean (hψ : HistMeas i ψ)
    (bound : ∀ p g (W : Submodule ℝ E) v, 0 < p.1 → g.length = i → (∀ q ∈ g, q.2 ≠ 0) → finrank ℝ W = r → 2 ≤ r →
      0 < v → mean μ W v (ψ p g) ≤ C) :
    ∫⁻ ω, ∫⁻ a, peelEx (Y ω) (c (covolume (Y ω), a)) i (ψ (covolume (Y ω), a)) ∂Q ∂P ≤ C := by
  refine h.lintegral_le hμ hψ fun v a hv => cmpVec_le (h.valid_top hv a) fun g len regular => ?_
  have rank : finrank ℝ (space ⊤ g) = r :=
    Nat.add_right_cancel ((len ▸ regular.finrank_add).trans ((finrank_top ℝ E).trans hr.symm))
  exact bound _ g _ _ hv len regular.ne_zero rank (rank ▸ regular.two_le (h.valid_top hv a) h.two_le_top)
    (vol_pos hv regular.ne_zero)

private theorem Peeling.drawn_le_of_mean (hR : EvMeas R)
    (bound : ∀ (W : Submodule ℝ E) v s, finrank ℝ W = r → 3 ≤ r → 0 < v → 0 < s →
      mean μ W v (fun Λ => (cosetLaw Λ s 0).toOuterMeasure {x | R Λ s x}) ≤ C) :
    peelPr P Y Q c (i + 1) (Drawn i R) ≤ C := by
  refine h.drawn_eq.trans_le (h.le_of_mean hμ hr (hR.histMeas h.meas) fun p g W v hp len ne_zero rank two_le hv => ?_)
  have val : (c p).Valid (finrank ℝ E) := h.valid p.1 p.2 hp
  obtain ⟨f, rfl⟩ := exists_ofFn_eq len
  have ptMeas := (hR.ptMeas h.meas).comap (g := fun _ : Unit => (p, f)) measurable_const
  refine (mean_stepEx_le hμ (by omega) hv ptMeas (B := C) fun go u det_pos _ => ?_).trans (ite_go_le fun _ => le_rfl)
  have width_pos : 0 < (c p).s (List.ofFn f) := val.pos _ go ne_zero
  have steps : (List.ofFn f).length + 3 ≤ finrank ℝ E := val.rank _ go
  simp only [gaussEx_ite width_pos]
  exact bound W _ _ rank (by omega) det_pos width_pos

omit h hμ hr

/-- PAPER. P03 Lemma 17.6 (b). -/
theorem Peeling.prim (h : Peeling P Y Q c) (hr : r + i = finrank ℝ E) :
    peelPr P Y Q c (i + 1) (Drawn i fun Λ _ x => x ≠ 0 ∧ ¬IsPrim Λ x) ≤ 2⁻¹ ^ (r - 1) :=
  have ⟨_, hμ⟩ := exists_family
  h.drawn_le_of_mean hμ hr evMeas_prim fun _ _ _ rank three_le hv hs =>
    rank ▸ gaussVector_prim hμ (rank ▸ three_le) hv hs

/-- PAPER. P03 Lemma 17.6 (d). -/
theorem Peeling.short (h : Peeling P Y Q c) (hr : r + i = finrank ℝ E) :
    peelPr P Y Q c (i + 1) (Drawn i fun Λ s x => IsPrim Λ x ∧ ‖x‖ ^ 2 ≤ 0.26 * s ^ 2 * r / (2 * π)) ≤
      .ofReal (0.74 ^ r) := by
  obtain ⟨μ, hμ⟩ := exists_family
  let short (p : ℝ × α) : Hist E → Submodule ℤ E → ℝ≥0∞
    | [], _ => 0
    | q :: g, _ => if ‖q.2‖ ^ 2 ≤ 0.26 * (c p).s g ^ 2 * r / (2 * π) then 1 else 0
  have histMeas : HistMeas (i + 1) short := by
    intro k
    have last_width : Measurable fun p : ((ℝ × α) × (Fin (i + 1) → Bool × E)) × Bases E k =>
        (c p.1.1).s (List.ofFn fun j => p.1.2 j.succ) :=
      (h.meas.s i).comp (f := fun p : ((ℝ × α) × (Fin (i + 1) → Bool × E)) × Bases E k =>
        (p.1.1, fun j : Fin i => p.1.2 j.succ)) (by fun_prop)
    simp only [List.ofFn_succ, short]
    exact .ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const measurable_const
  refine (h.drawn_eq.trans (lintegral_congr fun ω => lintegral_congr fun a => ?_)).trans_le
    (h.lintegral_le hμ histMeas fun v a hv => ?_)
  · rw [peelEx_succ (h.isLat ω).1 (h.valid_covol ω a).pos]
    refine congrArg (fun G => peelEx _ _ i (stepEx _ G)) ?_
    ext g ς Λ x
    by_cases prim : IsPrim Λ x <;> simp [next, short, prim]
  · have val := h.valid_top hv a
    refine cmpVec_le (i := i) val fun g len regular => ite_go_le fun go => ?_
    obtain rfl : finrank ℝ (space ⊤ g) = r :=
      Nat.add_right_cancel ((len ▸ regular.finrank_add).trans ((finrank_top ℝ E).trans hr.symm))
    refine le_trans ?_ (gaussianMeasure_short_le (val.pos g go regular.ne_zero))
    rw [← lintegral_indicator_one (measurableSet_le (by fun_prop) measurable_const)]
    refine lintegral_mono_ae ((regular.ae_cons val go ((c (v, a)).sign g)).mono fun x hx => ?_)
    exact (mean_const hμ (one_le_two.trans (hx.two_le val h.two_le_top)) _).le

/-- PAPER. P03 Lemma 17.6 (e). -/
theorem Peeling.bal (h : Peeling P Y Q c) (hr : r + i = finrank ℝ E) :
    peelPr P Y Q c (i + 1) (Drawn i fun Λ _ _ => 8.27 * √r * normalizedDet Λ < successiveMinimum Λ r) ≤ 2⁻¹ ^ r := by
  obtain ⟨μ, hμ⟩ := exists_family
  refine h.drawn_le_of_mean hμ hr evMeas_bal fun W v s rank three_le hv _ =>
    (lintegral_mono fun x => ?_).trans (mean_bal_le hμ rank (by omega) hv)
  simp only [← tsum_mul_ite, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, le_refl]

/-- PAPER. P03 Lemma 17.6, last sentence. -/
theorem Peeling.bal_last (h : Peeling P Y Q c) (hr : r + i = finrank ℝ E) :
    peelPr P Y Q c i (Ended i fun Λ => 8.27 * √r * normalizedDet Λ < successiveMinimum Λ r) ≤ 2⁻¹ ^ r := by
  obtain ⟨μ, hμ⟩ := exists_family
  simp only [peelPr, ended_eq]
  refine h.le_of_mean hμ hr (histMeas_endedEx h.meas measurableSet_bal) fun p g W v _ _ _ rank two_le hv =>
    (lintegral_mono fun x => ?_).trans (mean_bal_le hμ rank two_le hv)
  simp only [endedEx]
  split_ifs <;> simp_all

end QL.P03
