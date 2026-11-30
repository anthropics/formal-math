/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Peel.Rare
public import QL.Algo.Lattice.Rat.Sizes
import QL.Num.Logs.Basic
import QL.Lattice.Reduce.Reduced

/-! # Paper 3, Appendix B.3, «Sizes»: the vectors that Peel draws have polynomial size -/

public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)
open P02 Euclid Real Submodule
open scoped Pointwise

/-! ## Determinants of blocks -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Submodule ℤ E}

/-- The sum of `lg ‖x‖` over the vectors that were drawn with the sign `ς`. -/
private noncomputable def lgNorms (ς : Bool) : Hist E → ℝ
  | [] => 0
  | p :: h => lgNorms ς h + if p.1 = ς then logb 2 ‖p.2‖ else 0

/-- The number `μ`. -/
private noncomputable def mu (h : Hist E) : ℝ := (h.map fun p => max (logb 2 ‖p.2‖) 0).sum

section
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem mu_nonneg (h : Hist E) : 0 ≤ mu h :=
  List.sum_nonneg (List.forall_mem_map.2 fun _ _ => le_max_right ..)

private theorem lgNorms_le_mu (ς) : ∀ h : Hist E, lgNorms ς h ≤ mu h
  | [] => le_rfl
  | p :: h => by
    rw [lgNorms, mu, List.map_cons, List.sum_cons, add_comm]
    refine add_le_add ?_ (lgNorms_le_mu ς h)
    split
    exacts [le_max_left .., le_max_right ..]

private theorem lgNorms_turn : ∀ h : Hist E, lgNorms true (h.turn false) = lgNorms false h
  | [] => rfl
  | p :: h => by
    rw [Hist.turn, List.map_cons, lgNorms, lgNorms, ← lgNorms_turn h]
    simp [Hist.turn]

end

/-- P03 Appendix B.3: `det M = det X ∏ ‖y‖ / ∏ ‖x‖`. -/
private theorem logb_covol_block (hX : IsDiscreteLattice X) : ∀ {h}, Defined X h →
    logb 2 (covolume (block X h)) = logb 2 (covolume X) - lgNorms true h + lgNorms false h
  | [], _ => by simp [block, lgNorms]
  | (ς, x) :: h, hh => by
    have ih := logb_covol_block hX hh.1
    obtain ⟨isLat, -, -, det⟩ := Defined.block_spec hX hh.1
    have det_ne : covolume (block X h) ≠ 0 := isLat.covol_pos.ne'
    have norm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hh.2.1
    obtain ⟨-, -, -, det'⟩ := hh.block_spec hX
    rw [det', vol, ← det]
    cases ς <;> simp [lgNorms, logb_mul, logb_div, det_ne, norm_ne, ih] <;> ring

/-- The product of the norms of the vectors of step 1 and of the primal steps is the determinant of `X₁`. -/
private theorem logb_covol_lower (hX : IsDiscreteLattice X) :
    ∀ {h}, Defined X h → logb 2 (covolume (blockBot X h)) = lgNorms true h
  | [], _ => by simp [blockBot, lgNorms, covol_bot]
  | (false, _) :: h, hh => by simpa [blockBot, lgNorms] using logb_covol_lower hX hh.1
  | (true, x) :: h, ⟨hh, hx⟩ => by
    obtain ⟨sat, block_eq⟩ := Defined.chain hh
    replace hx : IsPrim (quotientLattice (blockBot X h) (blockTop X h)) x := block_eq ▸ hx
    have isLat : IsDiscreteLattice (blockTop X h) := hX.mono (isSat_blockTop X h).le
    have det : covolume (blockBot X ((true, x) :: h)) = covolume (blockBot X h) * ‖x‖ :=
      (sat.covol_preim isLat hx.2.le).trans (by rw [covol_span_singleton hx.1])
    rw [det, logb_mul (isLat.mono sat.le).covol_pos.ne' (norm_ne_zero_iff.2 hx.1), logb_covol_lower hX hh]
    simp [lgNorms]

private theorem abs_logb_nd {M : Submodule ℤ E} (hM : IsDiscreteLattice M) :
    |logb 2 (normalizedDet M)| = |logb 2 (covolume M)| / latticeRank M := by
  rw [normalizedDet, logb_rpow_eq_mul_logb_of_pos hM.covol_pos, abs_mul, abs_inv, Nat.abs_cast, inv_mul_eq_div]

/-! ## The norms of the vectors -/

variable {n y : ℕ} {K : Type} {ρ : Rules (QVec n) K} {P : PeelPar n} {Θ B : List (QVec n)} {h : Hist (QVec n)}
  {t ε η : ℝ}

/-- P03 Appendix B.3: `det(M)² ≥ D₂^(-n)` for a sublattice `M`, where the denominator `D₂` of the inner products is the
square of a common denominator of the entries of `Θ`. -/
private theorem le_logb_covol (ht : Ht y (rowsOf Θ)) (hΘ : Indep Θ) {M} (le : M ≤ latL Θ) :
    -(n * y : ℝ) ≤ logb 2 (covolume M) := by
  obtain ⟨D₂, pos, D_le, int⟩ := Ht.one.exists_den_pair ht
  rw [zero_add] at D_le
  have hM : IsDiscreteLattice M := hΘ.isLat.mono le
  have lower := hM.inv_pow_le_covol_sq (D := D₂) (mod_cast pos) fun x hx x' hx' => by
    obtain ⟨⟨u, hu, rfl⟩, u', hu', rfl⟩ := And.intro (exists_of_mem_latL (le hx)) (exists_of_mem_latL (le hx'))
    obtain ⟨z, hz⟩ := int u (range_rowsOf Θ ▸ hu) u' (range_rowsOf Θ ▸ hu')
    exact ⟨z, by rw [inner_toSpace]; exact_mod_cast (by simpa [Matrix.bilin_apply] using hz : D₂ * (u ⬝ᵥ u') = z)⟩
  have rank : latticeRank M ≤ n := (hΘ.isLat.rk_mono le).trans (hΘ.rk_latL.trans_le hΘ.length_le)
  have power : (D₂ : ℝ) ^ latticeRank M ≤ 2 ^ (2 * (n * y)) := by logs
  have det : (2 ^ (2 * (n * y)) : ℝ)⁻¹ ≤ covolume M ^ 2 := le_trans (by logs) lower
  logs [hM.covol_pos]

/-- P03 Appendix B.3: `∏_(r ≤ n) (1 + 1/r) = n + 1`. -/
theorem prod_one_add_one_div (n : ℕ) : ∏ r ∈ Finset.Ioc 0 n, (1 + 1 / r : ℝ) = n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Ioc_succ_top n.zero_le, ih, Nat.cast_succ]
    field_simp

/-- The norm of every sampled vector is at most `2^(y/2)` times the width at which it is drawn. -/
@[expose] def PeelTame (y : ℕ) (P : PeelPar n) (d : Desk (Vec (Fin n)) (QVec n) K) : Hist (QVec n) → Prop :=
  Hist.All fun h ς v => ‖h.drawn toSpace ς v‖ ^ 2 ≤ 2 ^ y * d.val (d.widthAt P h ς)

/-- `y` bounds `w`, `t₊` and the size of `Θ`. -/
structure SizeBound (y : ℕ) (P : PeelPar n) (t : ℝ) (Θ : List (QVec n)) : Prop where
  ht : Ht y (rowsOf Θ)
  ht' : Ht y (rowsOf (dualL Θ))
  det : |logb 2 (covolume (latL Θ))| ≤ y
  w : P.w ≤ y
  t : t ≤ y

variable (hΘ : Indep Θ) (len : Θ.length = n) (hρ : (Desk.rat ρ Θ B).Near P t ε η (latL Θ)) (hy : SizeBound y P t Θ)

section
include hΘ len hy

/-- `|lg nd(M^ς)| ≤ μ/r + (n + 1) y` for a block `M` of rank `r`. -/
private theorem abs_logb_nd_side (hh : Defined (latL Θ) (histR h)) (lt : h.length < n) (ς) :
    |logb 2 (normalizedDet (side (block (latL Θ) (histR h)) ς))| ≤ mu (histR h) / (n - h.length : ℕ) + (n + 1) * y := by
  have rank : (1 : ℝ) ≤ (n - h.length : ℕ) := Nat.one_le_cast.2 (by omega)
  have hM : IsDiscreteLattice (block (latL Θ) (histR h)) := (hh.block_spec hΘ.isLat).1
  have primal : -(n * y : ℝ) ≤ lgNorms true (histR h) :=
    logb_covol_lower hΘ.isLat hh ▸ le_logb_covol hy.ht hΘ hh.block_eq_along.1.le
  have dual : -(n * y : ℝ) ≤ lgNorms false (histR h) := by
    obtain ⟨defined, -⟩ := hh.turn hΘ.isLat false
    rw [← lgNorms_turn, ← logb_covol_lower hΘ.isLat.isLat_dual defined]
    exact le_logb_covol hy.ht' hΘ.latL_dualL.1 (defined.block_eq_along.1.le.trans hΘ.latL_dualL.2.ge)
  have det : |logb 2 (covolume (block (latL Θ) (histR h)))| ≤ mu (histR h) + (n + 1) * y := by
    rw [logb_covol_block hΘ.isLat hh, abs_le]
    constructor <;> linarith [abs_le.1 hy.det, lgNorms_le_mu true (histR h), lgNorms_le_mu false (histR h)]
  have det_side : |logb 2 (covolume (side (block (latL Θ) (histR h)) ς))| ≤ mu (histR h) + (n + 1) * y := by
    rw [covol_side hM]
    cases ς <;> simpa [logb_inv] using det
  rw [abs_logb_nd (isLat_side hM ς), hh.rk_side hΘ.isLat (hΘ.rk_latL.trans len), Hist.length_vectors]
  grw [det_side, add_div, div_le_self (a := ((n + 1) * y : ℝ)) (by positivity) rank]

include hρ

/-- Drawing a vector in rank `r` replaces `μ` by at most `(1 + 1/r) μ` plus a polynomial. -/
private theorem logb_norm_le {ς} {x : Vec (Fin n)} (hh : Held toSpace (latL Θ) h) (ne : x ≠ 0) (lt : h.length < n)
    {s : ℝ} (hs : s = ρ.val ((Desk.rat ρ Θ B).widthAt P h ς)) (le : ‖x‖ ^ 2 ≤ 2 ^ y * s) :
    max (logb 2 ‖x‖) 0 ≤ mu (histR h) / (n - h.length : ℕ) + (n + 3) * y := by
  have rank : (1 : ℝ) ≤ (n - h.length : ℕ) := Nat.one_le_cast.2 (by omega)
  have mu_div : 0 ≤ mu (histR h) / (n - h.length : ℕ) := div_nonneg (mu_nonneg _) (zero_le_one.trans rank)
  refine max_le ?_ (by positivity)
  have of_width {a ν : ℝ} (hν : 0 < ν) (width : s ≤ (2 ^ a * ν / √(n - h.length : ℕ)) ^ 2) :
      logb 2 ‖x‖ ≤ y + (a + logb 2 ν) := by
    logs [norm_pos_iff.2 ne, le.trans (mul_le_mul_of_nonneg_left width (by positivity))]
  have defined : Defined (latL Θ) (histR h) := hh.defined
  have width : s ≤ (P.strategy t 0 (covolume (latL Θ))).s (histR h) ς ^ 2 := hs ▸ (hρ.width h ς hh lt).2
  rw [strategy_s hΘ.isLat (hΘ.rk_latL.trans len) defined, Hist.length_vectors] at width
  split_ifs at width
  · have top : |logb 2 (normalizedDet (latL Θ))| ≤ 0 / _ + (n + 1) * y :=
      abs_logb_nd_side hΘ len hy (h := []) trivial (Nat.zero_lt_of_lt lt) true
    rw [zero_div, zero_add] at top
    linarith [of_width hΘ.isLat.nd_pos width, (le_abs_self _).trans top, hy.t]
  · have isLat := isLat_side (defined.block_spec hΘ.isLat).1 ς
    linarith [of_width isLat.nd_pos width, (le_abs_self _).trans (abs_logb_nd_side hΘ len hy defined lt ς), hy.w]

/-- Each rank occurs at most once. -/
private theorem mu_le_prod : ∀ {h : Hist (QVec n)}, Held toSpace (latL Θ) h → h.length ≤ n →
    PeelTame y P (.rat ρ Θ B) h →
      mu (histR h) ≤ h.length * ((n + 3) * y) * ∏ r ∈ Finset.Ioc (n - h.length) n, (1 + 1 / r : ℝ)
  | [], _, _, _ => by simp [mu, Hist.vectors]
  | p :: h, hh, le, tame => by
    have ih := mu_le_prod hh.1 (Nat.le_of_succ_le le) tame.1
    have step := logb_norm_le hΘ len hρ hy hh.1 hh.2.2.1 le rfl tame.2
    rw [List.length_cons] at le
    have split : ∏ r ∈ Finset.Ioc (n - (h.length + 1)) n, (1 + 1 / r : ℝ) =
        (1 + 1 / (n - h.length : ℕ)) * ∏ r ∈ Finset.Ioc (n - h.length) n, (1 + 1 / r : ℝ) := by
      rw [← Finset.insert_Ioc_add_one_left_eq_Ioc (show n - (h.length + 1) < n by omega),
        show n - (h.length + 1) + 1 = n - h.length by omega, Finset.prod_insert (by simp)]
    have one_le : 1 ≤ ∏ r ∈ Finset.Ioc (n - (h.length + 1)) n, (1 + 1 / r : ℝ) :=
      Finset.one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by positivity)
    rw [List.length_cons, show mu (histR (p :: h)) = max _ _ + mu (histR h) from rfl, Nat.cast_succ, add_one_mul,
      add_mul]
    calc _ ≤ (1 + 1 / (n - h.length : ℕ)) * mu (histR h) + (n + 3) * y * 1 := by
          rw [add_mul, one_div_mul_eq_div]
          linarith
      _ ≤ (1 + 1 / (n - h.length : ℕ)) * (h.length * ((n + 3) * y) *
          ∏ r ∈ Finset.Ioc (n - h.length) n, (1 + 1 / r : ℝ)) +
            (n + 3) * y * ∏ r ∈ Finset.Ioc (n - (h.length + 1)) n, (1 + 1 / r : ℝ) := by gcongr
      _ = _ := by rw [split]; ring

/-- The number `μ` is at most a polynomial on every run. -/
private theorem mu_le (hh : Held toSpace (latL Θ) h) (le : h.length ≤ n) (tame : PeelTame y P (.rat ρ Θ B) h) :
    mu (histR h) ≤ n * ((n + 3) * y) * (n + 1) := by
  rw [← prod_one_add_one_div]
  refine (mu_le_prod hΘ len hρ hy hh le tame).trans ?_
  gcongr
  · exact fun _ _ _ => le_add_of_nonneg_right (by positivity)
  · exact Nat.zero_le _

private theorem norm_le (hh : Held toSpace (latL Θ) h) (le : h.length ≤ n) (tame : PeelTame y P (.rat ρ Θ B) h) {p}
    (hp : p ∈ histR h) : ‖p.2‖ ≤ 2 ^ (n * ((n + 1) * ((n + 3) * y))) := by
  have term : max (logb 2 ‖p.2‖) 0 ≤ mu (histR h) :=
    List.single_le_sum (List.forall_mem_map.2 fun _ _ => le_max_right ..) _ (List.mem_map.2 ⟨_, hp, rfl⟩)
  logs [(le_max_left ..).trans term, mu_le hΘ len hρ hy hh le tame]

end

include hΘ in
/-- The lifts are short, because they are size-reduced against the earlier lifts. -/
private theorem norm_lift_le {R : ℝ} (hR : 0 ≤ R) : ∀ {h : Hist (QVec n)}, Held toSpace (latL Θ) h →
    (Desk.rat ρ Θ B).Kept h → h.length ≤ n → (∀ p ∈ histR h, ‖p.2‖ ≤ R) → ∀ p ∈ h,
      ‖toSpace p.2‖ ≤ 2 ^ (n * h.length) * R
  | [], _, _, _, _ => nofun
  | (ς, v) :: h, ⟨hh, _⟩, ⟨kept, x, _, lift⟩, le, short => by
    obtain ⟨short_x, short_h⟩ := List.forall_mem_cons.1 short
    have ih := norm_lift_le hR hh kept (Nat.le_of_succ_le le) short_h
    have one_le : (1 : ℝ) ≤ 2 ^ (n * h.length) := one_le_pow₀ one_le_two
    rw [List.length_cons, mul_add_one, pow_add, mul_right_comm]
    refine List.forall_mem_cons.2 ⟨?_, fun p hp => (ih p hp).trans ?_⟩
    swap
    · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)
    obtain ⟨near, c, small, e⟩ := shorten_spec hΘ hh ς ((Desk.rat ρ Θ B).lift h ς x)
    have shortened : v = _ := (out_shorten (ς := ς)).1 lift
    have drawn : projAlong (latL (Hist.held h ς)) (toSpace ((Desk.rat ρ Θ B).lift h ς x)) =
        Hist.drawn toSpace h ς v := by
      change _ = projAlong (latL (Hist.held h ς)) (toSpace v)
      rw [shortened, map_sub toSpace, map_sub, projAlong_of_mem near, sub_zero]
    replace e := (congrArg toSpace shortened).trans (drawn ▸ e)
    have earlier (i) : ‖c i • gramSchmidt ℝ (fam (Hist.held h ς)) i‖ ≤ 2 ^ (n * h.length) * R := by
      obtain ⟨p, hp, e⟩ := List.mem_map.1 (List.mem_reverse.1 (List.getElem_mem (l := Hist.held h ς) i.2))
      refine (norm_smul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) ((small i).trans (by norm_num))).trans ?_)
      exact (norm_gramSchmidtVector_le _ i).trans
        ((congrArg (‖toSpace ·‖) e).ge.trans (ih p (List.mem_of_mem_filter hp)))
    have count : (1 + (Hist.held h ς).length : ℝ) ≤ 2 ^ n := by
      have held := Hist.length_held_add ς h
      exact_mod_cast (by simp at le; omega : 1 + (Hist.held h ς).length ≤ n).trans Nat.lt_two_pow_self.le
    calc _ = ‖Hist.drawn toSpace h ς v + ∑ i, c i • gramSchmidt ℝ (fam (Hist.held h ς)) i‖ := congrArg norm e
      _ ≤ R + ∑ _ : Fin (Hist.held h ς).length, 2 ^ (n * h.length) * R :=
          norm_add_le_of_le short_x (norm_sum_le_of_le _ fun i _ => earlier i)
      _ ≤ 2 ^ (n * h.length) * R * (1 + (Hist.held h ς).length) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_add, mul_comm _ (List.length _ : ℝ)]
          exact add_le_add_left (le_mul_of_one_le_left hR one_le) _
      _ ≤ _ := by gcongr

include hΘ len hρ hy in
/-- P03 Appendix B.3, «Sizes»: the lifts are short vectors of `X` or `X^*`. -/
theorem PeelTame.sized (hh : Held toSpace (latL Θ) h) (kept : (Desk.rat ρ Θ B).Kept h) (le : h.length ≤ n)
    (tame : PeelTame y P (.rat ρ Θ B) h) : ∀ p ∈ h, p.2 ∈ listSpan ℤ (sideL Θ p.1) ∧
      P02.normSq p.2 ≤ 2 ^ (2 * (n * n + n * ((n + 1) * ((n + 3) * y)))) := by
  intro p hp
  constructor
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hp
    have held : Held toSpace (latL Θ) (p :: t) := Hist.All.suffix (List.suffix_append ..) hh
    exact mem_spanZ.2 ((isBasis_sideL hΘ p.1).spannedLattice_eq.ge ((isSat_blockTop ..).le held.2.1))
  · have short := norm_lift_le hΘ (by positivity) hh kept le (fun _ => norm_le hΘ len hρ hy hh le tame) p hp
    rw [← Rat.cast_le (K := ℝ), ← norm_vecR_sq]
    logs [n * h.length ≤ n * n]

end QL.P03
