/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Estimate.Numbers
public import QL.P03.Estimate.Sizes
import QL.Text.Alg.Course.Meets
import QL.P03.Quotient.Frame
import QL.P03.Quotient.Run
import QL.Algo.Lattice.Basis.ListsPoly
import QL.Algo.Lattice.Rat.Reduce
import QL.Num.Logs.Basic

/-! # Paper 3, Algorithm 8.7 on representations by rational matrices: time and sizes -/

public section

namespace QL.P03

open Matrix Alg

/-- The runs of Section 11.3: the vectors `𝐰` consist of multiples of `2^(-h₀)` for the `h₀` of that section. -/
noncomputable abbrev fineAns {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (τ2 δ : ℚ) : AllowedAnswers (redSig ℚ n) :=
  dyadicAns B τ2 δ (hZero n τ2 δ)

section
variable {n h : ℕ} {B : Matrix (Fin n) (Fin n) ℚ} {τ2 : ℚ} {ψ : Rep ℚ n}

/-- The entries of `𝐰` are at most `2^(h_ψ/2) / τ`, and `1 / τ² ≤ 2^(h_ψ)`. -/
private theorem abs_le_of_bounded (hd : Data B τ2) (hb : Bounded B τ2 ψ h) {w : Fin ψ.k → ℚ}
    (hw : ‖ψ.zeta B τ2 w‖ ^ 2 ≤ 0.5) (j) : |w j| ≤ 2 ^ h := by
  have width : 1 ≤ (τ2 : ℝ) * 2 ^ h :=
    (inv_le_iff_one_le_mul₀' hd.re_pos).1 (inv_le_two_pow_of_leafCount hd.pos hb.sizeτ)
  have entry : |√(τ2 : ℝ) * w j| ≤ √(2 ^ h) * ‖ψ.zeta B τ2 w‖ := hb.abs_co_le hd (ψ.zeta B τ2 w) j
  have short : ‖ψ.zeta B τ2 w‖ ≤ 1 := abs_le_of_sq_le_sq' (by linarith) zero_le_one |>.2
  have printed : |(w j : ℝ)| ≤ √(2 ^ h) / √(τ2 : ℝ) := by
    have τ_pos : 0 < √(τ2 : ℝ) := Real.sqrt_pos.2 hd.re_pos
    rw [le_div_iff₀' τ_pos, ← abs_of_pos τ_pos, ← abs_mul]
    grw [entry, short, mul_one]
  logs [hd.pos]

private theorem leafCount_drop (ψ : Rep ℚ n) : leafCount ψ.drop ≤ leafCount ψ := by
  have rank : leafCount (UnaryNumber.mk ψ.drop.k) ≤ leafCount (UnaryNumber.mk ψ.k) := by
    simpa [leafCount] using show ψ.drop.k ≤ ψ.k from ψ.drop_le
  have rows : leafCount (ψ.W.map (· ∘ Fin.castLE ψ.drop_le)) ≤ leafCount ψ.W := by
    rw [leafCount_list, leafCount_list, List.map_map]
    exact Nat.succ_le_succ (List.sum_le_sum fun w _ => leafCount_comp_fin_le w (Fin.castLE_injective _))
  exact add_le_add rank (add_le_add le_rfl rows)

private theorem project_inv {ans H2 s φ} (v : ψ.Valid) (r : Reach ans (projectStep H2 s) ψ φ) :
    φ.Valid ∧ leafCount φ ≤ leafCount ψ :=
  r.inv (I := fun φ => φ.Valid ∧ leafCount φ ≤ leafCount ψ) ⟨v, le_rfl⟩ fun φ _ h o => by
    obtain ⟨-, -, rfl⟩ := projectStep_inl.1 o
    exact ⟨h.1, (leafCount_drop φ).trans h.2⟩

end

variable {Γ : Ctx} {n : Γ.ι → ℕ} {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {τ2 δ H2 : Γ.ι → ℚ} {hn : ∀ i, 0 < n i}
  {ψ : ∀ i, Rep ℚ (n i)} {ans : ∀ i, AllowedAnswers (redSig ℚ (n i))} (hB : Poly Γ B) (hτ : Poly Γ τ2) (hδ : Poly Γ δ)
  (inverse : Poly Γ fun i => (B i)⁻¹ᵀ) (hψ : Poly Γ ψ) (hd : ∀ i, Data (B i) (τ2 i)) (hr : ∀ i, Range (n i) (δ i))

include hB hτ hψ in
private theorem poly_norms (dual : Poly Γ fun i => (ψ i).D (B i)) (ne : ∀ i j, gsSq ((ψ i).gram (B i) (τ2 i)) j ≠ 0) :
    Poly Γ fun i => (ψ i).norms (B i) (τ2 i) := by
  have gram := Rep.poly_gram_of hψ hB hτ dual
  exact (gram.gsSq_fun ne).ofFn_fun

include hB hτ inverse hψ hd in
/-- Steps 2 and 3; the matrix `D` of the new basis is formed once. -/
private theorem feas_shape (hH : Poly Γ H2) (v : ∀ i, (ψ i).Valid)
    (lll : ∀ i U, ans i (.inl (.inl (ψ i))) U → IsUnit U.det ∧ U = (lllRat ((ψ i).gram (B i) (τ2 i)))ᵀ) :
    Feas Γ ans fun i => shape (B i) (τ2 i) (H2 i) (ψ i) := by
  have hn := hB.enum_of_matrix.un
  have reduced : Poly Γ fun i => (lllRat ((ψ i).gram (B i) (τ2 i)))ᵀ :=
    ((Rep.poly_gram hψ hB hτ).lllRat fun i => Rep.posDef_gram (hd i) (v i)).transpose_sq
  refine .bind (.inl (.inl (.ask hψ (reduced.small.mono fun i U o => (lll i U o).2)))) ?_
  enter U hU answered
  have valid i : ((ψ i).change (U i)).Valid := (v i).change (lll i _ (answered i)).1
  keep changed := Rep.poly_change' hψ hn hU
  refine .share (Rep.poly_D_of changed hB inverse) ?_
  keep dual
  keep norms := poly_norms hB hτ changed dual fun i => Rep.gsSq_gram_ne (hd i) (valid i)
  poly [projectStep]
  exact .of_le (by poly) fun p φ r => (project_inv (valid _) r).2

include hτ hδ hψ in
private theorem feas_gatherStep {G G' : ∀ i, Matrix (Fin (ψ i).k) (Fin (ψ i).k) ℚ} (hG : Poly Γ G) (hG' : Poly Γ G')
    {R : ∀ i, Rows (ψ i)} (hR : Poly Γ R) {P Q : ∀ i, (Fin (ψ i).k → ℚ) → Prop} (hP : Small Γ _ P) (hQ : Small Γ _ Q)
    (h : ∀ i w, ans i (.inl (.inr ⟨ψ i, G' i, (R i).map (·.2)⟩)) (some w) →
      P i w ∧ ∀ g, ans i (.inr ⟨ψ i, w⟩) g → Q i g) :
    Feas Γ ans fun i => gatherStep (τ2 i) (δ i) (ψ i) (G i) (G' i) (R i) := by
  have := Rep.poly_n hψ
  refine .step_bind hR ?_
  poly
  · refine .inl (.inr (.ask (show Poly _ _ by poly)
      (((hP.image (f := fun _ => some) (by poly)).or (Poly.small (a := fun _ => none) (by poly))).mono ?_)))
    rintro i (_ | w) o
    exacts [.inr rfl, .inl ⟨w, (h i w o).1, rfl⟩]
  · exact .inr (.ask (show Poly _ _ by poly)
      (hQ.weaken.weaken.mono fun p g o => (h _ _ ((show p.1.2.1 = some p.2.1 from p.2.2) ▸ p.1.2.2 :)).2 g o))

include hB hτ hδ inverse hψ hd hr in
private theorem feas_gather (le : ∀ i q x, ans i q x → anyAns (B i) (τ2 i) (δ i) q x) (v : ∀ i, (ψ i).Valid)
    {P Q : ∀ i, (Fin (ψ i).k → ℚ) → Prop} (hP : Small Γ _ P) (hQ : Small Γ _ Q)
    (h : ∀ i g w, ans i (.inl (.inr ⟨ψ i, g⟩)) (some w) → P i w ∧ ∀ g, ans i (.inr ⟨ψ i, w⟩) g → Q i g) :
    Feas Γ ans fun i => gather (B i) (τ2 i) (δ i) (ψ i) := by
  keep gram := Rep.poly_gram_of_inv hψ hB hτ inverse
  keep form := Poly.matrix_inv gram
  refine .loop (by poly) (feas_gatherStep hτ.weaken hδ.weaken hψ.weaken gram.weaken form.weaken .var hP.weaken
    hQ.weaken fun p => h _ _)
    (((hP.prod hQ).list (mbar.polyU (Rep.poly_n hψ) hδ).bd).mono fun i R r => ⟨?_, ?_⟩)
  · exact (length_lt_mbar (hd i) (hr i) (v i) (reach_mono (le i) r)).1.le
  · refine r.inv (I := fun R => ∀ x ∈ R, P i x.1 ∧ Q i x.2) nofun fun R _ ih o => ?_
    obtain ⟨w, g, chosen, estimated, -, -, rfl⟩ := gatherStep_inl o
    obtain ⟨hw, hg⟩ := h i _ w chosen
    exact List.forall_mem_append.2 ⟨ih, List.forall_mem_singleton.2 ⟨hw, hg g estimated⟩⟩

/-- The vector that step 2 returns is a short vector of `L*`. -/
private theorem short_first {n : ℕ} {B : Matrix (Fin n) (Fin n) ℚ} {τ2 H2 : ℚ} {ψ : Rep ℚ n} (hd : Data B τ2)
    (lt : ψ.gram B τ2 ψ.first ψ.first < H2) : (ψ.D B).col ψ.first ∈ listSpan ℤ (P02.cols B⁻¹ᵀ) ∧
      P02.normSq ((ψ.D B).col ψ.first) ≤ H2 / τ2 := by
  constructor
  · have sum : (ψ.D B).col ψ.first = ∑ l, ψ.U l (ψ.first.castLE ψ.le) • B⁻¹ᵀ.col l := by
      ext j
      simp [Rep.D, Rep.dAll, mul_apply, mul_comm]
    rw [sum]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact List.mem_ofFn.2 ⟨l, rfl⟩
  · have added : 0 ≤ (ψ.Wmᵀ * ψ.Wm) ψ.first ψ.first :=
      Finset.sum_nonneg fun j _ => mul_self_nonneg (ψ.Wm j ψ.first)
    rw [le_div_iff₀' hd.pos]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right added) hd.pos.le).trans lt.le

/-- The vectors `𝐰` have polynomial size. -/
private theorem small_choice {h₀ h : Γ.ι → ℕ} (hk : PBd Γ fun i => (ψ i).k) (hh₀ : PBd Γ h₀) (hh : PBd Γ h)
    (hd : ∀ i, Data (B i) (τ2 i)) (hb : ∀ i, Bounded (B i) (τ2 i) (ψ i) (h i)) :
    Small Γ (fun i => Fin (ψ i).k → ℚ) fun i w =>
      ∃ g, dyadicAns (B i) (τ2 i) (δ i) (h₀ i) (.inl (.inr ⟨ψ i, g⟩)) (some w) :=
  (Small.finPi hk (.rat hh₀ hh)).mono fun i w ⟨_, ⟨_, short, _⟩, dyadic⟩ j =>
    ⟨(dyadic w rfl).den_le j, abs_le_of_bounded (hd i) (hb i) short j⟩

include hB hτ hδ inverse hd hr in
/-- Proof of Theorem 5.1, «Running time», for the text of Algorithm 8.7: the states of its loops have polynomial size
by Lemma 11.1. The matrix `B^(-T)` is known. -/
theorem feas_reduce (hH : Poly Γ fun i => hSq (n i) (δ i)) (le : ∀ i q x, ans i q x → fineAns (B i) (τ2 i) (δ i) q x)
    (lll : ∀ i ψ U, ψ.Valid → ans i (.inl (.inl ψ)) U → U = (lllRat (ψ.gram (B i) (τ2 i)))ᵀ)
    (est : Small
      ((Γ.ext _ fun i => AtStep4 (B i) (τ2 i) (δ i) (hSq (n i) (δ i)) (hn i) (fineAns (B i) (τ2 i) (δ i))).ext
      (fun p => Fin p.2.1.k → ℚ) ⊤) (fun p => Fin p.1.2.1.k → ℚ) fun p => ans p.1.1 (.inr ⟨p.1.2.1, p.2.1⟩)) :
    Feas Γ ans fun i => reduce (B i) (τ2 i) (δ i) (hSq (n i) (δ i)) (hn i) := by
  have hh : PBd Γ fun i => hRep (B i) (τ2 i) (δ i) := by poly
  have any i q x (o : ans i q x) := dyadicAns_le q x (le i q x o)
  let Step4 i := AtStep4 (B i) (τ2 i) (δ i) (hSq (n i) (δ i)) (hn i) (fineAns (B i) (τ2 i) (δ i))
  let Δ := Γ.ext _ Step4
  have bounded i ψ (s : Step4 i ψ) := s.bounded (hd i) (hr i).params
  have step4 : Small Γ _ Step4 :=
    .of_le (((PBd.const 3).mul hh).add (.const 1)) fun i ψ s => (bounded i ψ s).leafCount_le
  have choice := small_choice (Γ := Δ) (δ := fun p => δ p.1) (h₀ := fun p => hZero (n p.1) (τ2 p.1) (δ p.1))
    (Rep.polyU_k .var).bd (by poly) hh.weaken (fun p => hd p.1) fun p => bounded _ _ p.2.2
  have estimate := Small.bind (Γ := Δ) (β := fun p => Fin p.2.1.k → ℚ) choice (est.le Ctx.Le.refl.all)
  have gather := feas_gather (Γ := Δ) (ans := fun p => ans p.1) hB.weaken hτ.weaken hδ.weaken inverse.weaken .var
    (fun p => hd p.1) (fun p => hr p.1) (fun p => any p.1) (fun p => (bounded _ _ p.2.2).valid) choice estimate
    fun p g w o => ⟨⟨g, le _ _ _ o⟩, fun _ o' => ⟨w, ⟨g, le _ _ _ o⟩, o'⟩⟩
  have widened := Small.bind (β := fun i => Rep ℚ (n i)) step4
    (Small.image (Γ := Δ) (f := fun p w => p.2.1.widen w) choice (by poly))
  have start : Poly Γ fun i => Rep.start ℚ (hn i) := by poly
  have dim := hB.enum_of_matrix.un
  have short := P02.small_short dim (P02.poly_cols_sq inverse) (hH.rat_div hτ)
  have early := (short.image (f := fun i d => (some (.inl d) : RedOut ℚ (n i))) (by poly)).or
    (Poly.small (a := fun _ => none) .none)
  refine .loop start ?_ ((start.small.or widened).mono fun i ψ r => ?_)
  · refine .step_bind .var ?_
    poly
    · have valid (p : (Γ.ext _ fun i => Reach (ans i) (reduceRound (B i) (τ2 i) (δ i) (hSq (n i) (δ i)))
        (.start ℚ (hn i))).ι) : p.2.1.Valid := (AtStep2.mono (any _) p.2.2).valid
      refine (feas_shape hB.weaken hτ.weaken inverse.weaken .var (fun p => hd p.1) hH.weaken valid
        fun p U o => ⟨(any _ _ _ o (valid p)).1, lll _ _ _ (valid p) o⟩).resize ((early.sum step4).weaken.mono ?_)
      rintro ⟨i, ψ, r⟩ (x | ψ') o
      · obtain ⟨U, -, o⟩ := shape_out.1 o
        split_ifs at o with short
        · exact .inl ⟨_, short_first (hd i) short, Sum.inl.inj o⟩
        · obtain ⟨_, -, ⟨-, ⟨⟩⟩ | ⟨-, -, ⟨⟩⟩⟩ := o
          exact .inr rfl
      · exact AtStep4.mono (le _) ⟨_, r, o⟩
    · exact fun p => AtStep4.mono (le _) ⟨_, p.1.1.2.2, (show p.1.2.1 = .inr p.2.1 from p.2.2) ▸ p.1.2.2⟩
  · obtain rfl | ⟨ψ₁, w, ⟨s, R, _, -, o, -⟩, rfl⟩ := AtStep2.cases (AtStep2.mono (le i) r)
    exacts [.inl rfl, .inr ⟨ψ₁, s, w, ⟨_, o⟩, rfl⟩]

end QL.P03
