/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.Machine.Bits.Invariants
import QL.P04.Coarse.Coarse
import QL.P04.Machine.Rational
import QL.LinAlg.Matrix.Denominator
import QL.LinAlg.Form.Rational
import QL.LinAlg.Matrix.Inverse

/-! # Paper 4, Appendices A.2 and A.3: the data have polynomial bit lengths, and the algorithms run in polynomial time
between the calls -/

public section

namespace QL.P04

open MeasureTheory ProbabilityTheory Matrix Real Euclid
open scoped MatrixOrder ENNReal NNReal Matrix.Norms.L2Operator

/-! ## Bit lengths -/

section
variable {P : Par} {ν w t : ℕ} {B : Matrix (Fin P.n) (Fin P.n) ℚ} {s : State ℚ P.n}

private theorem grain_pos : 0 < grain P ν B := by
  unfold grain
  positivity

private theorem grain_le : grain P ν B ≤ 2 ^ (ν + 2 * (P.lg + 1) + leafCount B) := by
  have points : 2 * max P.lg 1 ≤ 2 ^ (2 * (P.lg + 1)) := le_trans (by omega) Nat.lt_two_pow_self.le
  have basis : ∏ i, ∏ j, (B i j).den ≤ 2 ^ leafCount B :=
    prod_le_two_pow B.row fun i => prod_le_two_pow (B i) fun j => (den_lt_two_pow_leafCount _).le
  rw [grain, pow_add, pow_add]
  gcongr

/-- `U_i = 𝐁⁻¹ (𝐁 U_i)` -/
private theorem coord_le (hB : IsUnit (re B).det) {u : Fin P.n → ℤ} {y : ℕ}
    (short : norm₂ ((fun r => (u r : ℝ)) ᵥ* re B) ^ 2 ≤ 2 ^ y) (r) : |u r| ≤ 2 ^ (P.n + (y + leafCount B⁻¹)) := by
  set v := (fun r => (u r : ℝ)) ᵥ* re B with hv
  have vector_le (j) : |v j| ≤ 2 ^ y :=
    (abs_le_norm₂ v j).trans ((le_abs_self _).trans (abs_le_of_sq short))
  have inverse_le (j) : |(re B)⁻¹ j r| ≤ 2 ^ leafCount B⁻¹ := by
    rw [← re_inv, re_apply]
    exact_mod_cast rat_abs_le_of_leafCount (leafCount_entry_le ..)
  have real : |(u r : ℝ)| ≤ 2 ^ (P.n + (y + leafCount B⁻¹)) :=
    calc _ = |(v ᵥ* (re B)⁻¹) r| := by rw [hv, vecMul_inv_cancel _ hB]
      _ ≤ _ := abs_dotProduct_le_card_mul vector_le inverse_le
      _ ≤ _ := by
          rw [Fintype.card_fin]
          logs
  exact_mod_cast real

/-- Appendix A.2: the entries of `𝖧` have polynomial bit lengths; for those of `U_i` see `coord_le`. -/
private theorem Tame.H_le (h : Tame ν w B t s) (a b) :
    (s.H a b).den ≤ 2 ^ ((ν + 2 * (P.lg + 1) + leafCount B) * 5) ∧ |s.H a b| ≤ 2 ^ (w * (t + 1) + w * (t + 1) ^ 2) := by
  have real : |(s.H a b : ℝ)| ≤ _ := h.ready.posDef.posSemidef.abs_apply_le h.bound.diag_le a b
  refine ⟨((h.den a b).den_le (pow_pos grain_pos _)).trans ?_, mod_cast real⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left grain_le 5

private theorem Tame.S_le (h : Tame ν w B t s) (a b) :
    (s.S a b).den ≤ 2 ^ (ν + 2 * (P.lg + 1) + leafCount B) ∧ |s.S a b| ≤ 2 ^ (w * (t + 1) + w * (t + 1) ^ 2) :=
  ⟨((h.grid a b).den_le grain_pos).trans grain_le,
    entry_le ((diag_mono h.ready.root.2 a).trans (h.bound.diag_N_le h.ready.toPre a)) b⟩

private theorem Tame.r_le (h : Tame ν w B t s) : s.r ≤ P.k * P.n + 1 :=
  le_add_self.trans (by simpa using h.ready.fam.toValid.card_le)

private theorem Tame.removed_le (h : Tame ν w B t s) (hB : IsUnit (re B).det) : s.out.length ≤ (P.k + 1) * P.n ∧
    ∀ x ∈ s.out, x.1 ≤ P.k ∧ ∀ r, |x.2 r| ≤ 2 ^ (P.n + (w * (t + 1) ^ 2 + leafCount B⁻¹)) := by
  refine ⟨?_, fun x hx => ⟨?_, coord_le hB (h.bound.out x hx)⟩⟩
  · exact le_self_add.trans (h.bound.count.trans (Nat.mul_le_mul_right _ (by omega)))
  · obtain ⟨a, level⟩ := h.ready.full.used x hx
    exact level ▸ h.ready.fam.lev_le a

private theorem re_injective {ι κ : Type} : Function.Injective (re : Matrix ι κ ℚ → _) :=
  Matrix.map_injective (algebraMap ℚ ℝ).injective

private theorem State.Pre.N_rebase (h : s.real.Pre (re B)) {T : Matrix (Fin s.f) (Fin s.f) ℤ} (hT : IsUnit T.det) :
    (s.rebase T).N = T.map (↑) * s.N * (T.map (↑))ᵀ := by
  have change : re (fromBlocks (T.map (↑)) 0 0 (1 : Matrix (Fin s.r) (Fin s.r) ℚ)) = fromBlocks (T.map (↑)) 0 0 1 := by
    ext (a | a) (b | b) <;> simp [re, one_apply]
  have form : re (s.rebase T).H = (s.real.rebase T).H := by simp only [State.rebase, re_mul, re_transpose, change]
  have conj : re (T.map (↑) * s.N * (T.map (↑))ᵀ) = T.map (↑) * s.real.N * (T.map (↑))ᵀ := by
    rw [State.real_N, re_mul_transpose, re_intCast_mul, re_intCast]
  exact re_injective (((s.rebase T).real_N.symm.trans (congrArg (sch Sum.inl) form)).trans
    ((h.rebase hT).1.N.trans conj.symm))

private theorem State.Pre.N_restrict (h : s.real.Pre (re B)) {j : ℕ} (hj : j ≤ s.f) (pos : 1 ≤ j) :
    (s.restrict hj).N = s.N.submatrix (Fin.castLE hj) (Fin.castLE hj) :=
  re_injective ((s.restrict hj).real_N.symm.trans
    ((h.restrict hj pos).2.trans (congrArg (·.submatrix (Fin.castLE hj) (Fin.castLE hj)) s.real_N)))

/-- `j_* ≤ 1/ε` -/
private theorem js_le {l : ℕ} (hC : P.Coarse) (hl : 1 ≤ l) : P.js l ≤ 2 ^ P.lg := by
  obtain ⟨η_pos, η_le, eps_le, -⟩ := hC.level hl
  rw [Par.eps_real] at eps_le
  logs [(hC.level hl).js_eq]

end

variable {Γ : Ctx} {P : Γ.ι → Par} {a d θ : Γ.ι → ℚ} {ν w t β f : Γ.ι → ℕ} {c₀ : Γ.ι → ℝ}
  {B L : ∀ i, Matrix (Fin (P i).n) (Fin (P i).n) ℚ} {s : ∀ i, State ℚ (P i).n}

namespace Told

variable (h : Told Γ P a)
include h

private theorem small_tame (hν : PBd Γ ν) (hw : PBd Γ w) (ht : PBd Γ t) (hB : Poly Γ B)
    (hu : ∀ i, IsUnit (re (B i)).det) : Small Γ (fun i => State ℚ (P i).n) fun i => Tame (ν i) (w i) (B i) (t i) := by
  have hn := h.n
  have hk := h.k
  have hr : PolyU Γ fun i => (P i).k * (P i).n + 1 := by poly
  have inverse : Poly Γ fun i => (B i)⁻¹ := by poly
  have coordBits : PBd Γ fun i => (P i).n + (w i * (t i + 1) ^ 2 + leafCount (B i)⁻¹) :=
    hn.bd.add ((hw.mul ((ht.add (.const 1)).pow 2)).add inverse.leafCount)
  have denBits : PBd Γ fun i => ν i + 2 * ((P i).lg + 1) + leafCount (B i) :=
    (hν.add ((PBd.const 2).mul (h.lg.bd.add (.const 1)))).add hB.leafCount
  have entryBits : PBd Γ fun i => w i * (t i + 1) + w i * (t i + 1) ^ 2 :=
    (hw.mul (ht.add (.const 1))).add (hw.mul ((ht.add (.const 1)).pow 2))
  let Γf := Γ.ext (fun _ => ℕ) fun i f => f ≤ (P i).n
  let Γr := Γf.ext (fun _ => ℕ) fun p r => r ≤ (P p.1).k * (P p.1).n + 1
  have low : PolyEnum Γr fun p => Fin p.1.2.1 := .fin (PolyU.of_le (Γ := Γf) .var hn.weaken fun p => p.2.2).weaken
  have high : PolyEnum Γr fun p => Fin p.2.1 := .fin (.of_le .var hr.weaken⁺ fun p => p.2.2)
  have level := Small.nat_le (Γ := Γr) hk.toPoly.weaken⁺
  have vector := Small.pi (Γ := Γr) (.fin hn.weaken⁺) (.int_abs_le_two_pow coordBits.weaken⁺)
  have family := (Small.pi high level).prod ((Small.pi high (.nat_le hn.toPoly.weaken⁺)).prod (Small.pi high vector))
  have removed := (level.prod vector).list ((hk.bd.add (.const 1)).mul hn.bd).weaken⁺
  have form := Small.matrix (low.sum high) (low.sum high) (.rat (denBits.mul (.const 5)).weaken⁺ entryBits.weaken⁺)
  have root := Small.matrix low low (.rat denBits.weaken⁺ entryBits.weaken⁺)
  obtain ⟨_, data, data_le⟩ := (Small.pi low vector).prod (family.prod (removed.prod (form.prod root)))
  obtain ⟨_, anyHigh, le_anyHigh⟩ := data.of_ext (Small.nat_le hr.toPoly.weaken)
  obtain ⟨_, anyRanks, le_anyRanks⟩ := anyHigh.of_ext (Small.nat_le hn.toPoly)
  have twice {y : Γ.ι → ℕ} (hy : PolyU Γ y) : PBd Γ fun i => 2 * leafCount (y i) :=
    (PBd.const 2).mul hy.toPoly.leafCount
  refine .of_le ((twice hk).add ((twice hn).add ((twice hr).add anyRanks))) fun i s hs => ?_
  have basis (a) := coord_le (hu i) (hs.bound.norm_u a)
  have parts := data_le ⟨⟨i, s.f, hs.ready.f_pos.2⟩, s.r, hs.r_le⟩
    (s.u, (s.up.lev, s.up.pos, s.up.u), s.out, s.H, s.S)
    ⟨fun a => basis (.inl a),
      ⟨fun a => hs.ready.fam.lev_le (.inr a), hs.bound.pos, fun a => basis (.inr a)⟩,
      hs.removed_le (hu i), hs.H_le, hs.S_le⟩
  replace parts := parts.trans ((le_anyHigh ..).trans (le_anyRanks ..))
  exact add_le_add (leafCount_nat_mono hs.ready.le_k)
    (add_le_add (leafCount_nat_mono hs.ready.f_pos.2) (add_le_add (leafCount_nat_mono hs.r_le) parts))

private theorem small_inner (hf : PolyU Γ f) :
    Small Γ (fun i => Op (P i).n (f i) ℚ × ℕ) fun i => InnerInv (P i) := by
  have index := (PolyEnum.fin h.n).prod (.fin hf)
  have updates : PolyU Γ fun i => (P i).M ^ 3 := h.M.un_pow 3
  have denBits : PBd Γ fun i => 6 * (P i).lg + 2 := ((PBd.const 6).mul h.lg.bd).add (.const 2)
  have operator := Small.matrix index index (.rat denBits (updates.bd.add denBits))
  refine (operator.prod (.nat_le updates.toPoly)).mono fun i p hp => ⟨fun a b => ⟨?_, ?_⟩, hp.updated.lt.le⟩
  · exact (hp.den a b).den_le (by positivity)
  · exact (hp.entries a b).trans (by logs [hp.updated.lt])

private theorem small_base (hν : PBd Γ ν) (hβ : PBd Γ β) (hd : PBd Γ fun i => leafCount (L i)) :
    Small Γ (fun i => Matrix (Fin (P i).n) (Fin (P i).n) ℚ × ℕ) fun i => BaseInv (P i) (ν i) (β i) (L i) (c₀ i) := by
  have rounds : PolyU Γ fun i => 24 * (P i).h ^ 2 + 1 := by poly [h.hh]
  have entryBits : PBd Γ fun i => (P i).n + (4 * (24 * (P i).h ^ 2 + 1) + ((P i).n + 4 * β i)) := by poly [hh]
  have basis := Small.matrix (.fin h.n) (.fin h.n) (.rat (hd.add (rounds.bd.mul hν)) entryBits)
  refine (basis.prod (.nat_le rounds.toPoly)).mono fun i p hp => ⟨fun a b => ⟨?_, ?_⟩, hp.left⟩
  · refine ((hp.den a b).den_le (Nat.mul_pos (den_pos _) (by positivity))).trans ?_
    grw [pow_add, den_le_two_pow, Par.restarts, Nat.sub_le]
  · exact entry_le ((hp.rows a).trans (Par.pow_restarts_le _ le_rfl)) b

private theorem small_drawAns (hν : PBd Γ ν) {x : ∀ i, Cand ℚ (P i).n} (hx : Poly Γ x) :
    Small Γ (fun i => Matrix (Fin (P i).n) (Fin (x i).f) ℚ) fun i => drawAns (ν i) (P i).n (x i) :=
  (Small.matrix (.fin h.n) (.fin (polyU_cand hx)) (.rat ((PBd.const 2).mul hν.div) hν)).mono
    fun _ _ hv a b => ⟨hv.1.den_le a b, hv.2 a b⟩

end Told

/-! ## Estimates, and the steps of Algorithm 5.5 -/

private theorem feas_choose_of {line} (hν : PolyU Γ ν) (hs : Poly Γ s) (form : Poly Γ fun i => (s i).N) :
    Feas Γ (fun i => ratChoices (P i) (ν i)) fun i => (s i).chooseAt line := by
  have root : Poly Γ fun i => (s i).S := by poly
  exact .bind (feas_pickRoot hν (polyU_f hs).toPoly form) (by poly)

@[poly] private theorem feas_choose {line} (hν : PolyU Γ ν) (hs : Poly Γ s) :
    Feas Γ (fun i => ratChoices (P i) (ν i)) fun i => (s i).chooseAt line :=
  .share hs fun state => feas_choose_of hν.weaken state (poly_N state)

/-- The steps of a subroutine are carried out in place, so that the rest can read their values. -/
private theorem feas_assoc {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {α γ δ : Γ.ι → Type} [∀ i, Enc (δ i)] {t : ∀ i, Alg (S i) (α i)} {u : ∀ i, α i → Alg (S i) (γ i)}
    {k : ∀ i, γ i → Alg (S i) (δ i)} (h : Feas Γ ans fun i => (t i).bind fun a => (u i a).bind (k i)) :
    Feas Γ ans fun i => ((t i).bind (u i)).bind (k i) := by
  obtain ⟨⟨sim, small⟩, ⟨K, hK, short⟩, records, timely⟩ := h
  refine ⟨⟨sim, small.mono fun i c ⟨b, ⟨a, first, second⟩, third⟩ => ⟨a, first, b, second, third⟩⟩,
    ⟨K, hK, fun i q asked => short i q ?_⟩, records.mono fun i v noted => ?_, timely⟩
  · obtain (first | ⟨a, out, second⟩) | ⟨b, ⟨a, out, out'⟩, third⟩ := asked
    exacts [.inl first, .inr ⟨a, out, .inl second⟩, .inr ⟨a, out, .inr ⟨b, out', third⟩⟩]
  · obtain (first | ⟨a, out, second⟩) | ⟨b, ⟨a, out, out'⟩, third⟩ := noted
    exacts [.inl first, .inr ⟨a, out, .inl second⟩, .inr ⟨a, out, .inr ⟨b, out', third⟩⟩]

private theorem poly_powBelow {y : Γ.ι → ℚ} (hy : Poly Γ y) : Poly Γ fun i => powBelow (y i : ℝ) := by
  refine ((Poly.const 2).rat_zpow ((Poly.const 2).rat_log hy) (PBd.rat_log hy)).congr fun i => congrArg _ ?_
  rcases le_or_gt (y i) 0 with nonpos | pos
  · rw [Int.log_of_right_le_zero _ nonpos, Int.log_of_right_le_zero _ (mod_cast nonpos)]
  · refine eq_of_forall_le_iff fun z => ?_
    rw [← Int.zpow_le_iff_le_log one_lt_two pos, ← Int.zpow_le_iff_le_log one_lt_two (mod_cast pos),
      ← Rat.cast_le (K := ℝ)]
    simp

private theorem poly_stops {τ : Γ.ι → ℚ} {Θ : ∀ i, Matrix (Fin (f i)) (Fin (f i)) ℚ} (hτ : Poly Γ τ) (hΘ : Poly Γ Θ) :
    Poly Γ fun i => (τ i : ℝ) • 1 ≤ re (Θ i) ∨ re (Θ i) ≤ -(τ i : ℝ) • 1 := by
  have test : Poly Γ fun i => ((Θ i - τ i • 1).map (Rat.cast : ℚ → ℝ)).PosSemidef ∨
      ((-τ i • 1 - Θ i).map (Rat.cast : ℚ → ℝ)).PosSemidef := by poly [hΘ.enum_of_matrix]
  refine test.congr_iff fun i => or_congr ?_ ?_
  all_goals
    refine (iff_of_eq (congrArg _ ?_)).trans le_iff.symm
    ext
    simp [re, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]

namespace Told

variable (h : Told Γ P a)
include h

variable {x : ∀ i, Matrix (Fin (P i).n) (Fin (s i).f) ℚ}

private theorem ask {x : ∀ i, Scale ℚ (P i).n} (hx : Poly Γ x) :
    Feas Γ (fun i => (P i).estAns) fun i => Alg.ask (S := estSig ℚ (P i).n) (x i) := by
  refine .ask hx ((Small.rat ((PBd.const 3).mul h.lg.bd) (.const 0)).mono fun i y hy => ⟨?_, ?_⟩)
  · obtain ⟨j, -, fraction⟩ := hy
    exact (Den.grid ⟨j, fraction⟩).den_le (by positivity)
  · simpa [abs_of_nonneg (estAns_mem hy).1] using (estAns_mem hy).2

private theorem estB {Δ : ∀ i, Matrix (Fin (s i).f) (Fin (s i).f) ℚ} (hs : Poly Γ s) (hΔ : Poly Γ Δ) :
    Feas Γ (fun i => (P i).estAns) fun i => (s i).estB (Δ i) :=
  h.ask (by poly [Fam.comap, polyU_f hs, polyU_r hs, State.fam.poly hs])

private theorem estU (hs : Poly Γ s) (hH : Poly Γ fun i => (s i).ext₀ (x i)) :
    Feas Γ (fun i => (P i).estAns) fun i => (s i).estU (x i) :=
  h.ask (by poly [Fam.comap, polyU_f hs, polyU_r hs, State.fam.poly hs])

private theorem estG (hB : Poly Γ B) (hs : Poly Γ s) (hH : Poly Γ fun i => (s i).ext₀ (x i)) :
    Feas Γ (fun i => (P i).estAns) fun i => (s i).estG (B i) (x i) := by
  have hf := polyU_f hs
  have hr := polyU_r hs
  have family := State.fam.poly hs
  have extended : Poly Γ fun i => (s i).famExt := by
    poly [State.famExt, Fam.cons]
    exact .fun_sum_elim (Poly.matrix_one (R := fun _ => ℤ) (.const 1) (.fin h.n)) (by poly)
  let index (i) (j : Fin ((P i).n + ((s i).f + (s i).r))) := Sum.map id finSumFinEquiv.symm (finSumFinEquiv.symm j)
  refine h.ask (x := fun i => ⟨_, (s i).famExt.comap (index i), (s i).out,
    ((s i).ext (B i) (x i)).submatrix (index i) (index i)⟩) ?_
  simp only [index]
  poly [Fam.comap, h.ext hB hs hH]

@[poly]
private theorem estBoth (hB : Poly Γ B) (hs : Poly Γ s) (hx : Poly Γ x) :
    Feas Γ (fun i => (P i).estAns) fun i => estBoth (B i) (s i) (x i) :=
  .share (h.ext₀ hs hx) fun hH => .bind (h.weaken.estG hB.weaken hs.weaken hH)
    (.bind (h.weaken.weaken.estU hs.weaken⁺ hH.weaken) (.pure (Poly.var.weaken.mk .var)))

private theorem measure (hθ : Poly Γ θ) (hs : Poly Γ s) :
    Feas Γ (fun i => (P i).estAns) fun i => measure (θ i) (s i) := by
  have hf := polyU_f hs
  have hδ : Poly Γ fun i => (P i).δ (θ i) := by poly [Par.δ, h.M]
  refine .bind (h.estB hs (by poly)) (.bind (.tab (by poly) (.ite (by poly) ?_ (by poly))) ?_)
  · refine (h.le Ctx.Le.refl.ext⁺).estB hs.weaken⁺ ?_
    simp only [Rat.cast_id]
    poly [unitSum]
  · simp only [thetaHat, min_def, max_def]
    poly

private theorem addFlat {Θ : ∀ i, Matrix (Fin (s i).f) (Fin (s i).f) ℚ} (hν : PolyU Γ ν) (hθ : Poly Γ θ)
    (hτ : Poly Γ fun i => (P i).τ (θ i)) (hs : Poly Γ s) (hΘ : Poly Γ Θ) :
    Feas Γ (fun i => ratChoices (P i) (ν i)) fun i => addFlat (θ i) (s i) (Θ i) := by
  have hf := polyU_f hs
  have hM := h.M
  have quotient : Poly (Γ.all fun i => Fin (s i).f → ℚ) fun p => (P p.1).ω (θ p.1) / (p.2.1 ⬝ᵥ p.2.1) := by
    poly [Par.ω]
  have factor : Poly (Γ.all fun i => Fin (s i).f → ℚ) fun p =>
      powBelow ((P p.1).ω (θ p.1) / norm₂ (algebraMap ℚ ℝ ∘ p.2.1) ^ 2) := by
    refine (poly_powBelow quotient).congr fun i => ?_
    rw [norm₂_sq]
    simp [dotProduct]
  refine .bind (feas_pickFlat hν hf.toPoly hΘ hτ)
    (.bind (.step _ (by poly)) (feas_choose hν.weaken⁺ (State.noise.poly hs.weaken⁺ ?_)))
  simp only [Rat.cast_id]
  poly

private theorem stopOrAdd (hν : PolyU Γ ν) (hθ : Poly Γ θ) (hs : Poly Γ s) :
    Feas Γ (fun i => (P i).ratAns (ν i)) fun i => stopOrAdd (θ i) (s i) := by
  have hτ : Poly Γ fun i => (P i).τ (θ i) := by poly [Par.τ, h.M]
  refine .bind (.inl (h.measure hθ hs))
    (.whether (poly_stops hτ.weaken .var) ?_ (.bind (.inr ?_) (.pure (.inl .var))))
  · poly
  · exact (h.le Ctx.Le.refl.ext⁺).addFlat hν.weaken⁺ hθ.weaken⁺ hτ.weaken⁺ hs.weaken⁺ Poly.var.weakenSub

section
variable {Q : ∀ i, State ℚ (P i).n → Prop} (hν : PolyU Γ ν) (hθ : Poly Γ θ) (hs : Poly Γ s) (small : Small Γ _ Q)
include hν hθ hs small

/-- A round of Algorithm 5.5 after the reduced basis has been computed; the states with `Q` are small. -/
private theorem reducedRound (form : Poly Γ fun i => (s i).N) (ready : ∀ i, (s i).real.Ready (re (B i)))
    (stage : ∀ i, ∀ j ≠ 0, (trim (s i) j).Sure (ratChoices (P i) (ν i)) (Q i)) :
    Feas Γ (fun i => (P i).ratAns (ν i)) fun i => (Alg.step [5, 5, 1, 2] (gsSq (s i).N)).bind fun βsq =>
      (Alg.step [5, 5, 1, 3] ((P i).cut βsq)).bind fun j₀ =>
        if j₀ = 0 then pure (Sum.inr none : State ℚ (P i).n ⊕ Option (State ℚ (P i).n)) else
          (trim (s i) j₀).inr.bind fun t => .whether [5, 5, 2]
            ((s i).l < (P i).k ∧ ∃ j : Fin (s i).f, j < j₀ ∧ √(βsq j : ℝ) < (P i).low (s i).l)
            (pure (.inr none)) (P04.stopOrAdd (θ i) t) := by
  have hf := polyU_f hs
  have hl : Poly Γ fun i => (s i).l := by poly
  have bound : Poly Γ fun i => (((P i).e (s i).l * (P i).γ) ^ 4 / 2 ^ ((P i).n + 4) : ℚ) := by poly [h.e hl, h.γ, h.n]
  have gs_ne (i) (l) : gsSq (s i).N l ≠ 0 := (gsSq_pos (Matrix.posDef_map_ratCast_iff.1 (ready i).posDef_re_N) l).ne'
  keep norms := form.gsSq_fun gs_ne
  keep cut := (h.cut norms).toPoly
  have low : Poly (Γ.all fun i => Fin (s i).f) fun p => √(gsSq (s p.1).N p.2.1 : ℚ) < (P p.1).low (s p.1).l :=
    Told.lowTest bound.weaken (norms.weaken.app .var)
  have rest := h.weaken.stopOrAdd (Γ := Γ.all fun i => State ℚ (P i).n) hν.weaken hθ.weaken .var
  refine .ite (by poly) (by poly) (.bind (.inr ?_) (by poly))
  enter ne
  refine .resize_sure (.dite (by poly) ?_ (.pure hs.weakenSub)) small fun i => stage i _ (ne i)
  enter lt
  have block : Poly Γ fun i => (s i).N.submatrix (Fin.castLE (lt i).le) (Fin.castLE (lt i).le) := by poly
  exact .share (poly_restrict hs cut fun i => (lt i).le) fun state => feas_choose_of hν.weaken state
    (block.congr fun i => ((ready i).toPre.N_restrict _ (Nat.pos_of_ne_zero (ne i))).symm).weaken

private theorem exploreRound (ready : ∀ i, (s i).real.Ready (re (B i)))
    (stages : ∀ i, (s i).reduce.Sure (ratChoices (P i) (ν i)) fun u =>
      Q i u ∧ ∀ j ≠ 0, (trim u j).Sure (ratChoices (P i) (ν i)) (Q i)) :
    Feas Γ (fun i => (P i).ratAns (ν i)) fun i => exploreRound (θ i) (s i) := by
  have form := poly_N hs
  refine feas_assoc (.bind (.inr (feas_pickReduced (polyU_f hs).toPoly form)) ?_)
  enter T hT chosen
  have out (i) : (s i).reduce.Out (ratChoices (P i) (ν i)) ((s i).rebase (T i)) :=
    ⟨T i, Alg.out_inr.1 (chosen i), Alg.out_step.2 rfl⟩
  have unimodular (i) : IsUnit (T i).det :=
    (ratChoices_fine.red _ (ready i).posDef_re_N _ (Alg.out_inr.1 (chosen i))).1
  keep rebased := (poly_rebase hs hT).resize_small small fun i => (stages i _ (out i)).1
  have conj : Poly Γ fun i => (T i).map (↑) * (s i).N * ((T i).map (↑))ᵀ := by poly
  exact h.reducedRound hν hθ rebased small
    ((conj.congr fun i => ((ready i).toPre.N_rebase (unimodular i)).symm).resize (poly_N rebased).leafCount)
    (fun i => ((ready i).reduce ratChoices_fine _ (out i)).1.ready) fun i => (stages i _ (out i)).2

end

/-! ## The steps of Algorithms 6.2 and 7.11 -/

private theorem points (hf : PolyU Γ f) : Poly Γ fun i => points ℚ (P i).n (f i) (P i).J := by
  simp only [P04.points, Rat.cast_id, Par.J]
  poly [upperPairs, unitSum, h.n, h.lg]

private theorem reduced {line} (hB : Poly Γ B) :
    Feas Γ (fun i => ratChoices (P i) (ν i)) fun i => reduced line (B i) := by
  poly [feas_pickReduced, P04.reduced]

/-- The test that follows Algorithm 5.5 in Algorithms 6.2 and 7.11. -/
private theorem ndTest (hB : Poly Γ B) (hs : Poly Γ s) (pre : ∀ i, (s i).real.Pre (re (B i))) :
    Poly Γ fun i => (s i).l < (P i).k ∧ (s i).real.ndl (re (B i)) ≤ (P i).γ := by
  poly [h.k, h.ndlTest hB hs pre]

private theorem gradient {j : Γ.ι → ℕ} (hB : Poly Γ B) (hs : Poly Γ s) (hx : Poly Γ x) (hj : Poly Γ j)
    (steps : Poly Γ fun i => (P i).js (s i).l) (shift : Poly Γ fun i => (P i).δ' (s i).l) :
    Feas Γ (fun i => (P i).estAns) fun i => gradient (B i) (s i) (x i) (j i) := by
  have hf := polyU_f hs
  have point : Poly Γ fun i => (j i / (P i).js (s i).l : ℚ) • x i := by poly
  refine .bind (.tab (by poly) (.bind (h.weaken.estG hB.weaken hs.weaken (h.weaken.ext₀ hs.weaken ?_))
    (.bind (h.weaken.weaken.estG hB.weaken⁺ hs.weaken⁺ (h.weaken.weaken.ext₀ hs.weaken⁺ ?_)) (by poly))))
    (by poly)
  all_goals
    simp only [Rat.cast_id]
    poly

variable {p : ∀ i, Op (P i).n (s i).f ℚ × ℕ}

private theorem update (hB : Poly Γ B) (hs : Poly Γ s) (hx : Poly Γ x) (hp : Poly Γ p)
    (hη : Poly Γ fun i => (P i).η (s i).l) (hC : ∀ i, (P i).Coarse) (hl : ∀ i, 1 ≤ (s i).l) :
    Feas Γ (fun i => (P i).ratAns (ν i)) fun i => update (B i) (s i) (x i) (p i) := by
  have hM := h.M
  have hf := polyU_f hs
  have steps : Poly Γ fun i => (P i).js (s i).l := by poly [Par.js]
  have shift : Poly Γ fun i => (P i).δ' (s i).l := by poly [Par.δ']
  have test : Poly (Γ.all fun i => Matrix (Fin (P i).n) (Fin (s i).f) ℚ) fun q =>
      (((P q.1).η (s q.1).l : ℚ) : ℝ) / 2 ≤ |frobIp (re q.2.1) (re (x q.1))| := by
    refine Poly.congr_iff (Γ := Γ.all _) (R := fun q => (P q.1).η (s q.1).l / 2 ≤ |vec q.2.1 ⬝ᵥ vec (x q.1)|)
      (by poly [vec]) fun q => ?_
    rw [← Rat.cast_le (K := ℝ)]
    simp [frobIp, vec, re, dotProduct]
  exact .bind (.inl (.collect (by poly)
    ((h.inv.bd.add (.const 1)).of_le fun i => Nat.succ_le_succ (js_le (hC i) (hl i)))
    (h.weaken.gradient hB.weaken hs.weaken hx.weaken .var steps.weaken shift.weaken)))
    (.bind (.inr (such.feas .var (by poly))) (by poly [vec, h.s]))

@[poly] private theorem probe (hν : PolyU Γ ν) (hB : Poly Γ B) (hs : Poly Γ s) (hx : Poly Γ x) (hp : Poly Γ p)
    (hC : ∀ i, (P i).Coarse) (hl : ∀ i, 1 ≤ (s i).l) :
    Feas Γ (fun i => (P i).ratAns (ν i)) fun i => probe (B i) (s i) (x i) (p i) := by
  have hf := polyU_f hs
  have hη : Poly Γ fun i => (P i).η (s i).l := h.η (by poly)
  have zero : Poly Γ fun i => (0 : Matrix (Fin (P i).n) (Fin (s i).f) ℚ) := by poly
  have move : Feas Γ (fun i => ratChoices (P i) (ν i)) fun i => moveAt (s i) (x i) :=
    feas_choose hν (State.noise.poly hs (by simp only [Rat.cast_id]; poly [h.κ]))
  have descent := feas_choose (Γ := Γ.all fun i => Matrix (Fin (P i).n) (Fin (s i).f) ℚ) (line := [5, 4]) hν.weaken
    (h.weaken.descend hB.weaken hs.weaken .var)
  poly [P04.probe, exitAt, h.estBoth hB hs zero, h.estBoth hB hs hx, h.update hB hs hx hp hη hC hl]
  exact such.feas (by poly) (by poly)

private theorem innerBody (hν : PolyU Γ ν) (hB : Poly Γ B) (hs : Poly Γ s) (hp : Poly Γ p) (hC : ∀ i, (P i).Coarse)
    (hl : ∀ i, 1 ≤ (s i).l) : Feas Γ (fun i => (P i).rungAns (ν i)) fun i => innerBody (B i) (s i) (p i) := by
  have hf := polyU_f hs
  have dichotomy := pickDich.feas h hν hf.toPoly hp.fst
  let ΓZ := Γ.all fun i => Matrix (Fin (s i).f) (Fin (s i).f) ℚ
  let Γx := Γ.all fun i => Matrix (Fin (P i).n) (Fin (s i).f) ℚ
  let ΓS := Γ.all fun i => Op (P i).n (s i).f ℚ
  have dual := pickDual.feas (Γ := ΓZ) h.weaken hν.weaken hf.toPoly.weaken hp.fst.weaken .var
  have scale := pickScale.feas (Γ := Γx) h.weaken hν.weaken hf.toPoly.weaken .var
  have probed := h.weaken.probe (Γ := Γx) hν.weaken hB.weaken hs.weaken .var hp.weaken (fun _ => hC _) fun _ => hl _
  have query : Poly ΓS fun q => (⟨(s q.1).f, (p q.1).1, q.2.1⟩ : Cand ℚ (P q.1).n) :=
    hf.toPoly.weaken.mk (hp.fst.weaken.mk .var)
  have drawn : Feas ΓS (fun q => candAns (P q.1) (ν q.1)) fun q =>
      Alg.ask (S := candSig ℚ (P q.1).n) ⟨(s q.1).f, (p q.1).1, q.2.1⟩ :=
    .ask query ((h.weaken.small_drawAns hν.bd.weaken query).option.mono fun _ _ ho v hv => (ho v hv).2)
  exact .step_bind hp (by poly)

end Told

/-! ## The loops for one basis of `Λ` -/

private theorem inv_of_reach {S : Interface} {σ α : Type} {ans : AllowedAnswers S} {ok : S.Query → Prop}
    {b : σ → Alg S (σ ⊕ α)} {I : σ → Prop} {O : α → Prop} {x y : σ} (reach : Alg.Reach ans b x y) (start : I x)
    (body : ∀ z, I z → (b z).Abides ans ok (Sum.elim I O)) : I y :=
  reach.inv start fun z _ hz out => (body z hz).sure _ out

/-- The text goes on according to whether `t` has returned a state. -/
private theorem bind_option {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {α γ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)] {t : ∀ i, Alg (S i) (Option (α i))}
    {k : ∀ i, Option (α i) → Alg (S i) (γ i)} (first : Feas Γ ans t) (none : Feas Γ ans fun i => k i none)
    (some : Feas (Γ.ext α fun i x => (t i).Out (ans i) (some x)) (fun p => ans p.1) fun p => k p.1 (some p.2.1)) :
    Feas Γ ans fun i => (t i).bind (k i) := by
  refine first.bind ?_
  enter o ho out
  exact .optionSplit (F := k) ho none.weakenSub (some.le (Ctx.Le.refl.ext.cut .var fun p => p.2.2 ▸ out p.1))

/-- The parameters, the precision and a basis of `Λ` that has passed step 1. -/
structure Ground (Γ : Ctx) (P : Γ.ι → Par) (a : Γ.ι → ℚ) (ν w : Γ.ι → ℕ)
    (B : ∀ i, Matrix (Fin (P i).n) (Fin (P i).n) ℚ) : Prop extends Told Γ P a where
  precision : PolyU Γ ν
  width : PBd Γ w
  basis : Poly Γ B
  frame : ∀ i, Frame (P i) (ν i) (w i) (B i)

namespace Ground

variable (h : Ground Γ P a ν w B)
include h

local_rules [weaken] Ground

private theorem small : Small Γ (fun i => State ℚ (P i).n) fun i => Tame (ν i) (w i) (B i) (P i).ops :=
  h.small_tame h.precision.bd h.width h.ops.bd h.basis fun i => (h.frame i).unit

/-- Algorithm 5.5. -/
private theorem explore (hθ : Poly Γ θ) (hs : Poly Γ s) (threshold : ∀ i, (P i).Threshold (θ i))
    (ht : ∀ i, t i + 2 * 2 ^ (P i).lg ≤ (P i).ops) (tame : ∀ i, Tame (ν i) (w i) (B i) (t i) (s i)) :
    Feas Γ (fun i => (P i).ratAns (ν i)) fun i => explore (θ i) (s i) := by
  let reach i := Alg.Reach ((P i).ratAns (ν i)) (exploreBody (θ i)) (s i, ⌊(P i).M ^ 9 / θ i⌋₊)
  have inv i p (r : reach i p) : ExploreInv (ν i) (w i) (B i) (θ i) (t i) (s i).l p :=
    inv_of_reach r (exploreInv_start (tame i)) fun _ => exploreBody_tame (h.frame i) (threshold i) (ht i)
  have reached : Small Γ _ reach := (h.small.prod (.nat_le h.inv.toPoly)).mono fun i p r =>
    ⟨(inv i p r).tame (threshold i) (ht i), (inv i p r).rounds.trans (threshold i).rounds_le⟩
  refine .resize_sure (.loop (by poly [h.M]) ?_ reached) h.small.option fun i => ?_
  · enter p hp r
    refine .step_bind hp (.ite (by poly) (.pure (.inr .none)) (.bind ?_ (by poly)))
    enter left
    exact h.exploreRound h.precision hθ hp.fst h.small (fun i => (inv _ _ (r i)).state.ready)
      fun i => (inv _ _ (r i)).stages (h.frame i) (threshold i) (ht i) (left i)
  · exact (explore_tame (h.frame i) (threshold i) (ht i) (tame i)).sure.mono fun _ out u hu =>
      (out u hu).state.mono (ht i)

/-- Steps 2 to 4 of Algorithm 6.2. -/
private theorem fineBody (hF : ∀ i, (P i).Fine) (hs : Poly Γ s) (inv : ∀ i, LevelInv (ν i) (w i) (B i) (s i)) :
    Feas Γ (fun i => (P i).ratAns (ν i)) fun i => fineBody (B i) (s i) := by
  have threshold (i) : (P i).Threshold ((P i).θf (s i).l) := (hF i).threshold (inv i).ready.one_le
  refine .step_bind hs (bind_option
    (h.explore (h.θf (by poly)) hs threshold (fun i => Nat.le_of_succ_le (inv i).explore_le) inv) (by poly) ?_)
  enter u hu out
  have pre (i) : (u i).real.Pre (re (B i)) :=
    (explore_keeps ratChoices_fine (threshold i) (inv i).ready (out i)).1.ready.toPre
  have gap : Poly Γ fun i => (P i).θf ((u i).l - 1) := h.θf (by poly)
  let Γx := Γ.all fun i => Matrix (Fin (P i).n) (Fin (u i).f) ℚ
  have estimates := h.toTold.weaken.estBoth (Γ := Γx) h.basis.weaken hu.weaken .var
  have descent := feas_choose (Γ := Γx) (line := [5, 4]) h.precision.weaken
    (h.toTold.weaken.descend h.basis.weaken hu.weaken .var)
  poly [h.toTold.ndTest h.basis hu pre, h.points (polyU_f hu)]
  exact such.feas .var (by poly)

private theorem fineLoop (hF : ∀ i, (P i).Fine) (hs : Poly Γ s) (start : ∀ i, LevelInv (ν i) (w i) (B i) (s i)) :
    Feas Γ (fun i => (P i).ratAns (ν i)) fun i => .loop (P04.fineBody (B i)) (s i) := by
  have inv i u (r : Alg.Reach _ (P04.fineBody (B i)) (s i) u) : LevelInv (ν i) (w i) (B i) u :=
    inv_of_reach r (start i) fun _ => fineBody_tame (hF i) (h.frame i)
  exact .loop hs (by poly [fineBody]) (h.small.mono fun i u r => (inv i u r).tame)

variable (hC : ∀ i, (P i).Coarse)
include hC

private theorem innerLoop (hs : Poly Γ s) (ht : ∀ i, t i + 1 ≤ (P i).ops)
    (tame : ∀ i, Tame (ν i) (w i) (B i) (t i) (s i)) (adm : ∀ i, (P i).Adm (s i).fam (re (s i).H)) :
    Feas Γ (fun i => (P i).rungAns (ν i)) fun i => .loop (innerBody (B i) (s i)) (0, 0) := by
  have inv i p (r : Alg.Reach _ (innerBody (B i) (s i)) (0, 0) p) : InnerInv (P i) p :=
    inv_of_reach r innerInv_start fun _ => innerBody_tame (hC i) (h.frame i) (ht i) (tame i) (adm i)
  have hf := polyU_f hs
  refine .loop (by poly [h.n]) ?_ ((h.small_inner hf).mono inv)
  exact h.toTold.weaken.innerBody h.precision.weaken h.basis.weaken hs.weaken .var (fun _ => hC _)
    fun _ => (tame _).ready.one_le

private theorem rungBody {l : Γ.ι → ℕ} {p : ∀ i, State ℚ (P i).n × ℕ} (hp : Poly Γ p)
    (ht : ∀ i, t i + (P i).levelOps ≤ (P i).ops) (inv : ∀ i, RungInv (ν i) (w i) (B i) (t i) (l i) (p i)) :
    Feas Γ (fun i => (P i).rungAns (ν i)) fun i => rungBody (B i) (p i) := by
  have threshold (i) : (P i).Threshold ((P i).θc (p i).1.l) :=
    ((hC i).threshold (inv i).state.ready.one_le).1
  have ops_le (i) := ((inv i).ops_le (hC i)).trans (ht i)
  refine .step_bind hp (bind_option (.inl (h.explore (h.θc (by poly)) hp.fst threshold
    (fun i => Nat.le_of_succ_le (ops_le i)) fun i => (inv i).state)) (by poly) ?_)
  enter u hu out
  have explored (i) := (explore_tame (h.frame i) (threshold i) (Nat.le_of_succ_le (ops_le i)) (inv i).state).sure _
    (Alg.out_inl.1 (out i)) _ rfl
  have inner := h.innerLoop hC hu ops_le (fun i => (explored i).state) fun i => (explored i).adm
  poly [h.toTold.ndTest h.basis hu fun i => (explored i).state.ready.toPre, h.W]

/-- Algorithm 7.11. -/
private theorem rung (hs : Poly Γ s) (level : ∀ i, LevelInv (ν i) (w i) (B i) (s i)) :
    Feas Γ (fun i => (P i).rungAns (ν i)) fun i => rung (B i) (s i) := by
  have inv i p (r : Alg.Reach _ (P04.rungBody (B i)) (s i, 0) p) : RungInv (ν i) (w i) (B i) _ (s i).l p :=
    inv_of_reach r (rungInv_start (level i)) fun _ =>
      rungBody_tame (hC i) (h.frame i) (level i).le_ops
  refine .loop (by poly) (h.weaken.rungBody (fun _ => hC _) .var (fun _ => (level _).le_ops) fun p => inv _ _ p.2.2)
    ((h.small.prod (.nat_le h.inv.toPoly)).mono fun i p r => ?_)
  have ops_le := ((inv i p r).ops_le (hC i)).trans (level i).le_ops
  exact ⟨(inv i p r).state.mono (by omega), ((inv i p r).moves_lt (hC i)).le⟩

private theorem levelLoop (hs : Poly Γ s) (start : ∀ i, LevelInv (ν i) (w i) (B i) (s i)) :
    Feas Γ (fun i => (P i).rungAns (ν i)) fun i => .loop (levelBody (B i)) (s i) := by
  have level i u (r : Alg.Reach _ (levelBody (B i)) (s i) u) : LevelInv (ν i) (w i) (B i) u :=
    inv_of_reach r (start i) fun _ => levelBody_tame (hC i) (h.frame i)
  refine .loop hs ?_ (h.small.mono fun i u r => (level i u r).tame)
  enter u hu reached
  have rung := h.rung hC hu fun i => level i _ (reached i)
  exact .step_bind hu (.bind rung (by poly [h.n, h.basis]))

end Ground

/-! ## Algorithms 6.2 and 7.14 -/

/-- The test in step 1 of Algorithms 6.2 and 7.14, for a reduced basis `B`. -/
private theorem step_one {line} {p : ∀ i, Matrix (Fin (P i).n) (Fin (P i).n) ℚ × ℕ} (h : Told Γ P a) (hν : PolyU Γ ν)
    (hβ : PolyU Γ β) (hB : Poly Γ B) (room : ∀ i, (P i).Room (ν i) ((P i).wide (β i)))
    (inv : ∀ i, BaseInv (P i) (ν i) (β i) (L i) (c₀ i) (p i))
    (reduces : ∀ i, (reduced line (p i).1).Out (ratChoices (P i) (ν i)) (B i)) :
    (Poly Γ fun i => ¬(P i).Long (re (B i))) ∧ Ground (Γ.sub fun i => ¬¬(P i).Long (re (B i))) (fun i => P i.1)
      (fun i => a i.1) (fun i => ν i.1) (fun i => (P i.1).wide (β i.1)) fun i => B i.1 := by
  have unit (i) : IsUnit (B i).det :=
    (isUnit_det_map_iff _).1 ((reduced_spec ratChoices_fine (inv i).unit).sure _ (reduces i)).1
  exact ⟨(h.long hB unit).not, h.le Ctx.Le.refl.sub, hν.weakenSub, (h.wide hβ).bd.weakenSub, hB.weakenSub,
    fun i => (((inv _).reduced (room _)).sure _ (reduces _)).2 (not_not.1 i.2)⟩

private theorem feas_coarseBody {p : ∀ i, Matrix (Fin (P i).n) (Fin (P i).n) ℚ × ℕ} (h : Told Γ P a) (hν : PolyU Γ ν)
    (hβ : PolyU Γ β) (hp : Poly Γ p) (hC : ∀ i, (P i).Coarse) (room : ∀ i, (P i).Room (ν i) ((P i).wide (β i)))
    (inv : ∀ i, BaseInv (P i) (ν i) (β i) (L i) (c₀ i) (p i)) :
    Feas Γ (fun i => (P i).rungAns (ν i)) fun i => coarseBody (p i) := by
  have round : Feas Γ (fun i => (P i).rungAns (ν i)) fun i => iteration (p i).1 := by
    refine .bind (.inl (.inr (h.reduced hp.fst))) ?_
    obtain ⟨test, ground⟩ := step_one
      (Γ := Γ.ext _ fun i => (reduced [7, 14, 1, 1] (p i).1).inr.inl.Out ((P i).rungAns (ν i)))
      h.weaken hν.weaken hβ.weaken .var (fun _ => room _) (fun _ => inv _)
      fun q => Alg.out_inr.1 (Alg.out_inl.1 q.2.2)
    refine .whether test (.pure (.inl (.const true)))
      (.bind (.inl (.inr (feas_choose ground.precision ground.top)))
        (ground.weaken.levelLoop (fun _ => hC _) .var fun q => ?_))
    exact (levelInv_top (ground.frame _)).sure _ (Alg.out_inr.1 (Alg.out_inl.1 q.2.2))
  exact .step_bind hp (by poly)

/-- The input of the machines, of at most `β` bits. -/
structure Input (Γ : Ctx) (P : Γ.ι → Par) (a d : Γ.ι → ℚ) (β : Γ.ι → ℕ)
    (L : ∀ i, Matrix (Fin (P i).n) (Fin (P i).n) ℚ) : Prop extends Told Γ P a where
  basis : Poly Γ L
  dist : Poly Γ d
  bits : PolyU Γ β
  precision : PolyU Γ fun i => (P i).prec (β i)
  posed : ∀ i, (P i).Posed (a i) (β i) (L i) (d i)

local_rules [le] Input

/-- The count of Theorem 7.15, for the answers of the machine. -/
theorem Par.Posed.coarseText_events {P : Par} {a d β L} (h : P.Posed a β L d) (hC : P.Coarse) :
    (coarseText L d).events (.on (P.rungAns (P.prec β))) ≤ (2 ^ P.lg : ℕ) := by
  refine (Alg.events_mono ?_).trans
    (((thm_coarse (h.room.setting hC) h.unit_re h.pos_re).1 P.estAns).trans_eq (by simp))
  rintro (q | x) _ o
  exacts [Laws.ans_on.1 o, fun v hv => (Laws.ans_on.1 o v hv).1]

variable (h : Input Γ P a d β L)
include h

private theorem Input.scaled : Poly Γ fun i => (d i)⁻¹ • L i := by poly [h.basis, h.dist]

theorem timed_fine (hF : ∀ i, (P i).Fine) :
    Brisk Γ (fun i => (P i).ratAns ((P i).prec (β i))) fun i => fine (L i) (d i) := by
  refine Feas.brisk ?_ ⟨_, h.inv.bd, fun i => ?few⟩
  case few =>
    obtain ⟨few, -⟩ := thm_fine (h.posed i).ok (hF i) ratChoices_fine (h.posed i).unit_re (h.posed i).pos_re
    exact (few _).trans_eq (by simp)
  refine .bind (.inr (h.reduced h.scaled)) ?_
  obtain ⟨test, ground⟩ := step_one
    (Γ := Γ.ext _ fun i => (reduced [6, 2, 1, 1] ((d i)⁻¹ • L i)).inr.Out ((P i).ratAns ((P i).prec (β i))))
    h.toTold.weaken h.precision.weaken h.bits.weaken .var (fun _ => (h.posed _).room)
    (fun _ => (h.posed _).base) fun q => Alg.out_inr.1 q.2.2
  refine .whether test (.pure (.const true))
    (.bind (.inr (feas_choose ground.precision ground.top)) (ground.weaken.fineLoop (fun _ => hF _) .var fun q => ?_))
  exact (levelInv_top (ground.frame _)).sure _ (Alg.out_inr.1 q.2.2)

theorem timed_coarse (hC : ∀ i, (P i).Coarse) :
    Brisk Γ (fun i => (P i).rungAns ((P i).prec (β i))) fun i => coarseText (L i) (d i) := by
  have hν := h.precision
  have inv i p (r : Alg.Reach _ coarseBody _ p) : BaseInv (P i) _ (β i) _ _ p :=
    inv_of_reach r (h.posed i).base fun _ => coarseBody_tame (h.posed i).room (hC i)
  refine Feas.brisk ?_ ⟨_, h.inv.bd, fun i => ((h.posed i).coarseText_events (hC i)).trans_eq (by simp)⟩
  refine .loop (h.scaled.mk (by poly [h.hh])) ?_ ((h.small_base hν.bd h.bits.bd h.scaled.leafCount).mono inv)
  exact feas_coarseBody h.toTold.weaken hν.weaken h.bits.weaken .var (fun _ => hC _) (fun _ => (h.posed _).room)
    fun p => inv _ _ p.2.2

end QL.P04
