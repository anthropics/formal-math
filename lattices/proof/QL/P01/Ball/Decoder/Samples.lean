/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Ball.Decoder.Mass
public import QL.Quantum.Built.Prepare.Regev.Uniform
import QL.P01.LongCircuits.Draws
import QL.P01.Sampler.Sizes
import QL.Algo.Lattice.Rat.Reduce
public import QL.P01.Decoder.Lattices
public import QLStatement.P01.Lemmas.Circuits.Wide
import QL.Num.Interval.Tactic

/-! # Sampling with a list decoder (Construction 28.3, Proposition 28.4) -/

public section

namespace QL.Ball

open Matrix QL.Ket QL.Regev QL.Decoder QL.Sampler

private theorem least_eq {α : Type} {f : α → ℚ} {l : List α} {z : α} (hz : z ∈ l) (h : ∀ z' ∈ l, z' ≠ z → f z < f z') :
    {z | z ∈ l ∧ ∀ z' ∈ l, f z ≤ f z'} = {z} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨⟨hz, fun z' hz' => (eq_or_ne z' z).elim (fun e => e ▸ le_rfl)
    fun e => (h z' hz' e).le⟩, fun z' hz' => by_contra fun e => (h z' hz'.1 e).not_ge (hz'.2 z hz)⟩

/-- PAPER. Construction 28.3: the output is `z` if and only if `z` is the only element of least norm. -/
theorem nearest_eq_some_iff {m : ℕ} {H : Matrix (Fin m) (Fin m) ℚ} {l : List (Fin m → ℚ)} {z : Fin m → ℚ} :
    nearest H l = some z ↔ {z | z ∈ l ∧ ∀ z' ∈ l, quad H z ≤ quad H z'} = {z} := by
  have key {w} (h : nearest H l = some w) := least_eq (List.mem_of_find?_eq_some h)
    (of_decide_eq_true (List.find?_some (p := fun z => decide (∀ z' ∈ l, z' ≠ z → quad H z < quad H z')) h))
  refine ⟨key, fun h => ?_⟩
  obtain ⟨⟨member, least⟩, unique⟩ := Set.eq_singleton_iff_unique_mem.1 h
  rcases e : nearest H l with _ | w
  · refine absurd (decide_eq_true fun z' hz' ne => lt_of_not_ge fun le => ne ?_) (List.find?_eq_none.1 e z member)
    exact unique z' ⟨hz', fun y hy => le.trans (least y hy)⟩
  · rw [Set.singleton_injective ((key e).symm.trans h)]

private theorem poly_least {Γ : Ctx} {m : Γ.ι → ℕ} {L : ∀ i, List ((Fin (m i) → ℚ) × ℚ)} (hL : Poly Γ L) :
    Poly Γ fun i => ((L i).find? fun p => ∀ p' ∈ L i, p'.1 ≠ p.1 → p.2 < p'.2).map Prod.fst := by
  poly

/-- The norm of each member is computed once. -/
theorem _root_.QL.Poly.nearest {Γ : Ctx} {m : Γ.ι → ℕ} {H : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ}
    {l : ∀ i, List (Fin (m i) → ℚ)} (hH : Poly Γ H) (hl : Poly Γ l) : Poly Γ fun i => nearest (H i) (l i) :=
  have normed : Poly Γ fun i => (l i).map fun z => (z, quad (H i) z) :=
    hl.list_map (Poly.var.mk (hH.weaken.quad .var))
  normed.share fun normed => (poly_least normed).congr fun _ => by
    simp [Ball.nearest, List.find?_map, Function.comp_def]

private theorem errors_add {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (ϱ : ℚ) (t : Fin m → ℚ) (y : Fin m → ℤ) :
    errors G ϱ (t + fun i => (y i : ℚ)) = errors G ϱ t :=
  Set.ext fun _ => and_congr_left' ⟨fun ⟨w, e⟩ => ⟨y + w, e.trans (by ext; simp [ratV, add_assoc])⟩,
    fun ⟨w, e⟩ => ⟨w - y, e.trans (by ext; simp [ratV])⟩⟩

/-- The register of `u` bits a coordinate holds `w z` for the point `z`; this is `M z`, `M = 2 ^ l`, for all `z ∈ L`
with `b(z, z) ≤ 1`. -/
@[expose] def Holds {m u : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (l : ℕ) (w : (Fin m → ℚ) → Words m u) : Prop :=
  ∀ x : Fin m → ℤ, quad (ratM G) (fun i => (x i : ℚ) / 2 ^ l) ≤ 1 → (w fun i => (x i : ℚ) / 2 ^ l).val = x

theorem holds_red {m l u : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} (hG : Matrix.PosDef G) (hu : l + m * leafCount G + 2 ≤ u) :
    Holds G l (u := u) fun z => residueOf _ fun i => (2 ^ l * z i).num := fun x hx => by
  simpa [mul_div_cancel₀] using Words.val_red fun i => (abs_coord_lt hG hx i).trans_le (pow_le_pow_right₀ one_le_two hu)

namespace Wide

variable (q : Wide)

/-- The hypotheses of Proposition 28.4, and the register of `z` holds all `z` with `b(z, z) ≤ 1`. -/
structure Valid : Prop extends IntLat.IsWideDraw q where
  room : q.m * leafCount q.G + 2 ≤ q.room

/-- (Width for radius `ϱ`) is the hypothesis of Lemma 28.2 for `x = 14 log(2/ε)`. -/
theorem widthFor_iff : WidthFor (realM q.G) (q.H.map (↑)) q.ϱ √q.sSq (14 * Real.log (2 / q.ε)) ↔
    let A : Matrix _ _ ℝ := (q.H⁻¹ * q.G.map (↑) : Matrix _ _ ℚ).map (↑)
    √A.trace + √(28 * Real.log (2 / q.ε) * sSup (spectrum ℝ A)) ≤ q.ϱ * √(8 * Real.pi) * √q.sSq := by
  rw [IntLat.quotient_eq, WidthFor, topEigen, ← mul_assoc, show 2 * 14 = (28 : ℝ) by norm_num]
  rfl

/-- For each coset of `Λ` in `L` the distribution of the output of a circuit `𝒞₀`. -/
abbrev Lister : Type := Words q.m q.step.log → PMF (List (Fin q.m → ℚ))

variable (C₀ : q.Lister)

/-- The circuit `𝒞` of Construction 28.3; its output `z` is held as `M z`. -/
@[expose] noncomputable def kernel : q.step.Kernel := fun t => ((C₀ t).map (nearest q.H)).map (Option.map q.step.scale)

/-- For every coset, `𝒞₀` returns with probability at least `1 - ε²/2⁸` the set of its elements `z` with `b(z, z) ≤
ϱ²`. -/
@[expose] def Finds : Prop :=
  ∀ t, 1 - (q.ε : ℝ) ^ 2 / 2 ^ 8 ≤ (C₀ t).prob {l | ∀ z, z ∈ l ↔ z ∈ errors q.G q.ϱ (q.step.target t)}

/-- Proposition 28.4: the distribution `step.law` is `D_{Λ*,s,c}` on the integers `⟨y, e_i⟩`. -/
theorem law_eq (hH : q.H.PosDef) (hs : 0 < q.sSq) {c : Fin q.m → ℝ} (hc : q.H.map (↑) *ᵥ c = fun i => (q.c i : ℝ)) :
    q.step.law = (widthLaw (q.H.map (↑)) √q.sSq c).map ints := by
  have hs : (0 : ℝ) < q.sSq := Rat.cast_pos.2 hs
  rw [map_ints_widthLaw (H := q.H.map (↑)) (posDef_map_ratCast_iff.2 hH) (Real.sqrt_pos.2 hs), Real.sq_sqrt hs.le, hc,
    Step.law]
  congr 1
  ext
  simp

variable {q C₀} (h : q.Valid)
include h

theorem Valid.step : q.step.Valid :=
  ⟨⟨h.posDef.smul h.width_pos, h.eps.1, h.eps.2, h.bits⟩, h.rank⟩

omit h in
/-- If `𝒞₀` returns the elements of the coset with `b(z, z) ≤ ϱ²`, then `𝒞` returns the one that is shorter than all
others. -/
private theorem nearest_eq {z : Fin q.m → ℚ} {l} (hl : ∀ z', z' ∈ l ↔ z' ∈ errors q.G q.ϱ z)
    (hb : quad (ratM q.G) z ≤ q.ϱ ^ 2) (hy : ∀ y : Fin q.m → ℤ, y ≠ 0 → quad q.H z < quad q.H (z - ratV y)) :
    nearest q.H l = some z := by
  refine nearest_eq_some_iff.2 (least_eq ((hl z).2 ⟨⟨0, by ext; simp⟩, hb⟩) fun z' hz' ne => ?_)
  obtain ⟨⟨y, rfl⟩, -⟩ := (hl z').1 hz'
  convert hy (-y) fun h0 => ne (by ext; simp [neg_eq_zero.1 h0]) using 2
  ext
  simp [ratV]

omit h in
/-- Proof of 28.4: `x = 14 log(2/ε) ≥ 14 log 4 ≥ 18`, `e^(-x/4) = (ε/2)^(7/2) ≤ ε²/2⁵`, `e^(-x) = (ε/2)^14 ≤ ε²/2²⁶`. -/
private theorem exponent_bounds {ε : ℝ} (pos : 0 < ε) (le : ε ≤ 1 / 2) : let x := 14 * Real.log (2 / ε)
    18 ≤ x ∧ Real.exp (-x / 4) ≤ ε ^ 2 / 2 ^ 5 ∧ Real.exp (-x) ≤ ε ^ 2 / 2 ^ 26 := by
  intro x
  have power (t : ℝ) : Real.exp (-(t * Real.log (2 / ε))) = (ε / 2) ^ t := by
    rw [← mul_neg, ← Real.log_inv, inv_div, Real.rpow_def_of_pos (by positivity), mul_comm]
  have half_le : ε / 2 ≤ 1 / 4 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · calc (18 : ℝ) ≤ 14 * Real.log 4 := by interval
      _ ≤ x := by
          unfold x
          gcongr
          rw [le_div_iff₀ pos]
          linarith
  · calc Real.exp (-x / 4) = (ε / 2) ^ (7 / 2 : ℝ) := (congrArg _ (by ring)).trans (power _)
      _ = (ε / 2) ^ 2 * (ε / 2) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
          norm_num
      _ ≤ (ε / 2) ^ 2 * (1 / 4) ^ (3 / 2 : ℝ) := by gcongr
      _ = ε ^ 2 / 2 ^ 5 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
          ring
  · calc Real.exp (-x) = (ε / 2) ^ 2 * (ε / 2) ^ 12 := by rw [← pow_add, ← Real.rpow_natCast]; exact power 14
      _ ≤ (ε / 2) ^ 2 * (1 / 4) ^ 12 := by gcongr
      _ = ε ^ 2 / 2 ^ 26 := by ring

/-- Proof of 28.4: if `b(z, z) < ϱ²` and `‖z‖ < ‖z - y‖` for all `y ∈ Λ ∖ 0`, then `𝒞` returns `z` whenever `𝒞₀` returns
its set. -/
private theorem Valid.le_pr_nearest {z : Fin q.m → ℚ} {μ : PMF (List (Fin q.m → ℚ))} {δ : ℝ}
    (finds : 1 - δ ≤ μ.prob {l | ∀ z', z' ∈ l ↔ z' ∈ errors q.G q.ϱ z})
    (inside : quad (realM q.G) (fun i => (z i : ℝ)) < (q.ϱ : ℝ) ^ 2)
    (nearer : ∀ y : Fin q.m → ℤ, y ≠ 0 →
      quad (q.H.map (↑)) (fun i => (z i : ℝ)) < quad (q.H.map (↑)) ((fun i => (z i : ℝ)) - fun i => (y i : ℝ))) :
    quad (ratM q.G) z ≤ 1 ∧ 1 - δ ≤ μ.prob {l | nearest q.H l = some z} := by
  have short : quad (ratM q.G) z ≤ q.ϱ ^ 2 :=
    (Rat.cast_le (K := ℝ)).1 ((quad_map (Rat.castHom ℝ) _ z).ge.trans (inside.le.trans_eq (Rat.cast_pow ..).symm))
  refine ⟨short.trans (pow_le_one₀ (by linarith [h.radius.1]) h.radius.2),
    finds.trans (PMF.pr_mono _ fun l hl => nearest_eq hl short fun y hy => ?_)⟩
  rw [← Rat.cast_lt (K := ℝ), ← eq_ratCast (Rat.castHom ℝ), ← eq_ratCast (Rat.castHom ℝ), ← quad_map, ← quad_map,
    map_sub]
  exact nearer y hy

/-- The hypotheses of Proposition B.2 hold, and `2 δ_𝒞 + 3 δ_Λ ≤ ε²/4`, for any `M`: `μ x` is the distribution of the
output of `𝒞₀` on the coset of `z = x / M`, and `P x` is `P(z)`. -/
private theorem Valid.errors_le {M : ℕ} [NeZero M] {μ : (Fin q.m → ℤ) → PMF (List (Fin q.m → ℚ))}
    (hμ : ∀ x, 1 - (q.ε : ℝ) ^ 2 / 2 ^ 8 ≤ (μ x).prob {l | ∀ z, z ∈ l ↔ z ∈ errors q.G q.ϱ fun i => (x i : ℚ) / M})
    {P : (Fin q.m → ℤ) → ℝ} (hP₀ : ∀ x, 0 ≤ P x) (hP₁ : ∀ x, quad (ratM q.G) (fun i => (x i : ℚ) / M) ≤ 1 →
      (μ x).prob {l | nearest q.H l = some fun i => (x i : ℚ) / M} ≤ P x) :
    ∑' x, (1 - P x) * (fineLaw M q.step.gramR).real x ≤ 1 / 2 ∧ q.step.mass ≤ 1 / 3 ∧
      2 * ∑' x, (1 - P x) * (fineLaw M q.step.gramR).real x + 3 * q.step.mass ≤ (q.ε : ℝ) ^ 2 / 4 := by
  have eps_pos : (0 : ℝ) < q.ε := Rat.cast_pos.2 h.eps.1
  have eps_le : (q.ε : ℝ) ≤ 1 / 2 := by simpa using Rat.cast_le (K := ℝ).2 h.eps.2
  have width_pos : 0 < √(q.sSq : ℝ) := Real.sqrt_pos.2 (Rat.cast_pos.2 h.width_pos)
  have hH : (q.H.map (Rat.cast : ℚ → ℝ)).PosDef := posDef_map_ratCast_iff.2 h.posDef
  have width := q.widthFor_iff.2 h.width
  obtain ⟨large, quarter_le, whole_le⟩ := exponent_bounds eps_pos eps_le
  let basis : Matrix (Fin q.m) (Fin q.m) ℝ := (M : ℝ)⁻¹ • 1
  have det : basis.det ≠ 0 := by simp [basis, NeZero.ne M]
  have point (x : Fin q.m → ℤ) : (basis *ᵥ fun i => (x i : ℝ)) = fun i => (((x i : ℚ) / M : ℚ) : ℝ) := by
    ext
    simp [basis, smul_mulVec, div_eq_inv_mul]
  have gram : q.step.gramR = √q.sSq ^ 2 • q.H.map (↑) := by ext; simp [h.width_pos.le]
  have fine : fineLaw M q.step.gramR = formLaw ((2 * √q.sSq) ^ 2 • (basisᵀ * q.H.map (↑) * basis)) 0 := by
    simp only [basis, gram, fineLaw, transpose_smul, transpose_one, Matrix.mul_smul, smul_mul, Matrix.mul_one,
      Matrix.one_mul, smul_smul]
    congr 2
    ring
  have mass_le : q.step.mass ≤ Real.exp (-(14 * Real.log (2 / q.ε)) / 4) := by
    rw [Step.mass, gram]
    exact width.mass h.form hH width_pos (mod_cast h.radius.2) large
  have ball := width.ball h.form hH width_pos (by simpa using Rat.cast_le (K := ℝ).2 h.radius.1) large det
  have nearer := pr_nearer_le hH width_pos det
  rw [← fine] at ball nearer
  rw [← gram, ← Step.mass] at nearer
  have miss_le : ∑' x, (1 - P x) * (fineLaw M q.step.gramR).real x ≤
      (q.ε : ℝ) ^ 2 / 2 ^ 8 + (Real.exp (-(14 * Real.log (2 / q.ε))) + q.step.mass) := by
    refine (tsum_miss_le _ hP₀ (by positivity) fun x good => ?_).trans
      (add_le_add_right ((PMF.pr_union_le ..).trans (add_le_add ball nearer)) _)
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_exists, not_and, point] at good
    obtain ⟨held, returned⟩ := h.le_pr_nearest (hμ x) good.1 good.2
    exact returned.trans (hP₁ x held)
  have sum_lt : 2 * ∑' x, (1 - P x) * (fineLaw M q.step.gramR).real x + 3 * q.step.mass < (q.ε : ℝ) ^ 2 / 4 :=
    calc _ ≤ (1 / 2 ^ 7 + 1 / 2 ^ 25 + 5 * (1 / 2 ^ 5)) * (q.ε : ℝ) ^ 2 := by linarith
      _ < _ := by linarith [pow_pos eps_pos 2]
  have sixteenth : (q.ε : ℝ) ^ 2 / 4 ≤ 1 / 16 := by linarith [pow_le_pow_left₀ eps_pos.le eps_le 2]
  exact ⟨by linarith, by linarith, sum_lt.le⟩

omit h in
/-- PAPER. Proposition 28.4: the data of Construction B.1 have polynomially many bits; `β₁` may be `4 (β + 1)²`. -/
theorem bitlen_step_le (q : Wide) {β : ℕ} (h : leafCount (q.H, q.c, q.sSq, q.ε) ≤ β) :
    leafCount (q.sSq • q.H, q.c, q.ε) ≤ 4 * (β + 1) ^ 2 := by
  change leafCount q.H + (leafCount q.c + (leafCount q.sSq + leafCount q.ε)) ≤ β at h
  have : leafCount (q.sSq • q.H) ≤ leafCount q.H * (4 * leafCount q.sSq + 3 + 1) :=
    leafCount_fun_le_mul (f := q.H) (g := q.sSq • q.H) fun i => leafCount_fun_le_mul fun j => by
      have := leafCount_rat_mul_lt q.sSq (q.H i j)
      have : 0 < leafCount (q.H i j) := BinaryTree.size_pos _
      have : 0 < leafCount q.sSq := BinaryTree.size_pos _
      change leafCount (q.sSq * q.H i j) ≤ _
      rcases max_choice (leafCount q.sSq) (leafCount (q.H i j)) with e | e <;> nlinarith
  change leafCount (q.sSq • q.H) + (leafCount q.c + leafCount q.ε) ≤ _
  nlinarith [Nat.mul_le_mul (show leafCount q.H ≤ β by omega) (show 4 * leafCount q.sSq + 3 + 1 ≤ 4 * β + 4 by omega)]

/-- The errors in the proof of Proposition 28.4. The coset of `z = x / M` is `red M x`. -/
theorem Valid.rare (hC : q.Finds C₀) : q.step.Rare (q.kernel C₀) := by
  have finds (x : Fin q.m → ℤ) : 1 - (q.ε : ℝ) ^ 2 / 2 ^ 8 ≤
      (C₀ (residueOf _ x)).prob {l | ∀ z, z ∈ l ↔ z ∈ errors q.G q.ϱ fun i => (x i : ℚ) / 2 ^ q.step.log} := by
    rw [q.step.div_eq_target_add x, errors_add]
    exact hC _
  have holds : Holds q.G q.step.log q.step.scale := holds_red h.form (by simpa [Step.errBits, add_assoc] using h.room)
  obtain ⟨miss_le, mass_le, sum_le⟩ := h.errors_le (M := 2 ^ q.step.log) (μ := fun x => C₀ (residueOf _ x))
    (by exact_mod_cast finds) (P := q.step.success (q.kernel C₀)) (fun _ => PMF.pr_nonneg ..) fun x hx => by
      simp only [Size.success, success, kernel, PMF.pr_map]
      push_cast at hx ⊢
      exact PMF.pr_mono _ fun l (hl : _ = _) => by simp [hl, holds x hx]
  exact ⟨miss_le, mass_le, sum_le⟩

end Wide

end QL.Ball
