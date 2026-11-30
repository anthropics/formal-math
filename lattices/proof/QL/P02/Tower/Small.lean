/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Programs.StoppedAfter
public import QL.P02.Tower.Prop
public import QL.Run.Texts.Compose
public import QL.Close.Words.Shapes
public import QL.P02.PartOne.TheoremA
import QL.Num.Logs.Basic
import QL.Run.Texts.Repeat
import QL.Prob.Test.Solvers
import QL.P02.CoinsTime.Sis
import QL.Algo.Lattice.Basis.Solve
import QL.Algo.Lattice.Basis.Poly
import QL.Close.Short.ToPoly
import QL.P02.PartOne.Time
import QL.Text.Alg.Law.Weights
public import QL.Num.Round.Log
public import QL.Prob.Tail.Trials
import QL.Run.Texts.BriskCosts
import QL.Data.ZModule.Vectors

/-! # Paper 2, Theorem 11.1: an oracle for each divisor of `q`; success probability and running time -/

public section

namespace QL.P02

open Real Matrix Common Alg End
open Draw (unifApx)

/-! ## Exact uniform choices and random bits -/

section
variable {I α : Type} {O : I → Type}

instance : HasCoins (Exact I O) where
  event _ := trivial
  events _ _ := wp_ask_le ..

private theorem sure_coined_unif {ans} (p a : ℕ) :
    ((Draw.unif (max a 1) p).coined : Alg (Ask I O) ℕ).Sure ans (· ≤ a) := .coined fun x o => by
  have lt : x < max a 1 := Draw.sure_unif (le_max_right ..) x o
  omega

private theorem uniformBelow_max (a : ℕ) : uniformBelow (max a 1) = uniformBelow a := by
  obtain _ | a := a
  exacts [rfl, congrArg uniformBelow (max_eq_left (Nat.le_add_left 1 a))]

variable [∀ x, Enc (O x)] {bd : I → ℕ} {L : OracleClass I O} {t : Alg (Exact I O) α}

/-- The laws of the calls. -/
@[expose] noncomputable def choiceLaws (bd : I → ℕ) (L : OracleClass I O) : Laws (Exact I O) :=
  (askLaws bd L).add (.one (S := exactSig) uniformBelow)

/-- What holds of every answer. -/
@[expose] def choiceAns (bd : I → ℕ) : AllowedAnswers (Exact I O) := (askAns bd).add (S' := exactSig) fun a x => x ≤ a

theorem fair_exact : Fair (choiceLaws bd L) := fun _ => .ask rfl

theorem dist_choose (a : ℕ) : (choose a).Dist (choiceLaws bd L) (uniformBelow a) := .ask rfl

/-- P02, proof of Theorem 11.1: by Fact A.1 (c), random bits in place of exact uniform choices raise the probability of
an event by at most `l 2^(-p)` in a run of at most `l` steps. -/
theorem prob_toBits {𝒪 : RandomFunction I O} {l p : ℕ} (steps : t.events (.on (choiceAns bd)) ≤ l) (P) :
    (toBits p t).prob (askLaws bd 𝒪.spec) P ≤ t.prob (choiceLaws bd 𝒪.spec) P + .ofReal (l * 2⁻¹ ^ p) := by
  let law (κ : ℕ → PMF ℕ) : ∀ q : (Exact I O).Query, PMF ((Exact I O).Answer q) := fun
    | .inl (.inl n) => .uniformOfFintype (Fin n → Bool)
    | .inl (.inr x) => 𝒪.clip bd x
    | .inr a => κ a
  have laws (κ) : (askLaws bd 𝒪.spec).add (.one (S := exactSig) κ) = .one (law κ) := by
    rw [askLaws_spec]
    ext1 ((_ | _) | _) <;> rfl
  have sound {κ} (le : ∀ a, ∀ x ∈ (κ a).support, x ≤ a) : ∀ q x, (Laws.one (law κ)).ans q x → choiceAns bd q x := by
    rw [← laws]
    rintro (q | a) x ⟨μ, hμ, hx⟩
    exacts [askAns_of_laws q x ⟨μ, hμ, hx⟩, le a x (hμ ▸ hx)]
  have draw (a : ℕ) := (Draw.dist_unif (max a 1) p).coined (fair_ask (bd := bd) (L := 𝒪.spec))
  obtain ⟨μ, exact⟩ : ∃ μ, t.Dist (.one (law uniformBelow)) μ := by
    refine exists_dist (ne_top_of_le_ne_top (ENNReal.natCast_ne_top l) ((wp_mono_laws (fun _ => le_rfl) zero_le_one
      le_rfl).trans ((events_mono (sound fun a x hx => ?_)).trans steps)))
    obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    omega
  have costs : Costs (choiceAns bd) ⊤ 1 1 t l ⊤ :=
    .of_wp ⟨fun _ _ => trivial, fun _ _ => trivial⟩ (by simpa [events, Pi.one_def] using steps)
  obtain ⟨ν, run, close⟩ : Alg.Close (askLaws bd 𝒪.spec) (toBits p t) μ (l * 2⁻¹ ^ p) := by
    refine Meets.close_subst (O' := law fun a => unifApx (max a 1) p) (p := 1)
      (.of_costs ((costs.scale (x := 1) (by simp) zero_le).le (mul_one l).le) costs) exact ?_
      (fun q x hx => sound (fun a x hx => sure_coined_unif p a x ((draw a).out hx)) q x ⟨_, rfl, hx⟩) (by positivity) ?_
    · rintro ((_ | _) | a)
      exacts [fair_ask _, dist_query _, fun f => (wp_tick _).trans ((zero_add _).trans (draw a f))]
    · rintro ((_ | _) | a) -
      exacts [by simp [law], by simp [law], (congrArg _ (uniformBelow_max a).symm).trans_le
        ((Draw.tv_unifApx (le_max_right ..) p).trans_eq (by simp))]
  rw [run.prob, choiceLaws, laws, exact.prob, ← ENNReal.ofReal_add (PMF.pr_nonneg ..) (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((PMF.pr_le_add_tv ..).trans (add_le_add_right close _))

end

section
variable {Γ : Ctx} {I γ : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i, Enc (γ i)]
  {bd : ∀ i, I i → ℕ}

theorem quick_exact : QuickCoins Γ fun i => choiceAns (O := O i) (bd i) :=
  Feas.inl (ans := fun p : (Γ.ext (fun _ => UnaryNumber) fun _ _ => True).ι => choiceAns (bd p.1)) (feas_toss .var)

@[poly] theorem brisk_choose {a : Γ.ι → ℕ} (ha : Poly Γ a) :
    Brisk Γ (fun i => choiceAns (O := O i) (bd i)) fun i => choose (a i) :=
  .ask ((PolyT.const _).cons ha) (Small.nat_le ha)

theorem brisk_toBits {p : Γ.ι → ℕ} {t : ∀ i, Alg (Exact (I i) (O i)) (γ i)} (hp : PolyU Γ p)
    (h : Brisk Γ (fun i => choiceAns (bd i)) t) : Brisk Γ (fun i => askAns (bd i)) fun i => toBits (p i) (t i) :=
  h.answer (S' := fun _ => exactSig) (by poly) fun _ a _ => sure_coined_unif _ a

end

/-! ## An oracle for each divisor -/

section
variable {n m q c bsq binf : ℕ}

/-- P02, proof of Theorem 11.1: `‖z‖² ≤ m β_∞²` if the entries have absolute value at most `β_∞`. -/
theorem sum_sq_le_of_mem {z : Fin m → ℤ} (h : z ∈ smallSet m bsq binf) : ∑ j, z j ^ 2 ≤ min bsq (m * binf ^ 2) := by
  have le_bsq : ∑ j, z j ^ 2 ≤ bsq := by exact_mod_cast (sqrt_le_sqrt_iff bsq.cast_nonneg).1 h.1
  have le_mul : ∑ j, z j ^ 2 ≤ m * binf ^ 2 :=
    calc ∑ j, z j ^ 2 ≤ ∑ _ : Fin m, (binf : ℤ) ^ 2 := Finset.sum_le_sum fun j _ => sq_le_sq.2 (by simpa using h.2 j)
      _ = m * binf ^ 2 := by simp
  exact_mod_cast le_min le_bsq le_mul

theorem content_le {z : Fin m → ℤ} (h : z ∈ smallSet m bsq binf) (h0 : z ≠ 0) : 0 < content z ∧ content z ≤ binf := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have dvd : (content z : ℤ) ∣ z j := dvd_content.1 dvd_rfl j
  have le : (content z : ℤ) ≤ binf := (Int.le_of_dvd (abs_pos.2 hj) ((dvd_abs ..).2 dvd)).trans (h.2 j)
  exact ⟨Nat.pos_of_ne_zero fun e => hj (by simpa [e] using dvd), mod_cast le⟩

/-- PAPER. P02 (11.3), with `β² = b`, for a divisor `c ≤ β < q` of `q`. -/
theorem types_real {q c b : ℕ} (hc : c ∣ q) (c₁ : 1 ≤ c) (le : c ^ 2 ≤ b) (lt : b < q ^ 2) :
    2 ≤ q / c ∧ 1 ≤ √(b / c ^ 2 : ℕ) ∧ √(b / c ^ 2 : ℕ) ≤ √b / c ∧ √b / c < (q / c : ℕ) ∧
      (1 - b / q ^ 2 : ℚ) ≤ 1 - (b / c ^ 2 : ℕ) / (q / c : ℕ) ^ 2 := by
  obtain ⟨r, rfl⟩ := hc
  rw [Nat.mul_div_cancel_left _ c₁]
  have one_le : 1 ≤ b / c ^ 2 := (Nat.one_le_div_iff (by positivity)).2 le
  have div_lt : b / c ^ 2 < r ^ 2 := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rwa [mul_pow, mul_comm] at lt)
  have two_le : 2 ≤ r := by nlinarith
  have floor_le : b / c ^ 2 * c ^ 2 ≤ b := Nat.div_mul_le_self ..
  have ratio_le : ((b / c ^ 2 : ℕ) / r ^ 2 : ℚ) ≤ b / (c * r : ℕ) ^ 2 := by logs
  exact ⟨two_le, by logs, by logs, by logs, sub_le_sub_left ratio_le _⟩

section
variable {I : Type} {O : I → Type}

/-- The distribution of a matrix with independent entries of distribution `μ`. -/
@[expose] noncomputable def matLaw (n m : ℕ) (μ : PMF ℕ) : PMF (Fin n → Fin m → ℕ) := .pi fun _ => .pi fun _ => μ

theorem dist_drawMat [∀ x, Enc (O x)] {bd : I → ℕ} {L : OracleClass I O} (a : ℕ) :
    (drawMat n m a).Dist (choiceLaws bd L) (matLaw n m (uniformBelow a)) := .tab fun _ => .tab fun _ => dist_choose a

variable [Enc I] {α : Type} [Enc α] {a : ℕ} {x : (Fin n → Fin m → ℕ) → I} {f : ∀ y, Option (O y) → α} {l l' : List ℕ}

/-- An instance is formed from uniform numbers, and the oracle is queried. -/
theorem dist_drawQuery [∀ x, Enc (O x)] {bd : I → ℕ} {𝒪 : RandomFunction I O} :
    ((drawMat n m a).bind fun w => (Alg.step l (x w)).bind fun y => (query y).inl.bind fun o => .step l' (f y o)).Dist
      (choiceLaws bd 𝒪.spec) ((matLaw n m (uniformBelow a)).bind fun w => (𝒪.clip bd (x w)).map (f (x w))) :=
  (dist_drawMat a).bind fun w _ => fun g =>
    ((dist_query (x w)).inl (L' := .one (S := exactSig) uniformBelow)).map (f (x w)) g

theorem events_drawQuery {L : Laws (Exact I O)} :
    ((drawMat n m a).bind fun w => (Alg.step l (x w)).bind fun y => (query y).inl.bind fun o =>
      .step l' (f y o)).events L ≤ (2 + n * (2 + 2 * m) : ℕ) := by
  have pick : Spends ⊤ ⊤ L 1 (1 : ENNReal) (choose a) 1 ⊤ := .call trivial
  have draw := Spends.tab fun _ : Fin n => Spends.tab fun _ : Fin m => pick
  refine (wp_bind_le (r' := 1) (L.good _) draw.cost fun w _ => wp_ask_le L 1 1 (.inl (.inr (x w)))).trans_eq ?_
  simp
  ring

end

/-- The distribution of the answers of the oracle for the divisor `c`. -/
@[expose] noncomputable def divOrc (bsq binf c : ℕ) (𝒪 : SisOrc n m q) : SisOrc n m (q / c) := fun b =>
  (matLaw n m (uniformBelow c)).bind fun w => (𝒪 (raise q c b w)).map (primitive bsq binf c (raise q c b w))

theorem dist_divText {bd : ℕ} (𝒪 : SisOrc n m q) (b) : (divText n m q bsq binf c b).Dist
    (choiceLaws (fun _ => bd) 𝒪.spec) (divOrc bsq binf c (𝒪.clip fun _ => bd) b) :=
  dist_drawQuery

theorem uniformLaw_matrix (R : Type) [Fintype R] [Inhabited R] :
    uniformLaw (Matrix (Fin n) (Fin m) R) = PMF.pi fun _ => PMF.pi fun _ => uniformLaw R := by
  simp only [PMF.pi_uniform]; congr

private theorem smul_toTor [NeZero q] [NeZero (q / c)] (hc : c ∣ q) (x : ℕ) : c • toTor q x = toTor (q / c) x := by
  rw [← Int.cast_natCast, ← Int.cast_natCast (R := ZMod (q / c)), toTor_intCast, toTor_intCast, ← AddCircle.coe_nsmul,
    nsmul_eq_mul, show (q : ℚ) = (q / c : ℕ) * c from mod_cast (Nat.div_mul_cancel hc).symm]
  have : (c : ℚ) ≠ 0 := mod_cast ne_zero_of_dvd_ne_zero (NeZero.ne q) hc
  congr 1
  field_simp

/-- `c ξ_i = 𝐛_i` -/
private theorem smul_raise [NeZero q] [NeZero (q / c)] (hc : c ∣ q) (b : SisInst n m (q / c)) (w i t) :
    c • toTor q (raise q c b w i t) = toTor (q / c) (b i t) := by
  rw [raise, of_apply, smul_toTor hc]
  simp

private theorem raise_lt [NeZero (q / c)] (hc : c ∣ q) (b : ZMod (q / c)) {w : ℕ} (lt : w < c) :
    b.val + q / c * w < q :=
  calc b.val + q / c * w < q / c + q / c * w := Nat.add_lt_add_right b.val_lt _
    _ = q / c * (w + 1) := by ring
    _ ≤ q / c * c := Nat.mul_le_mul_left _ lt
    _ = q := Nat.div_mul_cancel hc

/-- PAPER. P02 Theorem 11.1, proof: the numbers `w` below `c` select each family `(ξ_i)` with `c ξ_i = 𝐛_i` in `ℚ/ℤ`
exactly once. -/
theorem bijOn_raise {n m q c : ℕ} [NeZero q] [NeZero (q / c)] (hc : c ∣ q) (b : SisInst n m (q / c)) :
    Set.BijOn (raise q c b) {w | ∀ i t, w i t < c} {ξ | ∀ i t,
      c • (((ξ i t).val / q : ℚ) : AddCircle (1 : ℚ)) = ((b i t).val / (q / c : ℕ) : ℚ)} := by
  simp only [← toTor_val]
  refine ⟨fun w _ => smul_raise hc b w, fun w hw w' hw' e => funext₂ fun i t => ?_, fun ξ h =>
    ⟨fun i t => (ξ i t).val / (q / c), fun i t => ?_, Matrix.ext fun i t => ?_⟩⟩
  · have value := congrArg ZMod.val (congrFun₂ e i t)
    simpa [raise, ZMod.val_cast_of_lt (raise_lt hc _ (hw i t)), ZMod.val_cast_of_lt (raise_lt hc _ (hw' i t)),
      NeZero.ne (q / c), -Nat.cast_add] using value
  · exact Nat.div_lt_of_lt_mul ((Nat.div_mul_cancel hc).symm ▸ (ξ i t).val_lt)
  · have residue : ((ξ i t).val : ZMod (q / c)) = b i t :=
      toTor_injective (by rw [← smul_toTor hc, ZMod.natCast_zmod_val, h])
    rw [raise, of_apply, ← residue, ZMod.val_natCast, Nat.mod_add_div, ZMod.natCast_zmod_val]

private theorem bind_raise_entry [NeZero q] [NeZero (q / c)] (hc : c ∣ q) :
    ((uniformLaw (ZMod (q / c))).bind fun b => (uniformBelow c).map fun w => ((b.val + q / c * w : ℕ) : ZMod q)) =
      uniformLaw (ZMod q) := by
  have mul_eq : q / c * c = q := Nat.div_mul_cancel hc
  have : NeZero c := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) hc⟩
  let value (x : ZMod (q / c) × Fin c) : ℕ := x.1.val + q / c * x.2
  have value_lt (x) : value x < q := raise_lt hc x.1 x.2.2
  have value_mod (x) : value x % (q / c) = x.1.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.1.val_lt]
  have inj : Function.Injective fun x => (value x : ZMod q) := fun x y same => by
    have value_eq : value x = value y := by simpa only [ZMod.val_cast_of_lt (value_lt _)] using congrArg ZMod.val same
    have fst_eq : x.1.val = y.1.val := by rw [← value_mod, value_eq, value_mod]
    simp only [value, fst_eq, add_right_inj, mul_right_inj' (NeZero.ne (q / c))] at value_eq
    exact Prod.ext (ZMod.val_injective _ fst_eq) (Fin.ext value_eq)
  have bij := (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by simp [mul_eq]⟩
  same_draws [← PMF.map_uniform_of_bijective bij, PMF.uniform_prod, uniformBelow_eq]

/-- If the instance is uniform, then so is `(ξ_i)`. -/
theorem bind_raise [NeZero q] [NeZero (q / c)] (hc : c ∣ q) :
    ((uniformLaw (SisInst n m (q / c))).bind fun b => (matLaw n m (uniformBelow c)).map (raise q c b)) = uniformLaw _
      := by
  rw [uniformLaw_matrix, uniformLaw_matrix, ← bind_raise_entry hc]
  simp only [PMF.pi_bind, matLaw, ← PMF.map_pi]
  rfl

/-- The vector `z°` is a solution of the instance `(𝐛_i)`, and `gcd(z°, q_c) = 1` because `gcd(z°) = 1`. -/
theorem sol_primitive [NeZero q] [NeZero (q / c)] {b : SisInst n m (q / c)} {w z}
    (h : (SISIn n m q (typeSet m q bsq binf c)).IsSolution (raise q c b w) z) :
    (SISIn n m (q / c) (coprimeSet m (q / c) (min bsq (m * binf ^ 2) / c ^ 2))).IsSolution b fun j =>
      z j / content z := by
  obtain ⟨⟨small, gcd_eq⟩, ne, solves⟩ := h
  obtain ⟨content_pos, -⟩ := content_le small ne
  choose y hy using dvd_content.1 (dvd_refl (content z))
  have quot : (fun j => z j / content z) = y := funext fun j => by
    rw [hy j, Int.mul_ediv_cancel_left _ (by positivity)]
  have c_pos : 0 < c := gcd_eq ▸ Nat.gcd_pos_of_pos_left _ content_pos
  have c_le : c ≤ content z := Nat.le_of_dvd content_pos (gcd_eq ▸ Nat.gcd_dvd_left ..)
  refine ⟨⟨sqrt_le_sqrt ?_, ?_⟩, quot ▸ fun h => ne (funext fun j => by simp [hy j, congrFun h j]), funext fun i => ?_⟩
  · have int : ∑ j, y j ^ 2 ≤ (min bsq (m * binf ^ 2) / c ^ 2 : ℕ) := by
      rw [Int.natCast_div, Int.le_ediv_iff_mul_le (by positivity)]
      calc (∑ j, y j ^ 2) * (c ^ 2 : ℕ) ≤ (∑ j, y j ^ 2) * content z ^ 2 := by push_cast; gcongr
        _ = ∑ j, (content z * y j) ^ 2 := by simp only [mul_pow, ← Finset.mul_sum, mul_comm (∑ _, _)]
        _ = ∑ j, z j ^ 2 := by simp only [← hy]
        _ ≤ _ := sum_sq_le_of_mem small
    rw [quot]
    exact ((Int.cast_le (R := ℝ)).2 int).trans_eq (Int.cast_natCast _)
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
    have primitive : Finset.univ.gcd (fun j => z j / content z) = 1 := by
      rw [content_eq, Finset.gcd_div_eq_one (Finset.mem_univ j) hj]
    rw [primitive, Int.gcd_one_left]
  · let ξ := raise q c b w i
    have by_content : content z • toTor q (∑ t, y t • ξ t) = 0 := by
      rw [← map_nsmul, ← map_zero (toTor q), ← show _ = (0 : ZMod q) from congrFun solves i]
      simp [ξ, mulVec, dotProduct, hy, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
    have by_q : q • toTor q (∑ t, y t • ξ t) = 0 := exists_toTor_eq.1 ⟨_, rfl⟩
    have by_c : c • toTor q (∑ t, y t • ξ t) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.1
      (gcd_eq ▸ Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero by_content) (addOrderOf_dvd_of_nsmul_eq_zero by_q))
    have relation : toTor (q / c) (∑ t, y t • b i t) = 0 := by
      simpa only [map_sum, map_zsmul, Finset.smul_sum, smul_comm c, ξ,
        smul_raise (gcd_eq ▸ Nat.gcd_dvd_right ..)] using by_c
    rw [quot]
    simpa [mulVec, dotProduct, mul_comm] using (map_eq_zero_iff _ toTor_injective).1 relation

/-- P02, proof of Theorem 11.1: with probability `δ^(c)` the oracle for `c` returns a solution as in Proposition
11.6. -/
theorem success_divOrc [NeZero q] [NeZero (q / c)] (hc : c ∣ q) (𝒪 : SisOrc n m q) :
    𝒪.success (SISIn n m q (typeSet m q bsq binf c)) (uniformLaw _) = (divOrc bsq binf c 𝒪).success
      (SISIn n m (q / c) (coprimeSet m (q / c) (min bsq (m * binf ^ 2) / c ^ 2))) (uniformLaw _) := by
  rw [← bind_raise hc, RandomFunction.success_bind, RandomFunction.success_eq_ex]
  refine PMF.ex_congr fun b _ => ?_
  rw [RandomFunction.success_eq_ex, PMF.ex_map_eq, Search.wins, divOrc, PMF.pr_bind]
  refine PMF.ex_congr fun w _ => ?_
  rw [PMF.pr_map, Search.wins]
  congr 1
  refine Set.ext fun o => ⟨?_, fun ⟨_, returned, _⟩ => ?_⟩
  · rintro ⟨z, rfl, hz⟩
    exact ⟨_, by simp [primitive, Option.filter, hz], sol_primitive hz⟩
  · obtain ⟨z, kept, -⟩ := Option.mem_map.1 returned
    exact ⟨z, by simpa using Option.mem_filter_iff.1 kept⟩

/-! ## The divisors that occur -/

theorem sure_divisors {ans N} : (divisors n m q bsq binf N).Sure ans fun l => ∀ c ∈ l, c ∣ q ∧ 1 ≤ c ∧ c ≤ binf := by
  rintro _ ⟨-, -, l, -, -, -, rfl⟩ c hc
  simp at hc
  omega

theorem sublist_divisors {ans N} : (divisors n m q bsq binf N).Sure ans
    (·.Sublist ((List.range' 1 binf).filter (· ∣ q))) := by
  rintro _ ⟨-, -, l, -, -, -, rfl⟩
  exact List.monotone_filter_right _ (by simp +contextual)

theorem events_divisors {L : Laws (SisExact n m q)} {N} :
    (divisors n m q bsq binf N).events L ≤ (N * (3 + n * (2 + 2 * m)) + 1 : ℕ) :=
  (wp_collect_le (f := fun _ => probe n m q bsq binf) fun _ _ => events_drawQuery).trans_eq (by push_cast; ring)

/-- The divisors `c ≤ β_∞` with `δ^(c) ≥ δ/(2 β_∞)`. -/
@[expose] def Heavy [NeZero q] (bsq binf : ℕ) (δ : ℝ) (𝒪 : SisOrc n m q) (c : ℕ) : Prop :=
  (c ∣ q ∧ 1 ≤ c ∧ c ≤ binf) ∧ δ / (2 * binf) ≤ 𝒪.success (SISIn n m q (typeSet m q bsq binf c)) (uniformLaw _)

/-- The probability that `gcd(z, q)` lies in a set `D` is the sum of the `δ^(c)`, `c ∈ D`. -/
private theorem pr_typeOf [NeZero q] (𝒪 : SisOrc n m q) (D : Finset ℕ) :
    ((uniformLaw _).bind fun A => (𝒪 A).map (typeOf bsq binf A)).prob {o | ∃ c ∈ o, c ∈ D} =
      ∑ c ∈ D, 𝒪.success (SISIn n m q (typeSet m q bsq binf c)) (uniformLaw _) := by
  have values : {o : Option ℕ | ∃ c ∈ o, c ∈ D} = D.map .some := by
    ext (_ | c) <;> simp
  rw [values, PMF.pr_finset, Finset.sum_map]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← PMF.pr_singleton, RandomFunction.success_eq_ex, PMF.pr_bind]
  refine PMF.ex_congr fun A _ => ?_
  rw [PMF.pr_map, Search.wins]
  congr 1
  ext (_ | z)
  · simp [typeOf]
  · have split : (SISIn n m q (typeSet m q bsq binf c)).IsSolution A z ↔
        (SISIn n m q (smallSet m bsq binf)).IsSolution A z ∧ (content z).gcd q = c := and_right_comm
    simp [typeOf, Option.filter_eq_some_iff, split, and_comm]

/-- P02, proof of Theorem 11.1: `∑_c δ^(c) ≥ δ`, over the divisors `c ≤ β_∞` of `q`. -/
theorem le_sum_success [NeZero q] {δ : ℝ} {𝒪 : SisOrc n m q}
    (h : δ ≤ 𝒪.success (SISIn n m q (smallSet m bsq binf)) (uniformLaw _)) :
    δ ≤ ∑ c ∈ Finset.Icc 1 binf with c ∣ q, 𝒪.success (SISIn n m q (typeSet m q bsq binf c)) (uniformLaw _) := by
  rw [← pr_typeOf, PMF.pr_bind]
  refine h.trans
    ((RandomFunction.success_eq_ex ..).trans_le (PMF.ex_le_ex (fun A _ => ?_) (by unfold Search.wins; bdd)))
  rw [PMF.pr_map]
  refine PMF.pr_mono _ ?_
  rintro _ ⟨z, rfl, hz⟩
  obtain ⟨content_pos, content_le⟩ := content_le hz.1 hz.2.1
  have one_le : 1 ≤ (content z).gcd q := Nat.gcd_pos_of_pos_left _ content_pos
  have le : (content z).gcd q ≤ binf := (Nat.gcd_le_left _ content_pos).trans content_le
  exact ⟨(content z).gcd q, by simp [typeOf, Option.filter, hz], by simp [one_le, le, Nat.gcd_dvd_right]⟩

/-- The sum of those `δ^(c)` that are less than `δ/(2 β_∞)` is at most `δ/2`; so the sum of the others is at least
`δ/2`. -/
private theorem le_pr_heavy [NeZero q] {δ : ℝ} {𝒪 : SisOrc n m q} (hδ : 0 < δ) (hi : 1 ≤ binf)
    (h : δ ≤ 𝒪.success (SISIn n m q (smallSet m bsq binf)) (uniformLaw _)) :
    δ / 2 ≤ ((uniformLaw _).bind fun A => (𝒪 A).map (typeOf bsq binf A)).prob {o | ∃ c ∈ o, Heavy bsq binf δ 𝒪 c} := by
  let success (c) := 𝒪.success (SISIn n m q (typeSet m q bsq binf c)) (uniformLaw _)
  let D := (Finset.Icc 1 binf).filter (· ∣ q)
  let light := D.filter fun c => success c < δ / (2 * binf)
  let heavy := D.filter fun c => ¬success c < δ / (2 * binf)
  have card_le : light.card ≤ binf := ((Finset.card_filter_le ..).trans (Finset.card_filter_le ..)).trans_eq (by simp)
  have light_le : ∑ c ∈ light, success c ≤ δ / 2 :=
    calc _ ≤ light.card • (δ / (2 * binf)) := Finset.sum_le_card_nsmul _ _ _ fun c hc => (Finset.mem_filter.1 hc).2.le
      _ ≤ δ / 2 := by rw [nsmul_eq_mul]; logs
  have all : δ ≤ ∑ c ∈ light, success c + ∑ c ∈ heavy, success c :=
    (le_sum_success h).trans_eq (Finset.sum_filter_add_sum_filter_not ..).symm
  calc δ / 2 ≤ ∑ c ∈ heavy, success c := by linarith
    _ ≤ _ := (pr_typeOf 𝒪 heavy).ge.trans (PMF.pr_mono _ ?_)
  rintro o ⟨c, hc, mem⟩
  exact ⟨c, hc, by simpa [Heavy, heavy, D, success, and_comm, and_left_comm, and_assoc] using mem⟩

private theorem map_matLaw [NeZero q] :
    ((matLaw n m (uniformBelow q)).map fun w => (of fun i t => (w i t : ZMod q) : SisInst n m q)) = uniformLaw _ := by
  rw [uniformLaw_matrix, ← map_uniformBelow_zmod]
  simp only [← PMF.map_pi]
  rfl

theorem prob_probe [NeZero q] {δ : ℝ} {bd : ℕ} {𝒪 : SisOrc n m q} (hδ : 0 < δ) (hi : 1 ≤ binf)
    (h : δ ≤ (𝒪.clip fun _ => bd).success (SISIn n m q (smallSet m bsq binf)) (uniformLaw _)) :
    ((probe n m q bsq binf).prob (choiceLaws (fun _ => bd) 𝒪.spec)
      fun o => ¬∃ c ∈ o, Heavy bsq binf δ (𝒪.clip fun _ => bd) c) ≤ .ofReal (1 - δ / 2) := by
  have dist : (probe n m q bsq binf).Dist (choiceLaws (fun _ => bd) 𝒪.spec)
      ((uniformLaw _).bind fun A => (𝒪.clip (fun _ => bd) A).map (typeOf bsq binf A)) := by
    refine dist_drawQuery.congr ?_
    same_draws [← map_matLaw]
  rw [dist.prob, show {o | ¬∃ c ∈ o, _} = {o | ∃ c ∈ o, _}ᶜ from rfl, PMF.pr_compl]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (le_pr_heavy hδ hi h) 1)

/-- Among the answers there is one with `δ^(c) ≥ δ/(2 β_∞)`. -/
theorem prob_divisors [NeZero q] {δ : ℝ} {bd N k : ℕ} {𝒪 : SisOrc n m q} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hi : 1 ≤ binf)
    (h : δ ≤ (𝒪.clip fun _ => bd).success (SISIn n m q (smallSet m bsq binf)) (uniformLaw _))
    (hN : k ≤ δ / 2 * N) : ((divisors n m q bsq binf N).prob (choiceLaws (fun _ => bd) 𝒪.spec) fun l => ¬∃ c ∈ l,
      δ / (2 * binf) ≤ (𝒪.clip fun _ => bd).success (SISIn n m q (typeSet m q bsq binf c)) (uniformLaw _)) ≤ .ofReal
        (2⁻¹ ^ k) := by
  have all_miss := (prob_collect_forall (k := N) fun _ _ => prob_probe hδ hi h).trans
    (ofReal_one_sub_pow_le (by linarith) hN)
  rw [divisors]
  change (collect N _).prob _ _ ≤ _
  refine le_trans (prob_mono fun l _ miss o ho ⟨c, hc, ⟨dvd, one_le, le⟩, heavy⟩ => miss ⟨c, ?_, heavy⟩) all_miss
  obtain rfl : o = some c := hc
  simp [ho, dvd, one_le]
  omega

/-! ## Time -/

variable {Γ : Ctx} {n m q c bsq binf a N bd : Γ.ι → ℕ}

@[poly] theorem brisk_drawMat {I : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)]
    {bd : ∀ i, I i → ℕ} (hn : PolyU Γ n) (hm : PolyU Γ m) (ha : Poly Γ a) :
    Brisk Γ (fun i => choiceAns (O := O i) (bd i)) fun i => drawMat (n i) (m i) (a i) := by poly [drawMat]

section
variable {A : ∀ i, SisInst (n i) (m i) (q i)} {z : ∀ i, Fin (m i) → ℤ} (hq : Poly Γ q) (hb : Poly Γ bsq)
  (hi : Poly Γ binf) (hA : Poly Γ A)
include hq hb hi hA

@[poly] theorem poly_smallSol (hz : Poly Γ z) :
    Poly Γ fun i => (SISIn (n i) (m i) (q i) (smallSet (m i) (bsq i) (binf i))).IsSolution (A i) (z i) :=
  Poly.congr_iff (R := fun i => (SIS (n i) (m i) (q i) √(bsq i)).IsSolution (A i) (z i) ∧ ∀ j, |z i j| ≤ binf i)
    (by poly [poly_sisSol hq hb hA hz]) fun _ => and_right_comm

open Classical in
/-- The greatest common divisor `g` of the entries is formed once, for the test and for the division. -/
@[poly] theorem poly_primitive {o : ∀ i, Option (Fin (m i) → ℤ)} (hc : Poly Γ c) (ho : Poly Γ o) :
    Poly Γ fun i => primitive (bsq i) (binf i) (c i) (A i) (o i) := by
  let reduced i (z : Fin (m i) → ℤ) (g : ℕ) : Option (Fin (m i) → ℤ) :=
    if (SISIn _ _ _ (smallSet (m i) (bsq i) (binf i))).IsSolution (A i) z ∧ g.gcd (q i) = c i then some fun j => z j / g
    else none
  have each {P} : Poly (Γ.ext (fun i => Fin (m i) → ℤ) P) fun p => reduced p.1 p.2.1 (content p.2.1) := by
    have gcd : Poly (Γ.ext (fun i => Fin (m i) → ℤ) P) fun p => content p.2.1 := by poly
    refine gcd.let_ ?_
    poly [reduced]
  refine (ho.option_bind (f := fun i z => reduced i z (content z)) each).congr fun i => ?_
  cases o i
  · rfl
  · simp only [primitive, Option.bind_some, Option.filter_some, reduced, decide_eq_true_eq, apply_ite (Option.map _)]
    exact if_congr and_right_comm rfl rfl

@[poly] theorem poly_typeOf {o : ∀ i, Option (Fin (m i) → ℤ)} (ho : Poly Γ o) :
    Poly Γ fun i => typeOf (bsq i) (binf i) (A i) (o i) :=
  .option_map (.option_filter ho (by poly)) (by poly)

end

derive_poly raise given unary n, unary m

variable (hn : PolyU Γ n) (hm : PolyU Γ m) (hq : Poly Γ q) (hb : Poly Γ bsq) (hi : PolyU Γ binf) (hbd : PBd Γ bd)
include hn hm hq hb hi hbd

theorem brisk_divText {b : ∀ i, SisInst (n i) (m i) (q i / c i)} (hc : Poly Γ c) (h : Poly Γ b) :
    Brisk Γ (fun i => choiceAns fun _ => bd i) fun i => divText (n i) (m i) (q i) (bsq i) (binf i) (c i) (b i) := by
  refine (brisk_drawMat hn hm hc).bind (.bind (.step _ ?_) (.bind (.inl (feas_query ?_ ?_)) (.step _ ?_))) <;> poly

theorem brisk_probe : Brisk Γ (fun i => choiceAns fun _ => bd i) fun i => probe (n i) (m i) (q i) (bsq i) (binf i) := by
  refine (brisk_drawMat hn hm hq).bind (.bind (.step _ ?_) (.bind (.inl (feas_query ?_ ?_)) (.step _ ?_))) <;> poly

theorem brisk_divisors (hN : PolyU Γ N) :
    Brisk Γ (fun i => choiceAns fun _ => bd i) fun i => divisors (n i) (m i) (q i) (bsq i) (binf i) (N i) :=
  .step_share hN fun hN => (Feas.collect_unary hN (brisk_probe hn hm hq hb hi hbd).weaken⁺).bind (.step _ (by poly))

end

/-! ## Theorem 11.1: success probability and running time -/

open Euclid Module Submodule Machine
open scoped ENNReal

/-! ### The input of Proposition 11.6 -/

theorem Tw.Given.input {Γ : Ctx} {n m q : Γ.ι → ℕ} {T : ∀ i, Tw (n i) (m i) (q i)} {β : Γ.ι → Type} [∀ i, Enc (β i)]
    {x : ∀ i, β i} (g : Tw.Given Γ T) (hx : Poly Γ x) : Poly Γ fun i => (T i).input (x i) := by poly [Tw.input]

theorem Tw.Given.told {Γ : Ctx} {n m q : Γ.ι → ℕ} {T : ∀ i, Tw (n i) (m i) (q i)} (g : Tw.Given Γ T) :
    PolyU Γ fun i => (T i).told := by
  refine .of_bd (by poly [Tw.told]) ((((g.m.bd.mul g.q.bd).mul g.inv_δ).add g.inv_ω).of_le fun i => ?_)
  exact Nat.add_le_add_right (by simpa using Nat.ceil_div_le (m i * q i) (T i).δ) _

/-! ### The success probability -/

/-- A value that suffices for the constant of Theorem 11.1 and Corollary 11.2. -/
@[expose] def cSmall : ℕ := 4 * cTower

/-- An algorithm of Proposition 11.6, for all moduli. -/
abbrev TowerAlg (n m : ℕ) (γ : Type) : Type 1 := ∀ q [NeZero q], Tw n m q → Alg (SisAsk n m q) (Option γ)

/-- The program `Q` carries out the algorithm. -/
@[expose] def Towers {β γ : Type} [Enc β] [Enc γ] {n m : ℕ} (Q : PolyOracleProgram) (x : β) (alg : TowerAlg n m γ) :
    Prop :=
  ∀ q [NeZero q] T, T.Valid → Carries Q T.told (T.input x) (fun _ => sisBd m T.bsq) (alg q T)

/-- The program `Q` carries out the first algorithm of Proposition 11.6. -/
@[expose] def Towers₁ (Q : PolyOracleProgram) : Prop :=
  ∀ (n m : ℕ) [NeZero m] (B : RatMatrix n n), Common.HasIndependentColumns B →
    Towers (m := m) Q B fun _ _ T => T.minima B

/-- The same for the second algorithm. -/
@[expose] def Towers₂ (Q : PolyOracleProgram) : Prop := ∀ (k m : ℕ) [NeZero m] (x : RatMatrix k k × QVec k),
  Common.HasIndependentColumns x.1 → Towers (n := k + 1) (m := m) Q x fun _ _ T => T.closest x

theorem towerBy {Q₁ Q₂ : MadeGuest} (h₁ : Towers₁ Q₁.oalg) (h₂ : Towers₂ Q₂.oalg) : TowerBy Q₁.oalg Q₂.oalg :=
  ⟨Q₁.untold, Q₂.untold, fun n m q _ _ =>
    ⟨fun T B valid hB => ⟨(h₁ n m B hB q T valid).echoes.halts, (h₁ n m B hB q T valid).executes⟩,
      fun T x valid hx => ⟨(h₂ n m x hx q T valid).echoes.halts, (h₂ n m x hx q T valid).executes⟩⟩⟩

section
variable {n k m q : ℕ}

/-- The factor of Theorem 11.1. -/
@[expose] noncomputable def smallFactor (n m q bsq binf : ℕ) (δ : ℚ) : ℝ :=
  cSmall * √bsq * √(n * logb 2 (n * m * binf / δ) / (1 - bsq / q ^ 2))

variable {bsq binf c : ℕ} {δ : ℚ}

theorem large_iff {b : ℕ} : Large n q b ↔ cA * √b * √(n * logb 2 n) ≤ q := by
  rw [← sq_le_sq₀ (by positivity) q.cast_nonneg, mul_pow, mul_pow, sq_sqrt b.cast_nonneg, sq_sqrt (by positivity),
    ← mul_assoc, Large, clog_eq_ceil_logb, Nat.ceil_le, Nat.cast_pow n, logb_pow]
  norm_cast

/-- P02, proof of Theorem 11.1: otherwise `q < C β √(n lg n)` is polynomially bounded. -/
theorem lt_of_not_large {b : ℕ} (h : ¬Large n q b) : q ^ 2 < cA ^ 2 * b * n * n := by
  refine (not_le.1 h).trans_le ((Nat.clog_le_iff_le_pow one_lt_two).2 ?_)
  rw [mul_comm (cA ^ 2 * b * n) n, pow_mul 2]
  exact Nat.pow_le_pow_left n.lt_two_pow_self.le _

namespace SmallNumbers

variable (h : SmallNumbers n m q bsq binf δ)
include h

theorem le_cap : binf ^ 2 ≤ cap m bsq binf := le_min h.binf_le (Nat.le_mul_of_pos_left _ (by linarith [h.two_le_m]))

theorem one_le_cap : 1 ≤ cap m bsq binf := (Nat.one_le_pow _ _ h.one_le_binf).trans h.le_cap

theorem cap_lt : cap m bsq binf < q ^ 2 := (min_le_left ..).trans_lt h.lt

theorem sis (hl : Large n q (cap m bsq binf)) : SisNumbers n m q (cap m bsq binf) δ :=
  ⟨h.two_le_n, one_le_two.trans h.two_le_m, h.one_le_cap, h.pos, h.le_one, large_iff.1 hl⟩

section
variable (hc : c ∣ q ∧ 1 ≤ c ∧ c ≤ binf)
include hc

private theorem sq_le_cap : c ^ 2 ≤ cap m bsq binf := (Nat.pow_le_pow_left hc.2.2 2).trans h.le_cap

/-- The hypotheses of Proposition 11.6 hold for the divisor `c`, by (11.3). -/
theorem tower : (divTw n m q bsq binf δ c).Valid := by
  obtain ⟨two_le, one_le, le_div, div_lt, -⟩ := types_real hc.1 hc.2.1 (h.sq_le_cap hc) h.cap_lt
  refine Tw.valid_ofNumbers ⟨h.two_le_n, h.two_le_m, two_le, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast Real.one_le_sqrt.1 one_le
  · exact_mod_cast (Real.sqrt_lt' (Nat.cast_pos.2 (two_pos.trans_le two_le))).1 (le_div.trans_lt div_lt)
  all_goals logs [h.pos, h.le_one, h.one_le_binf]

theorem div_ne_zero : q / c ≠ 0 := (two_pos.trans_le (h.tower hc).two_le_q).ne'

theorem le_ω : (1 - cap m bsq binf / q ^ 2 : ℚ) ≤ (divTw n m q bsq binf δ c).ω :=
  have ⟨_, _, _, _, le⟩ := types_real hc.1 hc.2.1 (h.sq_le_cap hc) h.cap_lt
  le

/-- `1/ω ≤ 2 β²` -/
theorem inv_ω_le : 1 / (divTw n m q bsq binf δ c).ω ≤ 2 * cap m bsq binf := by
  have lt : (cap m bsq binf : ℚ) < q ^ 2 := by exact_mod_cast h.cap_lt
  have pos : (0 : ℚ) < 1 - cap m bsq binf / q ^ 2 := by
    rwa [sub_pos, div_lt_one ((Nat.cast_nonneg _).trans_lt lt)]
  exact (one_div_le_one_div_of_le pos (h.le_ω hc)).trans (one_div_omega_le h.one_le_cap h.cap_lt)

end

private theorem ω_pos : (0 : ℝ) < 1 - bsq / q ^ 2 := by
  have lt : (bsq : ℝ) < q ^ 2 := by exact_mod_cast h.lt
  exact sub_pos.2 ((div_lt_one (bsq.cast_nonneg.trans_lt lt)).2 lt)

private theorem four_le : (4 : ℝ) ≤ n * m * binf / δ := by
  logs [h.pos, h.le_one, h.two_le_n, h.two_le_m, h.one_le_binf]

/-- P02, proof of Theorem 11.1: we may assume that `β² ≤ m β_∞²`, as `β/√ω`, and with it the factor, is an increasing
function of `β`. -/
theorem smallFactor_cap_le : smallFactor n m q (cap m bsq binf) binf δ ≤ smallFactor n m q bsq binf δ := by
  have log_pos : 0 < logb 2 (n * m * binf / δ) := logb_pos one_lt_two (by linarith [h.four_le])
  have cap_le : cap m bsq binf ≤ bsq := min_le_left ..
  unfold smallFactor
  gcongr
  exact h.ω_pos

private theorem le_factor {C ω y e : ℝ} {b : ℕ} (e₀ : 0 ≤ e) (C₀ : 0 ≤ C) (hC : C ^ 2 * e ≤ cSmall ^ 2)
    (hb : b ≤ cap m bsq binf) (hω : 1 - cap m bsq binf / q ^ 2 ≤ ω)
    (log_le : logb 2 y ≤ e * logb 2 (n * m * binf / δ)) :
    C * √b * √(n * logb 2 y / ω) ≤ smallFactor n m q bsq binf δ := by
  have log_pos : 0 < logb 2 (n * m * binf / δ) := logb_pos one_lt_two (by linarith [h.four_le])
  have ω_pos : (0 : ℝ) < 1 - cap m bsq binf / q ^ 2 := by logs [h.cap_lt]
  calc _ ≤ C * √(cap m bsq binf) * √(e * (n * logb 2 (n * m * binf / δ) / (1 - cap m bsq binf / q ^ 2))) := by
        gcongr
        rw [← mul_div_assoc, mul_left_comm]
        exact div_le_div₀ (by positivity) (by gcongr) ω_pos hω
    _ ≤ smallFactor n m q (cap m bsq binf) binf δ := by logs [smallFactor]
    _ ≤ _ := h.smallFactor_cap_le

/-- P02, proof of Theorem 11.1: `lg(nmβ/δ) ≤ (3/2) lg(nmβ_∞/δ)`, because `β ≤ √m β_∞`. -/
theorem logb_le_three_halves {β : ℝ} (β₀ : 0 < β) (le : β ≤ √m * binf) :
    logb 2 (n * m * β / δ) ≤ 3 / 2 * logb 2 (n * m * binf / δ) := by
  set y : ℝ := n * m * binf / δ with hy
  have y_pos : 0 < y := by linarith [h.four_le]
  have m_le : m ≤ y := by logs [hy, h.pos, h.le_one, h.two_le_n, h.one_le_binf]
  have δ_pos : (0 : ℝ) < δ := mod_cast h.pos
  rw [← logb_rpow_eq_mul_logb_of_pos y_pos]
  refine logb_le_logb_of_le one_lt_two (by positivity [h.two_le_n, h.two_le_m]) ?_
  calc n * m * β / δ ≤ n * m * (√m * binf) / δ := by gcongr
    _ = y * √m := by rw [hy]; ring
    _ ≤ y * √y := by gcongr
    _ = y ^ (3 / 2 : ℝ) := by rw [sqrt_eq_rpow, ← rpow_one_add' y_pos.le (by norm_num)]; norm_num

/-- The factors of Theorem A are at most the factor of the theorem. -/
theorem thmA_le {y : ℝ} (y₀ : 0 < y) (hy : y ≤ n * m * √(cap m bsq binf) / δ) :
    cA * √(cap m bsq binf) * √(n * logb 2 y) ≤ smallFactor n m q bsq binf δ := by
  have root_le : √(cap m bsq binf) ≤ √m * binf := by logs [show cap m bsq binf ≤ m * binf ^ 2 from min_le_right ..]
  have root_pos : 0 < √(cap m bsq binf) := sqrt_pos.2 (mod_cast h.one_le_cap)
  rw [← div_one (n * logb 2 y)]
  exact h.le_factor (by norm_num) (by positivity) (by norm_num [cSmall, cTower, cA]) le_rfl
    (sub_le_self _ (by positivity))
    ((logb_le_logb_of_le one_lt_two y₀ hy).trans (h.logb_le_three_halves root_pos root_le))

/-- P02, proof of Theorem 11.1: by (11.3) and the bounds for `q` and `1/ω`, the factor of Proposition 11.6 is at most
the factor of the theorem. -/
theorem tower_le (hl : ¬Large n q (cap m bsq binf)) (hc : c ∣ q ∧ 1 ≤ c ∧ c ≤ binf) :
    (divTw n m q bsq binf δ c).factor ≤ smallFactor n m q bsq binf δ := by
  have hq : 2 ≤ q / c := (h.tower hc).two_le_q
  have cap_le : cap m bsq binf ≤ m * binf ^ 2 := min_le_right ..
  have q_le : q / c ≤ 4 ^ 8 * (m * binf ^ 2) * n * n :=
    calc q / c ≤ q ^ 2 := (Nat.div_le_self ..).trans (Nat.le_self_pow two_ne_zero q)
      _ ≤ cA ^ 2 * cap m bsq binf * n * n := (lt_of_not_large hl).le
      _ ≤ _ := by gcongr ?_ * ?_ * _ * _; norm_num [cA]
  have δ_eq : ((divTw n m q bsq binf δ c).δ₁ : ℝ) = δ / (2 * binf) / (m * (q / c : ℕ)) := by
    simp [Tw.δ₁, divTw, Tw.ofNumbers]
  rw [Tw.factor, δ_eq]
  set ω := ((divTw n m q bsq binf δ c).ω : ℝ)
  have ω₀ : 0 < ω := Rat.cast_pos.2 (h.tower hc).ω_pos
  have le_ω : 1 - cap m bsq binf / q ^ 2 ≤ ω := by simpa using (Rat.cast_le (K := ℝ)).2 (h.le_ω hc)
  have inv_le : 1 / ω ≤ 2 * (m * binf ^ 2) :=
    calc 1 / ω ≤ 2 * cap m bsq binf := by simpa using (Rat.cast_le (K := ℝ)).2 (h.inv_ω_le hc)
      _ ≤ _ := by gcongr; exact_mod_cast cap_le
  have δ₀ : (0 : ℝ) < δ := mod_cast h.pos
  refine h.le_factor (e := (14 : ℕ)) (by positivity) (by positivity) (by norm_num [cSmall, cTower])
    (Nat.div_le_self ..) le_ω ((logb_le_logb_of_le one_lt_two ?_ ?_).trans_eq (logb_pow ..))
  · positivity [h.two_le_n, h.two_le_m, h.one_le_binf]
  calc _ = n * m * m * (q / c : ℕ) * (2 * binf) * (1 / ω) / δ := by field_simp
    _ ≤ n * m * m * (4 ^ 8 * (m * binf ^ 2) * n * n : ℕ) * (2 * binf) * (2 * (m * binf ^ 2)) / δ := by gcongr
    _ = 4 ^ 9 * (n ^ 3 * m ^ 4 * binf ^ 5 / δ) := by push_cast; ring
    _ ≤ 4 ^ 9 * (n * m * binf / δ) ^ 5 := by logs [h.le_one, h.two_le_n, h.two_le_m, h.one_le_binf]
    _ ≤ (n * m * binf / δ) ^ 9 * (n * m * binf / δ) ^ 5 := by gcongr; exact h.four_le
    _ = _ := by ring

end SmallNumbers

variable {β γ : Type} [Enc β] [Enc γ] {Q : PolyOracleProgram} {x : β} {alg : TowerAlg n m γ}

section
variable {S : Interface} {L : Laws S} {α : Type} {t : Alg S α} {line line' : List ℕ} {f : α → List (QVec n)}

private theorem prob_greedy {R} : (t.bind fun a => (Alg.step line (f a)).bind fun l =>
    (compute (greedyText l)).bind fun v => .pure (some (toFn v))).prob L R =
      t.prob L fun a => R (some (toFn (greedy (f a)))) :=
  congrArg (t.wp _ _) (funext fun _ => (out_greedyText.2 rfl).computed.prob_bind ..)

private theorem prob_closest {y R} : (t.bind fun a => (Alg.step line (f a)).bind fun l =>
    .step line' (Common.closest y l)).prob L R = t.prob L fun a => R (Common.closest y (f a)) := rfl

end

private theorem events_exactRuns {bd} :
    (exactRuns γ Q n m q bsq binf δ x).events (.on (choiceAns bd)) ≤ smallL Q n m q bsq binf δ x := by
  rw [smallL, Nat.cast_add]
  refine wp_bind_le (good_on ..) events_divisors fun l o => ?_
  have sub := sublist_divisors l o
  have length : l.length ≤ binf := sub.length_le.trans ((List.length_filter_le ..).trans_eq List.length_range')
  set total := (((List.range' 1 binf).filter (· ∣ q)).map (runLimit Q n m q bsq binf δ x)).sum
  have run (c) (hc : c ∈ l) : (runFor γ Q n m q bsq binf δ x c).events (.on (choiceAns bd)) ≤
      ((3 + n * (2 + 2 * m)) * (total + 1) : ℕ) := by
    have limit : runLimit Q n m q bsq binf δ x c ≤ total :=
      List.single_le_sum (by simp) _ (List.mem_map_of_mem (sub.subset hc))
    refine (events_via (PolyOracleProgram.events_clocked.trans (Nat.cast_le.2 (Nat.succ_le_succ limit)))
      fun _ _ => events_drawQuery).trans_eq ?_
    push_cast
    ring
  refine (wp_mapA (f := fun c => (Alg.step [11, 1, 6] c).bind (runFor γ Q n m q bsq binf δ x)) run).trans ?_
  grw [length]
  exact le_of_eq (by push_cast; ring)

variable [NeZero q]

section
variable {𝒪 : SisOrc n m q} (h𝒪 : δ ≤ 𝒪.success (SISIn n m q (smallSet m bsq binf)) (uniformLaw _))
include h𝒪

private theorem success_clip_small :
    δ ≤ (𝒪.clip fun _ => sisBd m bsq).success (SISIn n m q (smallSet m bsq binf)) (uniformLaw _) := by
  rwa [success_clip fun z hz => (sum_sq_le_of_mem hz).trans (by exact_mod_cast min_le_left ..)]

private theorem success_clip_cap :
    δ ≤ (𝒪.clip fun _ => sisBd m bsq).success (SIS n m q √(cap m bsq binf)) (uniformLaw _) :=
  (success_clip_small h𝒪).trans
    (RandomFunction.success_mono _ _ _ fun _ _ h => ⟨sqrt_le_sqrt (by exact_mod_cast sum_sq_le_of_mem h.1), h.2⟩)

end

section
variable [Enc.Injective γ] {G : ℝ → γ → Prop} {𝒪 : SisOrc n m q} (h : SmallNumbers n m q bsq binf δ)
  (hl : ¬Large n q (cap m bsq binf)) (h𝒪 : δ ≤ 𝒪.success (SISIn n m q (smallSet m bsq binf)) (uniformLaw _))
  (mono : ∀ {a b v}, a ≤ b → G a v → G b v) (timely : Towers Q x alg)
  (good : ∀ q [NeZero q] (T : Tw n m q) (𝒪 : SisOrc n m q), T.Valid →
    T.δ ≤ 𝒪.success (SISIn n m q (coprimeSet m q T.bsq)) (uniformLaw _) → ((alg q T).prob
      (askLaws (fun _ => sisBd m T.bsq) 𝒪.spec) fun o => ¬∃ v ∈ o, G T.factor v) ≤ .ofReal (2⁻¹ ^ (n + 1)))
include h hl h𝒪 mono timely good

omit h𝒪 in
/-- The run for a divisor `c` with `δ^(c) ≥ δ / (2 β_∞)`. -/
private theorem prob_runFor (hc : c ∣ q ∧ 1 ≤ c ∧ c ≤ binf) (heavy : δ / (2 * binf) ≤
      (𝒪.clip fun _ => sisBd m bsq).success (SISIn n m q (typeSet m q bsq binf c)) (uniformLaw _)) :
    ((runFor γ Q n m q bsq binf δ x c).prob (choiceLaws (fun _ => sisBd m bsq) 𝒪.spec)
      fun o => ¬∃ v ∈ o, G (smallFactor n m q bsq binf δ) v) ≤ .ofReal (2⁻¹ ^ (n + 1)) := by
  have : NeZero (q / c) := ⟨h.div_ne_zero hc⟩
  have run := good _ (divTw n m q bsq binf δ c) (divOrc bsq binf c (𝒪.clip fun _ => sisBd m bsq)) (h.tower hc)
    (le_trans (by simpa [divTw, Tw.ofNumbers] using heavy) (success_divOrc hc.1 _).le)
  refine (Plugs.prob_le (L := (divOrc bsq binf c (𝒪.clip fun _ => sisBd m bsq)).spec)
    ⟨fair_exact, fun y _ => .of_dist (dist_divText 𝒪 y) rfl⟩ _).trans (le_trans ?_ run)
  refine ((timely _ _ (h.tower hc)).echoes.prob_le (fun q _ => askAns_of_laws q) _).trans ?_
  exact prob_mono fun o _ bad ⟨v, hv, g⟩ => bad ⟨v, hv, mono (h.tower_le hl hc) g⟩

private theorem prob_exactRuns : ((exactRuns γ Q n m q bsq binf δ x).prob (choiceLaws (fun _ => sisBd m bsq) 𝒪.spec)
    fun l => ¬∃ v ∈ l, G (smallFactor n m q bsq binf δ) v) ≤ .ofReal (2⁻¹ ^ (n + 2)) + .ofReal (2⁻¹ ^ (n + 1)) := by
  have δ₀ : (0 : ℝ) < δ := by exact_mod_cast h.pos
  have many : ((n + 2 : ℕ) : ℝ) ≤ δ / 2 * probes n δ := by
    have le : (2 * n : ℝ) ≤ δ / 2 * probes n δ := by logs [probes, h.two_le_n]
    logs [h.two_le_n]
  refine prob_bind_le (prob_divisors δ₀ (mod_cast h.le_one) h.one_le_binf (success_clip_small h𝒪) many) fun l o found
    => ?_
  obtain ⟨c, hc, heavy⟩ := not_not.1 found
  refine (prob_bind_pure _).trans_le (le_trans ?_
    (prob_mapA_one (g := fun c => (Alg.step [11, 1, 6] c).bind (runFor γ Q n m q bsq binf δ x)) hc
      (prob_step_bind.trans_le (prob_runFor (G := G) h hl mono timely good (sure_divisors l o c hc) heavy))))
  exact prob_mono fun o _ bad ⟨y, hy, v, hv, g⟩ => bad ⟨v, List.mem_filterMap.2 ⟨y, hy, hv⟩, g⟩

/-- The run is coupled with a run with exact uniform choices. -/
private theorem prob_runs : ((runs γ Q n m q bsq binf δ x).prob (askLaws (fun _ => sisBd m bsq) 𝒪.spec)
    fun l => ¬∃ v ∈ l, G (smallFactor n m q bsq binf δ) v) ≤ .ofReal (2⁻¹ ^ n) := by
  set l := smallL Q n m q bsq binf δ x
  have coupling : (l * 2⁻¹ ^ (n + 2 + Nat.clog 2 l) : ℝ) ≤ 2⁻¹ ^ (n + 2) :=
    mul_half_pow_le (Nat.cast_le_two_pow_clog l) (add_comm ..).le
  calc _ ≤ _ + ENNReal.ofReal (l * 2⁻¹ ^ (n + 2 + Nat.clog 2 l)) := prob_toBits events_exactRuns _
    _ ≤ .ofReal (2⁻¹ ^ (n + 2)) + .ofReal (2⁻¹ ^ (n + 1)) + .ofReal (2⁻¹ ^ (n + 2)) :=
        add_le_add (prob_exactRuns (G := G) h hl h𝒪 mono timely good) (ENNReal.ofReal_le_ofReal coupling)
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end

omit [NeZero q] in
private theorem plugs {γ : Type} {t : Alg (SisAsk n m q) γ} {b b' : ℕ} (𝒪 : SisOrc n m q) :
    Plugs (fun _ => b) t query (askLaws (fun _ => b') 𝒪.spec) (𝒪.clip fun _ => b').spec :=
  ⟨fair_ask, fun y _ => .of_dist (dist_query y) rfl⟩

open Classical in
/-- P02, proof of Theorem 11.1: the selection from the lattice vectors among the outputs is as good as each output. -/
private theorem minima_select {B : RatMatrix n n} (hB : Common.HasIndependentColumns B) {l : List (Fin n → QVec n)} {v}
    (hv : v ∈ l) {γ : ℝ} (g : (MinimaFiltration n γ).IsSolution B v) :
    (MinimaFiltration n γ).IsSolution B
      (toFn (greedy (cols B ++ (l.flatMap List.ofFn).filter (· ∈ listSpan ℤ (cols B))))) := by
  have mem {u} : u ∈ listSpan ℤ (cols B) ↔ toSpace u ∈ Common.latticeOf B := lat_eq_latL B ▸ mem_spanZ
  have all : ∀ u ∈ cols B ++ (l.flatMap List.ofFn).filter (· ∈ listSpan ℤ (cols B)), toSpace u ∈ Common.latticeOf B :=
    List.forall_mem_append.2 ⟨fun u hu => mem.1 (subset_span hu), fun u hu => mem.1
      (by simpa using (List.mem_filter.1 hu).2)⟩
  refine ApproxMinima.sol hB (approxMinima_greedy (Common.isLat_latP B) all fun x hx =>
    spanLe_le_of_mem (fun i => ?_) _ (g.2 x hx))
  have listed : v i ∈ l.flatMap List.ofFn := List.mem_flatMap.2 ⟨v, hv, List.mem_ofFn.2 ⟨i, rfl⟩⟩
  exact List.mem_append_right _ (List.mem_filter.2 ⟨listed, decide_eq_true (mem.2 (g.1.1 i))⟩)

open Classical in
@[inherit_doc minima_select]
private theorem closest_select {x : RatMatrix k k × QVec k} {l : List (QVec k)} {v} (hv : v ∈ l) {γ : ℝ}
    (g : (CVP k γ).IsSolution x v) :
    ∃ w ∈ Common.closest x.2 (l.filter (· ∈ listSpan ℤ (cols x.1))), (CVP k γ).IsSolution x w := by
  have kept : v ∈ l.filter (· ∈ listSpan ℤ (cols x.1)) :=
    List.mem_filter.2 ⟨hv, decide_eq_true (mem_spanZ.2 ((lat_eq_latL x.1).le g.1))⟩
  obtain ⟨w, e, hw, le⟩ := exists_closest_list x.2 kept
  exact ⟨w, e, (lat_eq_latL x.1).ge (mem_spanZ.1 (by simpa using (List.mem_filter.1 hw).2)), le.trans g.2⟩

end

/-! ### The running time -/

variable {Γ : Ctx} {n m q bsq binf : Γ.ι → ℕ} {δ : Γ.ι → ℚ}

variable (Γ n m q bsq binf δ) in
/-- The numbers of Theorem 11.1 are given, and `n`, `m`, `β_∞` and `1/δ` are polynomially bounded. -/
structure SmallGiven : Prop where
  valid : ∀ i, SmallNumbers (n i) (m i) (q i) (bsq i) (binf i) (δ i)
  inv_δ : PBd Γ fun i => ⌈1 / δ i⌉₊
  n : PolyU Γ n
  m : PolyU Γ m
  q : Poly Γ q
  bsq : Poly Γ bsq
  binf : PolyU Γ binf
  δ : Poly Γ δ

/-- The situations with a divisor `c ≤ β_∞` of `q`. -/
abbrev withDivisor (Γ : Ctx) (q binf : Γ.ι → ℕ) : Ctx := Γ.ext (fun _ => ℕ) fun i c => c ∣ q i ∧ 1 ≤ c ∧ c ≤ binf i

namespace SmallGiven

variable (g : SmallGiven Γ n m q bsq binf δ)
include g

local_rules [weakenSub] SmallGiven

theorem cap : PolyU Γ fun i => cap (m i) (bsq i) (binf i) :=
  .of_bd (by poly [P02.cap]) ((g.m.bd.mul (g.binf.bd.pow 2)).of_le fun _ => min_le_right ..)

theorem large : Poly Γ fun i => Large (n i) (q i) (P02.cap (m i) (bsq i) (binf i)) := by poly [Large, g.cap]

theorem probes : PolyU Γ fun i => probes (n i) (δ i) :=
  .of_bd (by poly [P02.probes]) ((((PBd.const 4).mul g.n.bd).mul g.inv_δ).of_le fun i =>
    by simpa [P02.probes] using Nat.ceil_div_le (4 * n i) (δ i))

variable (hl : ∀ i, ¬Large (n i) (q i) (P02.cap (m i) (bsq i) (binf i)))
include hl

/-- The numbers for a divisor are given as Proposition 11.6 needs them. -/
theorem tower : Tw.Given (withDivisor Γ q binf) fun p =>
    divTw (n p.1) (m p.1) (q p.1) (bsq p.1) (binf p.1) (δ p.1) p.2.1 where
  valid p := (g.valid p.1).tower p.2.2
  n := g.n.weaken
  m := g.m.weaken
  q := .of_bd (g.q.weaken.nat_div .var) ((((PBd.const (cA ^ 2)).mul g.cap.bd).mul g.n.bd).mul g.n.bd |>.weaken.of_le
    fun p => (Nat.div_le_self ..).trans ((Nat.le_self_pow two_ne_zero _).trans (lt_of_not_large (hl p.1)).le))
  bsq := g.cap.toPoly.weaken.nat_div (Poly.var.nat_pow (.un_const 2))
  δ := g.δ.weaken.rat_div ((Poly.const 2).rat_mul g.binf.toPoly.weaken.rat_natCast)
  inv_δ := (((PBd.const 2).mul g.binf.bd).mul g.inv_δ).weaken.of_le fun p => by
    simpa [divTw, Tw.ofNumbers] using Nat.ceil_div_le (2 * binf p.1) (δ p.1)
  inv_ω := ((PBd.const 2).mul g.cap.bd).weaken.of_le fun p => Nat.ceil_le.2 (mod_cast (g.valid p.1).inv_ω_le p.2.2)

variable {β γ : Γ.ι → Type} [∀ i, Enc (β i)] {x : ∀ i, β i} (s : MadeGuest) (hx : Poly Γ x)
include hx

private theorem smallL : Poly Γ fun i => smallL s.oalg (n i) (m i) (q i) (bsq i) (binf i) (δ i) (x i) := by
  have list : Poly Γ fun i => (List.range' 1 (binf i)).filter (· ∣ q i) := by poly
  have limit := s.oalg.poly_time ((g.tower hl).input hx.weaken).wordsOf.list_length (g.tower hl).told.toPoly
  have sum : Poly Γ fun i => (((List.range' 1 (binf i)).filter (· ∣ q i)).map
      (runLimit s.oalg (n i) (m i) (q i) (bsq i) (binf i) (δ i) (x i))).sum := by
    refine (Poly.list_map list (limit.le (Ctx.Le.refl.ext.cut .var fun p => ?_))).nat_list_sum
    have mem := p.2.2
    simp at mem
    omega
  poly [P02.smallL, g.probes]

variable [∀ i, Enc (γ i)] [∀ i, Dec (γ i)] (hγ : PolyDec Γ γ)
include hγ

private theorem brisk_runFor :
    Brisk (withDivisor Γ q binf) (fun p => choiceAns fun _ => sisBd (m p.1) (bsq p.1)) fun p =>
      runFor (γ p.1) s.oalg (n p.1) (m p.1) (q p.1) (bsq p.1) (binf p.1) (δ p.1) (x p.1) p.2.1 := by
  have T := g.tower hl
  exact (s.fast_clocked T.told (T.input hx.weaken) (.matrix (.fin T.n) (.fin T.m) (.zmod T.q.toPoly)) hγ.weaken
    (readable_sis T.m T.bsq)).brisk_via quick_exact (by poly [brisk_divText, bd_sisBd])

private theorem brisk_runs : Brisk Γ (fun i => askAns fun _ => sisBd (m i) (bsq i)) fun i =>
    runs (γ i) s.oalg (n i) (m i) (q i) (bsq i) (binf i) (δ i) (x i) := by
  have bits := (g.n.un_add (.un_const 2)).un_add ((Poly.const 2).un_clog (g.smallL hl s hx))
  have found := brisk_divisors g.n g.m g.q g.bsq g.binf (bd_sisBd g.m g.bsq) g.probes
  have ideal : Brisk Γ (fun i => choiceAns fun _ => sisBd (m i) (bsq i)) fun i =>
      exactRuns (γ i) s.oalg (n i) (m i) (q i) (bsq i) (binf i) (δ i) (x i) := by
    refine found.bind ((Feas.mapA .var (.step_bind .var ?_)).bind (.pure (by poly)))
    exact (g.brisk_runFor hl s hx hγ).le
      (Ctx.Le.refl.ext.ext.cut .var fun p => sure_divisors _ p.1.2.2 _ p.2.2)
  exact .step_share bits fun bits => brisk_toBits bits ideal.weaken

end SmallGiven

/-- The two algorithms of Theorem 11.1: success probability and running time. -/
structure SmallTexts : Prop where
  minima : ∀ {Q} {n m q bsq binf : ℕ} [NeZero m] [NeZero q] {δ : ℚ} {𝒪 : SisOrc n m q} {B : RatMatrix n n}, Towers₁ Q →
    SmallNumbers n m q bsq binf δ → δ ≤ 𝒪.success (SISIn n m q (smallSet m bsq binf)) (uniformLaw _) →
      Common.HasIndependentColumns B → (small₁ Q n m q bsq binf δ B).prob (askLaws (fun _ => sisBd m bsq) 𝒪.spec)
      (fun o => ¬∃ v ∈ o, (MinimaFiltration n (smallFactor n m q bsq binf δ)).IsSolution B v) ≤ .ofReal (2⁻¹ ^ n)
  closest : ∀ {Q} {k m q bsq binf : ℕ} [NeZero m] [NeZero q] {δ : ℚ} {𝒪 : SisOrc (k + 1) m q}
    {x : RatMatrix k k × QVec k}, Towers₂ Q → SmallNumbers (k + 1) m q bsq binf δ →
    δ ≤ 𝒪.success (SISIn (k + 1) m q (smallSet m bsq binf)) (uniformLaw _) → Common.HasIndependentColumns x.1 →
    (small₂ Q k m q bsq binf δ x).prob (askLaws (fun _ => sisBd m bsq) 𝒪.spec)
      (fun o => ¬∃ v ∈ o, (CVP k (smallFactor (k + 1) m q bsq binf δ)).IsSolution x v) ≤ .ofReal (2⁻¹ ^ (k + 1))
  minima_time : ∀ {Γ : Ctx} {n m q bsq binf : Γ.ι → ℕ} [∀ i, NeZero (m i)] [∀ i, NeZero (q i)] {δ : Γ.ι → ℚ}
    {B : ∀ i, RatMatrix (n i) (n i)} {Q : PolyOracleProgram}, Q.IsMadeGuest →
      SmallGiven Γ n m q bsq binf δ → Poly Γ B → (∀ i, Common.HasIndependentColumns (B i)) →
    Fast Γ (fun i _ => sisBd (m i) (bsq i)) fun i => small₁ Q (n i) (m i) (q i) (bsq i) (binf i) (δ i) (B i)
  closest_time : ∀ {Γ : Ctx} {k m q bsq binf : Γ.ι → ℕ} [∀ i, NeZero (m i)] [∀ i, NeZero (q i)] {δ : Γ.ι → ℚ}
    {x : ∀ i, RatMatrix (k i) (k i) × QVec (k i)} {Q : PolyOracleProgram}, Q.IsMadeGuest →
      SmallGiven Γ (k · + 1) m q bsq binf δ → Poly Γ x → (∀ i, Common.HasIndependentColumns (x i).1) →
    Fast Γ (fun i _ => sisBd (m i) (bsq i)) fun i => small₂ Q (k i) (m i) (q i) (bsq i) (binf i) (δ i) (x i)

/-- P02 Theorem 11.1, P03 Theorem 4.6. -/
theorem thm_small : SmallTexts where
  minima {_ n m q bsq binf _ _ δ 𝒪 B} timely h h𝒪 hB := by
    refine prob_step_bind.trans_le ?_
    simp only [decide_eq_true_eq]
    split_ifs with hl
    · have factor : cA * √(cap m bsq binf) * √(n * logb 2 (n * m / δ)) ≤ smallFactor n m q bsq binf δ := by
        have δ₀ : (0 : ℝ) < δ := by exact_mod_cast h.pos
        refine h.thmA_le (by positivity [h.two_le_n, h.two_le_m]) ?_
        gcongr ?_ / _
        exact le_mul_of_one_le_right (by positivity) (one_le_sqrt.2 (mod_cast h.one_le_cap))
      have thmA := (prob_thmA₁ (h.sis hl) (success_clip_cap h𝒪) hB).trans
        (ENNReal.ofReal_le_ofReal (half_pow_le (show n ≤ _ by omega)))
      refine ((plugs 𝒪).prob_le _).trans (le_trans ?_ thmA)
      exact prob_mono fun o _ bad ⟨v, hv, g, _⟩ => bad ⟨v, hv, minima_mono g factor⟩
    · have runs := prob_runs (G := fun γ v => (MinimaFiltration n γ).IsSolution B v) h hl h𝒪
        (fun le g => minima_mono g le)
        (timely n m B hB) fun _ _ _ _ valid success => prop_tower.minima valid success hB
      refine prob_greedy.trans_le (le_trans ?_ runs)
      exact prob_mono fun l _ bad ⟨v, hv, g⟩ => bad ⟨_, rfl, minima_select hB hv g⟩
  closest {_ k m _ _ _ _ _ δ 𝒪 x} timely h h𝒪 hx := by
    have mono {a b v} (le : a ≤ b) (g : (CVP k a).IsSolution x v) : (CVP k b).IsSolution x v := (sub_CVP le x hx).2 v g
    refine prob_step_bind.trans_le ?_
    simp only [decide_eq_true_eq]
    split_ifs with hl
    · have δ₀ : (0 : ℝ) < δ := by exact_mod_cast h.pos
      have factor := h.thmA_le (by positivity [h.two_le_m, h.one_le_cap]) le_rfl
      have thmA := (prob_thmA₂ (h.sis hl) (success_clip_cap h𝒪) hx).trans
        (ENNReal.ofReal_le_ofReal (half_pow_le (show k + 1 ≤ _ by omega)))
      refine ((plugs 𝒪).prob_le _).trans (le_trans ?_ thmA)
      exact prob_mono fun o _ bad ⟨v, hv, g⟩ => bad ⟨v, hv, mono factor g⟩
    · have runs := prob_runs (G := fun γ v => (CVP k γ).IsSolution x v) h hl h𝒪 mono (timely k m x hx)
        fun _ _ _ _ valid success => prop_tower.closest valid success hx
      refine prob_closest.trans_le (le_trans ?_ runs)
      exact prob_mono fun l _ bad ⟨v, hv, g⟩ => bad (closest_select hv g)
  minima_time {_ n m q bsq binf _ _ _ _ _} made g hB basis := by
    obtain ⟨s, rfl⟩ := made
    have g' {R} := g.weakenSub (R := R)
    refine .of_brisk (.step_test g.large ?_ (.bind ?_ (.bind (.step _ ?_)
      (.bind (.compute (brisk_greedyText .var)) (.pure ?_))))) (readable_sis g.m g.bsq)
    · exact (fast_thmA₁ g'.m g'.q g'.cap.toPoly g'.δ g'.inv_δ g'.n hB.weakenSub (fun p => (g.valid p.1).sis p.2)
        fun p => basis p.1).brisk_via quick_ask (feas_query .var (bd_sisBd g'.m g'.bsq).weaken)
    · exact g'.brisk_runs (·.2) s hB.weakenSub (polyDec_vecs (.fin g'.n) (.fin g'.n))
    · have hc := (poly_cols_sq hB).weakenSub (R := fun i => ¬Large (n i) (q i) (cap (m i) (bsq i) (binf i)))
      exact hc.weaken.list_append
        (poly_filter_spanZ g'.n.weaken hc.weaken (Poly.var.list_flatMap (.list_ofFn g'.n.weaken⁺ (by poly))))
    · exact .some (poly_toFn g'.n.weaken⁺ .var)
  closest_time {_ k m q bsq binf _ _ _ _ _} made g hx basis := by
    obtain ⟨s, rfl⟩ := made
    have g' {R} := g.weakenSub (R := R)
    have hn := hx.snd.enum_of_fun.un
    refine .of_brisk (.step_test g.large ?_ (.bind ?_ (.bind (.step _ ?_)
      (.step _ (closest.poly hx.snd.weaken⁺ .var))))) (readable_sis g.m g.bsq)
    · exact (fast_thmA₂ g'.m g'.q g'.cap.toPoly g'.δ g'.inv_δ hn.weakenSub hx.weakenSub
        (g'.cap.bd.of_le fun _ => Nat.sqrt_le_self _) (fun p => (g.valid p.1).sis p.2) fun p => basis p.1).brisk_via
        quick_ask (feas_query .var (bd_sisBd g'.m g'.bsq).weaken)
    · exact g'.brisk_runs (·.2) s hx.weakenSub (polyDec_vec (.fin hn.weakenSub))
    · exact poly_filter_spanZ hn.weaken⁺ (poly_cols hn hx.fst).weaken⁺ .var

end QL.P02
