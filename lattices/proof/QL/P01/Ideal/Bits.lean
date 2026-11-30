/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Short.Tower
import QL.Algo.Lattice.Rat.Reduce
import QL.Poly.Tactic.Reuse.Keep
import QL.Num.Logs.Basic
public import QL.P01.Ideal.Recursion
import QL.NumberField.Ideal.Iso

/-! # The executions in Algorithm 30.3 and the bit lengths of their inputs (Proposition 30.4(b)); the count in the
proof of Theorem 26.3(a) -/

public section

namespace QL.NumberFields

open NumberField Matrix Module FractionalIdeal Alg Sampler
open scoped ENNReal

section One

variable {K : Type} [Field K] [NumberField K] {C₂ : ℕ}

local notation "n" => finrank ℚ K
local notation "k" => conjugationCount K

/-! ## The ideals in the recursion tree -/

/-- The ideals in the input of a call at depth `i` of the recursion tree of Algorithm 30.3. -/
inductive AtDepth (𝔳 : Conjugation K → FractionalIdealOf K) : ℕ → FractionalIdealOf K → Prop
  | root (c) : AtDepth 𝔳 0 (𝔳 c)
  | child {i I} (c) : AtDepth 𝔳 i I → AtDepth 𝔳 (i + 1) (twists I c)

variable {𝔳 : Conjugation K → FractionalIdealOf K} {i j q₁ q₂ : ℕ} {I : FractionalIdealOf K}

/-- An ideal at depth `i` is a product of `2^i` conjugates of one of the `𝔳_c`. -/
theorem AtDepth.eq_prod (h : AtDepth 𝔳 i I) :
    ∃ c, ∃ l : List (K ≃ₐ[ℚ] K), l.length = 2 ^ i ∧ I = (l.map fun τ => mapIdeal τ (𝔳 c)).prod := by
  induction h with
  | root c => exact ⟨c, [1], rfl, by simpa using FractionalIdeal.ext fun x => by simp [mem_mapIdeal, AlgEquiv.aut_one]⟩
  | child c' _ ih =>
    obtain ⟨c, l, hl, rfl⟩ := ih
    refine ⟨c, l ++ l.map (c'.1 * ·), by simp [hl, pow_succ, mul_two], ?_⟩
    rw [twists, List.map_append, List.prod_append, mapIdeal, map_list_prod, List.map_map, List.map_map]
    congr 3 with τ x
    exact mem_mapIdeal.trans (mem_mapIdeal.trans (mem_mapIdeal (τ := c'.1 * τ)).symm)

/-- `2^i ≤ 4n` at every depth `i ≤ j < j₁`. -/
theorem two_pow_le [GaloisOverReal K] (hi : i ≤ j) (hj : j < jOne n) : 2 ^ i ≤ 4 * n :=
  (Nat.pow_le_pow_right two_pos (hi.trans hj.le)).trans (bigA_bounds (K := K) le_rfl).two_pow_le

private theorem Between.map (h : Between I q₁ q₂) (τ : K ≃ₐ[ℚ] K) : Between (mapIdeal τ I) q₁ q₂ := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, e⟩ := h.low _ (hx.map τ.symm.toRingHom.toIntAlgHom)
    exact ⟨τ y, mem_mapIdeal.2 (by simpa), by simpa using congrArg τ e⟩
  · simpa using (h.up _ (mem_mapIdeal.1 hx)).map τ.toRingHom.toIntAlgHom

/-- `q₂^(2^i) 𝓞_K ⊆ q₁^(2^i) 𝔳 ⊆ 𝓞_K` at depth `i`. -/
theorem AtDepth.between (h : AtDepth 𝔳 i I) (h𝔳 : ∀ c, Between (𝔳 c) q₁ q₂) : Between I (q₁ ^ 2 ^ i) (q₂ ^ 2 ^ i) := by
  obtain ⟨c, l, hl, rfl⟩ := h.eq_prod
  rw [← hl]
  clear hl h
  induction l with
  | nil => simpa using .one
  | cons τ l ih => simpa [pow_succ'] using ((h𝔳 c).map τ).mul ih

/-- `q 𝔳_c ⊆ 𝓞_K` for all `c` gives `ν ≤ q`. -/
private theorem nuMax_le (h𝔳 : ∀ c, 𝔳 c ≠ 0) {q : ℕ} (q_pos : 0 < q) (up : ∀ c, ∀ x ∈ 𝔳 c, IsIntegral ℤ (q * x)) :
    nuMax 𝔳 ≤ q := by
  have q_ne : (q : K) ≠ 0 := Nat.cast_ne_zero.2 q_pos.ne'
  refine Real.iSup_le (fun c => ?_) q.cast_nonneg
  have subset : 𝔳 c ≤ spanSingleton _ (q : K)⁻¹ := fun x hx =>
    (mem_spanSingleton _).2 ⟨⟨_, up c x hx⟩, show (q * x) * (q : K)⁻¹ = x by field_simp⟩
  have norm_span : absNorm (spanSingleton _ (q : K)⁻¹ : FractionalIdealOf K) = (q : ℚ)⁻¹ ^ n := by
    rw [absNorm_span_singleton, show (q : K)⁻¹ = algebraMap ℚ K (q : ℚ)⁻¹ by simp, Algebra.norm_algebraMap]
    simp
  have le_norm : (q : ℝ)⁻¹ ^ n ≤ absNorm (𝔳 c) := by
    simpa [norm_span] using (Rat.cast_le (K := ℝ)).2 (absNorm_le_of_le (h𝔳 c) subset)
  have hn : (0 : ℝ) < n := mod_cast finrank_pos
  calc (absNorm (𝔳 c) : ℝ) ^ (-1 / n : ℝ) ≤ ((q : ℝ)⁻¹ ^ n) ^ (-1 / n : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) le_norm (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn.le)
    _ = q := by logs [q_pos, hn]

/-- `q₂ 𝓞_K ⊆ q₁ 𝔳_c ⊆ 𝓞_K` for all `c`, with `q₁, q₂ ≤ 2^h`. -/
@[expose] def Framed (𝔳 : Conjugation K → FractionalIdealOf K) (h : ℕ) : Prop :=
  ∃ q₁ ∈ Set.Ioc 0 (2 ^ h), ∃ q₂ ∈ Set.Ioc 0 (2 ^ h), ∀ c, Between (𝔳 c) q₁ q₂

theorem PiNear.framed {h : ℕ} : PiNear h 𝔳 → Framed 𝔳 (2 * h) := fun ⟨q, ⟨pos, le⟩, between⟩ =>
  have square : q * q ≤ 2 ^ (2 * h) := by grw [le, ← pow_add, two_mul]
  ⟨q, ⟨pos, (Nat.le_mul_self q).trans square⟩, q * q, ⟨by positivity, square⟩, between⟩

private theorem Framed.twists {h : ℕ} : Framed (fun _ => I) h → Framed (twists I) (h + h) :=
  fun ⟨_, h₁, _, h₂, between⟩ =>
    have square {q : ℕ} (hq : q ∈ Set.Ioc 0 (2 ^ h)) : q * q ∈ Set.Ioc 0 (2 ^ (h + h)) :=
      ⟨Nat.mul_pos hq.1 hq.1, (Nat.mul_le_mul hq.2 hq.2).trans_eq (pow_add ..).symm⟩
    ⟨_, square h₁, _, square h₂, fun c => (between c).mul ((between c).map c.1)⟩

/-- The input is that of a call at some depth `i` of a recursion tree, and `q₁^(2^i), q₂^(2^i) ≤ 2^h`. -/
private def Deep (𝔳 : Conjugation K → FractionalIdealOf K) (h : ℕ) : Prop :=
  ∃ (𝔯 : Conjugation K → FractionalIdealOf K) (i q₁ q₂ : ℕ), (∀ c, Between (𝔯 c) q₁ q₂) ∧ (∀ c, AtDepth 𝔯 i (𝔳 c)) ∧
    q₁ ^ 2 ^ i ∈ Set.Ioc 0 (2 ^ h) ∧ q₂ ^ 2 ^ i ∈ Set.Ioc 0 (2 ^ h)

/-- The least `h` with `Deep 𝔳 h`. -/
private noncomputable def height (𝔳 : Conjugation K → FractionalIdealOf K) : ℕ := sInf {h | Deep 𝔳 h}

variable [Based K]

section Height

variable (h𝔳 : ∀ c, 𝔳 c ≠ 0)
include h𝔳

omit [Based K] h𝔳 in
private theorem Framed.deep {h : ℕ} : Framed 𝔳 h → Deep 𝔳 h :=
  fun ⟨q₁, h₁, q₂, h₂, between⟩ => ⟨𝔳, 0, q₁, q₂, between, .root, by simpa using h₁, by simpa using h₂⟩

/-- Proof of 30.4(b): integers `q₁`, `q₂` of polynomially many bits exist for all `𝔳_c`. -/
theorem framed_of_leafCount {b : ℕ} (hb : ∀ c, leafCount (𝔳 c) ≤ b) : Framed 𝔳 (2 * (k * (3 * (n * b)))) := by
  have each c : Near (3 * (n * b)) (𝔳 c) := (near_leafCount (𝔳 c)).of_le (by grw [hb c])
  simpa [conjCount_eq] using (PiNear.of_forall fun c => (each c).pi (h𝔳 c)).framed

private theorem deep_height : Deep 𝔳 (height 𝔳) :=
  have framed := framed_of_leafCount h𝔳 fun c => Finset.le_sup (f := fun c => leafCount (𝔳 c)) (Finset.mem_univ c)
  Nat.sInf_mem (s := {h | Deep 𝔳 h}) ⟨_, framed.deep⟩

private theorem between_height (c) :
    ∃ q₁ ∈ Set.Ioc 0 (2 ^ height 𝔳), ∃ q₂ ∈ Set.Ioc 0 (2 ^ height 𝔳), Between (𝔳 c) q₁ q₂ :=
  have ⟨_, _, _, _, between, depth, h₁, h₂⟩ := deep_height h𝔳
  ⟨_, h₁, _, h₂, (depth c).between between⟩

private theorem height_twists (c) : height (twists (𝔳 c)) ≤ 2 * height 𝔳 := by
  obtain ⟨𝔯, i, q₁, q₂, between, depth, h₁, h₂⟩ := deep_height h𝔳
  have square {x : ℕ} (hx : x ^ 2 ^ i ∈ Set.Ioc 0 (2 ^ height 𝔳)) :
      x ^ 2 ^ (i + 1) ∈ Set.Ioc 0 (2 ^ (2 * height 𝔳)) := by
    rw [pow_succ, mul_comm 2, pow_mul, pow_mul]
    exact ⟨pow_pos hx.1 2, Nat.pow_le_pow_left hx.2 2⟩
  exact Nat.sInf_le ⟨𝔯, i + 1, q₁, q₂, between, (depth c).child, square h₁, square h₂⟩

private theorem nuMax_le_height : nuMax 𝔳 ≤ 2 ^ height 𝔳 :=
  have ⟨_, _, _, _, between, depth, h₁, _⟩ := deep_height h𝔳
  (nuMax_le h𝔳 h₁.1 fun c => ((depth c).between between).up).trans (mod_cast h₁.2)

end Height

/-! ## The numbers `T` and the Gram matrices -/

variable [Enumeration (Conjugation K)]

namespace PosQuery.Valid

variable {q : PosQuery K} (h : q.Valid) (c : Conjugation K)
include h

/-- `α b_ω(x, x) ≥ b_c(x, x) ≥ 1` for `x` in the basis of `Λ_c`. -/
theorem diag_mem (i) : ((q.P c).G i i : ℚ) ∈ Set.Icc 1 (q.α * traceForm (omega K) ((q.P c).e i) ((q.P c).e i)) := by
  have pos : (0 : ℚ) < (q.P c).G i i := (h.form c).diag_pos
  refine ⟨mod_cast pos, ?_⟩
  simpa using (h.le c).diag_nonneg (i := i)

/-- The entries of the Gram matrix of `b_c` are bounded by the largest of the numbers `α b_ω(x, x)`. -/
theorem abs_entry_le {B : ℚ} (hB : ∀ i, q.α * traceForm (omega K) ((q.P c).e i) ((q.P c).e i) ≤ B) (i j) :
    |((q.P c).G i j : ℚ)| ≤ B :=
  (h.form c).posSemidef.abs_apply_le (fun l => (h.diag_mem c l).2.trans (hB l)) i j

/-- The lower bound for `T`, from `T² ≥ α`. -/
theorem one_le_sq_mul [GaloisOverReal K] {r} (hr : q.Correct C₂ r) (i) :
    1 ≤ r.1 ^ 2 * traceForm (omega K) ((q.P c).e i) ((q.P c).e i) :=
  calc (1 : ℚ) ≤ (q.P c).G i i := (h.diag_mem c i).1
    _ ≤ q.α * traceForm (omega K) ((q.P c).e i) ((q.P c).e i) := (h.diag_mem c i).2
    _ ≤ _ := mul_le_mul_of_nonneg_right hr.le (isOmega_omega.traceForm_nonneg _)

end PosQuery.Valid

/-- The numbers `b_ω(x, x)` for `x` in the basis of `Λ_c`. -/
private noncomputable def cutSquares (𝔳 : Conjugation K → FractionalIdealOf K) (c : Conjugation K)
    (l : Fin (finrank ℤ (c.cut (𝔳 c)))) : ℚ :=
  traceForm (omega K) (cutBasis 𝔳 c l) (cutBasis 𝔳 c l)

variable (C₂) in
/-- What Proposition 30.4(a) says of the output, and the lower bound for `T`. -/
private structure FormAns (j : ℕ) (𝔳 : Conjugation K → FractionalIdealOf K) (r : Scaled K) :
    Prop extends FormOut C₂ (omega K) 𝔳 j r where
  lower : ∀ c l, 1 ≤ r.1 ^ 2 * cutSquares 𝔳 c l

variable (𝔳) in
/-- A bound for the heights of the bases of the `Λ_c`, over `n`. -/
private noncomputable def cutHeight : ℕ := 2 * (2 * height 𝔳 + 5 * leafCount (1 : K))

omit [Enumeration (Conjugation K)] in
private theorem htOn_cutBasis (h𝔳 : ∀ c, 𝔳 c ≠ 0) (c) : HtOn (n * cutHeight 𝔳) fun x => ∃ l, x = cutBasis 𝔳 c l :=
  have ⟨_, h₁, _, h₂, between⟩ := between_height h𝔳 c
  (c.htOn_cut between h₁ h₂).of_le (by rw [cutHeight, mul_left_comm, mul_assoc])

private theorem cutSquares_le [GaloisOverReal K] (h𝔳 : ∀ c, 𝔳 c ≠ 0) (c l) :
    cutSquares 𝔳 c l ≤ 2 ^ (n + 2 * (n * cutHeight 𝔳) + 1) :=
  traceForm_omega_le ((htOn_cutBasis h𝔳 c).mono fun _ e => ⟨l, e⟩)

private theorem FormAns.den_le [GaloisOverReal K] {r} (h : FormAns C₂ j 𝔳 r) (h𝔳 : ∀ c, 𝔳 c ≠ 0) :
    r.1.den ≤ 2 ^ (n + 2 * (n * cutHeight 𝔳) + 1) :=
  have c : Conjugation K := conjAt (Classical.arbitrary _)
  den_le_of_one_le h.pow (h.lower c ⟨0, (isBasis_cutBasis h𝔳 c).pos⟩) (cutSquares_le h𝔳 ..)

private theorem den_maxOf_le {ι : Type} [Enumeration ι] {α : ι → ℚ} {d : ℕ} (h : ∀ a, (α a).den ≤ 2 ^ d) :
    (maxOf α).den ≤ 2 ^ d := by
  refine List.foldlRecOn (motive := fun y : ℚ => y.den ≤ 2 ^ d) _ max Nat.one_le_two_pow fun y hy z hz => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
  rcases max_choice y (α a) with e | e <;> rw [e]
  exacts [hy, h a]

private theorem ht_dualGram [GaloisOverReal K] (h𝔳 : ∀ c, 𝔳 c ≠ 0) (c) :
    Ht (n ^ 2 * (n * (288 * leafCount (1 : K) ^ 2) + 4 * cutHeight 𝔳 + 7)) (innGram (omega K) (cutBasis 𝔳 c))⁻¹ := by
  have rank := (isBasis_cutBasis h𝔳 c).le
  refine (ht_innGram rank htOn_omega (htOn_cutBasis h𝔳 c)).inv.mono ?_
  grw [Fintype.card_fin, rank]
  exact le_of_eq (by ring)

/-- The denominator of `α` for `j = 0`, from those of the Gram matrices of the dual bases. -/
private theorem den_baseQuery_le [GaloisOverReal K] (h𝔳 : ∀ c, 𝔳 c ≠ 0) :
    (baseQuery 𝔳).α.den ≤ 2 ^ (leafCount (1 : K) * (36 * leafCount (1 : K) ^ 2 + cutHeight 𝔳 + 1)) := by
  refine den_maxOf_le fun c => ?_
  obtain ⟨d, pos, hd, inv⟩ := ht_iff.1 (ht_dualGram h𝔳 c)
  have den : Den (1 * (d * 1))
      (∑ i, quad (innGram (omega K) (cutBasis 𝔳 c))⁻¹ (ratV (reduced (omega K) (cutBasis 𝔳 c) i))) :=
    .sum fun _ _ => Den.sum (s := .univ) fun a _ =>
      (Den.intCast _).mul (Den.sum (s := .univ) fun a' _ => (inv a a').den.mul (.intCast _))
  refine (den.den_le (by omega)).trans ((by omega : _ ≤ d).trans (hd.trans (Nat.pow_le_pow_right two_pos ?_)))
  obtain ⟨a, -, ha, -⟩ := exists_degree_eq_succ K
  calc _ ≤ 8 * n ^ 4 * (36 * leafCount (1 : K) ^ 2 + cutHeight 𝔳 + 1) := by rw [ha]; ring_nf; omega
    _ ≤ _ := by grw [Described.dim_pow_four_le (1 : K)]

/-- The Gram matrix of `b_c` is integral, with entries bounded by the largest of the numbers `α b_ω(x, x)`. -/
private theorem leafCount_gram_le [GaloisOverReal K] (h𝔳 : ∀ c, 𝔳 c ≠ 0) {α : ℚ} {a : ℕ}
    {G : ∀ c : Conjugation K, Matrix (Fin (finrank ℤ (c.cut (𝔳 c)))) (Fin (finrank ℤ (c.cut (𝔳 c)))) ℤ}
    (ok : PosQuery.Valid ⟨fun c => ⟨_, cutBasis 𝔳 c, G c, 0⟩, α⟩) (hα : α ≤ 2 ^ a) (c) :
    leafCount (G c) ≤ leafCount (1 : K) * (a + 2 * cutHeight 𝔳 + 2 + 2) := by
  have entries := ok.abs_entry_le c fun l =>
    mul_le_mul hα (cutSquares_le h𝔳 c l) (isOmega_omega.traceForm_nonneg _) (by positivity)
  have ht : Ht (n ^ 2 * (a + 2 * cutHeight 𝔳 + 2)) (ratM (G c)) := .intCast fun l l' => by
    obtain ⟨d, -, hd, -⟩ := exists_degree_eq_succ K
    refine le_trans (mod_cast entries l l') ((pow_add ..).ge.trans (pow_le_pow_right₀ one_le_two ?_))
    rw [hd]
    ring_nf
    omega
  refine le_trans ?_ (ht.leafCount_le_of_degree (isBasis_cutBasis h𝔳 c).le (isBasis_cutBasis h𝔳 c).le)
  exact leafCount_fun_mono (ratM (G c)).row fun l => leafCount_fun_mono _ fun l' =>
    (Nat.le_add_right ..).trans_eq (leafCount_intCast _).symm

section Scale

variable [GaloisOverReal K] (hC : 1 ≤ C₂)
include hC

/-- Proof of 30.4(b): the upper bound for `lg T` follows from (a). -/
theorem FormOut.abs_le {h : ℕ} {r} (o : FormOut C₂ (omega K) 𝔳 j r) (hν : nuMax 𝔳 ≤ 2 ^ h) :
    |r.1| ≤ 2 ^ ((bigA K C₂).size + 3 * n + h) := by
  rw [abs_of_pos o.pos, ← Rat.cast_le (K := ℝ)]
  push_cast
  have hA : (1 : ℝ) ≤ bigA K C₂ := mod_cast (bigA_bounds hC).one_le
  have hn : (1 : ℝ) ≤ n := mod_cast finrank_pos
  have base : (1 : ℝ) ≤ 2 ^ n * n ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ hn)
  calc (r.1 : ℝ) ≤ _ := o.le
    _ ≤ bigA K C₂ * (2 ^ n * n ^ 2) * nuMax 𝔳 := by
      gcongr
      · exact Real.rpow_le_self_of_one_le hA (sub_le_self _ (by positivity))
      · exact Real.rpow_le_self_of_one_le base (pow_le_one₀ (by norm_num) (by norm_num))
    _ ≤ 2 ^ (bigA K C₂).size * (2 ^ n * (2 ^ n) ^ 2) * 2 ^ h := by
      gcongr
      · exact_mod_cast (Nat.lt_size_self _).le
      · exact Nat.cast_le_two_pow _
    _ = 2 ^ ((bigA K C₂).size + 3 * n + h) := by ring

/-- The lower bound holds for every number `T` that is computed. -/
private theorem sure_formAns (h𝔳 : ∀ c, 𝔳 c ≠ 0) (j : ℕ) :
    (formAlg (omega K) j 𝔳).Sure (posAns C₂) (FormAns C₂ j 𝔳) := by
  have lower : (formAlg (omega K) j 𝔳).Sure (posAns C₂) fun r => ∀ c l, 1 ≤ r.1 ^ 2 * cutSquares 𝔳 c l := by
    cases j with
    | zero =>
      exact (abides_formAlg_zero (ok := ⊤) h𝔳 trivial).sure.mono fun r hr c =>
        (valid_baseQuery h𝔳).one_le_sq_mul c hr
    | succ j =>
      refine (abides_formAlg_succ (fun c => .of_sure (formAlg_sure hC (twists_ne_zero (h𝔳 c)) j)) fun r o => ?_).sure
      exact ⟨trivial, fun _ hr c => (valid_stepQuery h𝔳 fun c => (o c).1).one_le_sq_mul c hr⟩
  exact fun r out => ⟨(formAlg_sure hC h𝔳 j r out).1, lower r out⟩

end Scale

/-! ## The queries of the levels of the recursion -/

variable (K) in
/-- The field and the family `ω`. -/
@[expose] noncomputable def known : K × (Conjugation K → K) := (1, omega K)

@[instance_reducible] noncomputable scoped instance (j : ℕ) : InterfaceCode (formSig K j) :=
  ⟨fun 𝔳 => enc (UnaryNumber.mk j, known K, 𝔳), fun _ => inferInstanceAs (Enc (Scaled K))⟩

/-- The size that does not grow along the recursion. -/
private noncomputable def levelSize (j : ℕ) (𝔳 : Conjugation K → FractionalIdealOf K) : ℕ := 2 ^ j * (height 𝔳 + 1)

omit [Based K] [Enumeration (Conjugation K)] in
private theorem le_levelSize : j ≤ levelSize j 𝔳 :=
  Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

omit [Based K] [Enumeration (Conjugation K)] in
private theorem height_le_levelSize : height 𝔳 ≤ levelSize j 𝔳 :=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j))

omit [Enumeration (Conjugation K)] in
private theorem levelSize_twists (h𝔳 : ∀ c, 𝔳 c ≠ 0) (c) : levelSize j (twists (𝔳 c)) ≤ levelSize (j + 1) 𝔳 := by
  rw [levelSize, levelSize, pow_succ, mul_assoc]
  grw [height_twists h𝔳 c]
  gcongr
  omega

/-- The recursive calls are on nonzero ideals and not larger than the call that makes them. -/
private theorem asks_formStep (h𝔳 : ∀ c, 𝔳 c ≠ 0) (ans) :
    (formStep j 𝔳).Asks ans (Sum.elim ⊤ fun 𝔴 => (∀ c, 𝔴 c ≠ 0) ∧ levelSize j 𝔴 ≤ levelSize (j + 1) 𝔳) :=
  .step_bind (.bind (.tab fun c => (abides_stepItem ⟨twists_ne_zero (h𝔳 c), levelSize_twists h𝔳 c⟩).asks) fun _ _ =>
    .inl (abides_itemTwo trivial).asks)

variable (K) in
/-- A bound for the bits of the Gram matrices of the dual bases, for ideals of height at most `h`. -/
private noncomputable def dualBits (h : ℕ) : ℕ :=
  leafCount (1 : K) * (n * (288 * leafCount (1 : K) ^ 2) + 4 * (2 * (2 * h + 5 * leafCount (1 : K))) + 7 + 2)

/-- The LLL algorithm is run on matrices of order at most `n` and of few bits. -/
private theorem leafRounds_le [GaloisOverReal K] {h ρ : ℕ}
    (rounds : ∀ m ≤ n, ∀ Q : Matrix (Fin m) (Fin m) ℚ, leafCount Q ≤ dualBits K h → lllRounds Q ≤ ρ)
    (h𝔳 : ∀ c, 𝔳 c ≠ 0) (size : levelSize j 𝔳 ≤ h) : leafRounds j 𝔳 ≤ ρ := by
  induction j generalizing 𝔳 with
  | zero =>
    refine Finset.sup_le fun c _ => ?_
    have rank := (isBasis_cutBasis h𝔳 c).le
    refine rounds _ rank _ (((ht_dualGram h𝔳 c).leafCount_le_of_degree rank rank).trans ?_)
    grw [cutHeight, dualBits, height_le_levelSize.trans size]
  | succ j ih => exact Finset.sup_le fun c _ => ih (twists_ne_zero (h𝔳 c)) ((levelSize_twists h𝔳 c).trans size)

/-- The rounds of the LLL algorithm in the proof of Theorem 26.3(a). -/
@[expose] noncomputable def scaledRounds (𝔪 : FractionalIdealOf K) : ℕ := leafRounds (jOne n - 1) (twists 𝔪)

end One

/-! ## The time -/

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Based (K i)]
  [∀ i, Enumeration (Conjugation (K i))] {C₂ b : ℕ} {j : Γ.ι → ℕ} {𝔳 : ∀ i, Conjugation (K i) → FractionalIdealOf (K i)}

@[poly] private theorem poly_maxOf {J : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] {α : ∀ i, J i → ℚ}
    (hα : Poly Γ α) : Poly Γ fun i => maxOf (α i) := by
  have values : Poly Γ fun i => Enumeration.list.map (α i) := hα.values
  refine .foldl values (.const 0) (by poly) (((Small.mem values).or (Poly.const (0 : ℚ)).small).mono ?_)
  rintro i _ ⟨u, v, e, rfl⟩
  rw [e]
  refine List.foldlRecOn (motive := fun x => x ∈ u ++ v ∨ x = 0) u max (.inr rfl) fun x hx y hy => ?_
  rcases max_choice x y with h | h <;> rw [h]
  exacts [hx, .inl (List.mem_append_left _ hy)]

variable (Γ 𝔳) in
/-- The ideals of a node of the recursion tree, and their field. -/
private structure Node : Prop where
  one : Poly Γ fun i => (1 : K i)
  conj : PolyEnum Γ fun i => Conjugation (K i)
  inner : Poly Γ fun i => omega (K i)
  degree : PBd Γ fun i => finrank ℚ (K i)
  ideals : Poly Γ 𝔳
  ne i c : 𝔳 i c ≠ 0
  height : PBd Γ fun i => height (𝔳 i)

private theorem small_ideals (h1 : Poly Γ fun i => (1 : K i)) (hk : PolyEnum Γ fun i => Conjugation (K i))
    (hn : PBd Γ fun i => finrank ℚ (K i)) (ne : ∀ i c, 𝔳 i c ≠ 0) (hh : PBd Γ fun i => height (𝔳 i)) :
    Small Γ (fun i => Conjugation (K i) → FractionalIdealOf (K i)) fun i => (· = 𝔳 i) :=
  (small_family hk hn (small_between h1 hh)).mono fun i _ e => e.symm ▸ between_height (ne i)

/-- A query of a level of the recursion is small, if the field and its `levelSize` are. -/
private theorem levelGiven (h1 : PBd Γ fun i => leafCount (1 : K i))
    (hk : PBd Γ fun i => leafCount (Enumeration.list : List (Conjugation (K i))))
    (hω : PBd Γ fun i => leafCount (omega (K i))) (hn : PBd Γ fun i => finrank ℚ (K i)) (ne : ∀ i c, 𝔳 i c ≠ 0)
    (h : Computes Γ fun i => enc (UnaryNumber.mk (j i), known (K i), 𝔳 i)) (sz : PBd Γ fun i => levelSize (j i) (𝔳 i)) :
    PolyU Γ j ∧ Node Γ 𝔳 := by
  have one : Poly Γ fun i => (1 : K i) := ⟨h.tl.hd.hd, h1⟩
  have inner : Poly Γ fun i => omega (K i) := ⟨h.tl.hd.tl, hω⟩
  have conj := inner.enum_of_fun.resize hk
  have height := sz.of_le fun _ => height_le_levelSize
  obtain ⟨_, bound, small⟩ := small_ideals one conj hn ne height
  exact ⟨⟨h.hd, (sz.of_le fun _ => le_levelSize).leafCount_un⟩, one, conj, inner, hn,
    ⟨h.tl.tl, bound.of_le fun i => small i _ rfl⟩, ne, height⟩

section Node

local_rules [weaken] Node

/-- The children. -/
private theorem Node.twists (h : Node Γ 𝔳) :
    Node (Γ.all fun i => Conjugation (K i)) fun p => NumberFields.twists (𝔳 p.1 p.2.1) :=
  have ne (p : (Γ.all fun i => Conjugation (K i)).ι) := twists_ne_zero (h.ne p.1 p.2.1)
  have height :
      PBd (Γ.all fun i => Conjugation (K i)) fun p => NumberFields.height (NumberFields.twists (𝔳 p.1 p.2.1)) :=
    ((PBd.const 2).mul h.height).weaken.of_le fun p => height_twists (h.ne p.1) p.2.1
  ⟨h.one.weaken, h.conj.weaken, h.inner.weaken, h.degree.weaken,
    (poly_twists h.one.weaken h.conj.weaken (h.ideals.weaken.app .var)).resize_small
      (small_ideals h.one.weaken h.conj.weaken h.degree.weaken ne height) fun _ => rfl, ne, height⟩

private theorem Node.pbd_cutHeight (h : Node Γ 𝔳) : PBd Γ fun i => cutHeight (𝔳 i) := by
  poly [cutHeight, h.height, h.one]

private theorem Node.rank_le (h : Node Γ 𝔳) (c : ∀ i, Conjugation (K i)) (i) :
    finrank ℤ ((c i).cut (𝔳 i (c i))) ≤ finrank ℚ (K i) := (isBasis_cutBasis (h.ne i) _).le

/-- A bound for the size of a basis. -/
private theorem Node.resize_basis (h : Node Γ 𝔳) {c : ∀ i, Conjugation (K i)}
    (basis : Poly Γ fun i => cutBasis (𝔳 i) (c i)) :
    Poly Γ fun i => cutBasis (𝔳 i) (c i) :=
  basis.resize <| PBd.of_le (by poly [h.pbd_cutHeight, h.one]) fun i => ((htOn_cutBasis (h.ne i) (c i)).of_le
    (Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero _))).leafCount_family_le (h.rank_le c i)

private theorem Node.basis (h : Node Γ 𝔳) {c : ∀ i, Conjugation (K i)} (hc : Poly Γ c) :
    Poly Γ fun i => cutBasis (𝔳 i) (c i) := h.resize_basis (poly_cut h.one hc (h.ideals.app hc)).zBasis

variable [∀ i, GaloisOverReal (K i)]

/-- The input of item 2, from the lattices with their forms and a bound for `α`. -/
private theorem Node.query (h : Node Γ 𝔳) {α : Γ.ι → ℚ} {a : Γ.ι → ℕ}
    {G : ∀ i (c : Conjugation (K i)), Matrix (Fin (finrank ℤ (c.cut (𝔳 i c)))) (Fin (finrank ℤ (c.cut (𝔳 i c)))) ℤ}
    (given : Poly (Γ.all fun i => Conjugation (K i)) fun p =>
      (⟨_, cutBasis (𝔳 p.1) p.2.1, G p.1 p.2.1, 0⟩ : Piece (K p.1))) (hα : Poly Γ α) (ha : PBd Γ a)
      (ok : ∀ i, PosQuery.Valid ⟨fun c => ⟨_, cutBasis (𝔳 i) c, G i c, 0⟩, α i⟩)
    (le : ∀ i, α i ≤ 2 ^ a i) :
    Poly Γ fun i => (⟨fun c => ⟨_, cutBasis (𝔳 i) c, G i c, 0⟩, α i⟩ : PosQuery (K i)) := by
  have basis := h.weaken.resize_basis (Piece.poly_e given)
  have gram : Poly (Γ.all fun i => Conjugation (K i)) fun p => G p.1 p.2.1 := (Piece.poly_G given).resize <|
    PBd.of_le (by poly [h.pbd_cutHeight, h.one]) fun p => leafCount_gram_le (h.ne p.1) (ok p.1) (le p.1) p.2.1
  have index := enum_of_le h.one.weaken (h.weaken.rank_le _) basis
  have piece := poly_piece basis gram (X := fun _ => 0) (.matrix_zero index index (.const 0))
  exact poly_posQuery h.one (.resize_small (.lam h.conj piece)
    (small_family h.conj h.degree (h.conj.small.bind piece.small)) fun _ c => ⟨c, trivial, rfl⟩) hα

private theorem Node.dualGram (h : Node Γ 𝔳) {c : ∀ i, Conjugation (K i)}
    (basis : Poly Γ fun i => cutBasis (𝔳 i) (c i)) :
    Poly Γ fun i => (innGram (omega (K i)) (cutBasis (𝔳 i) (c i)))⁻¹ :=
  (poly_innGram h.one (h.rank_le c) h.inner basis).matrix_inv.resize <|
    PBd.of_le (by poly [h.pbd_cutHeight, h.degree, h.one]) fun i =>
      (ht_dualGram (h.ne i) (c i)).leafCount_le_of_degree (h.rank_le c i) (h.rank_le c i)

private theorem Node.baseQuery (h : Node Γ 𝔳) (items : Poly Γ fun i => baseData (𝔳 i)) :
    Poly Γ fun i => NumberFields.baseQuery (𝔳 i) := by
  have item := (items.weaken (α := fun i => Conjugation (K i)) (P := fun _ _ => True)).app .var
  have bound : PBd Γ fun i => 3 * finrank ℚ (K i) + 2 * NumberFields.height (𝔳 i) := by poly [h.height, h.degree]
  have le i : (NumberFields.baseQuery (𝔳 i)).α ≤ 2 ^ (3 * finrank ℚ (K i) + 2 * NumberFields.height (𝔳 i)) := by
    rw [← Rat.cast_le (K := ℝ)]
    grw [baseQuery_α_le (h.ne i), nuMax_le_height (h.ne i), Nat.cast_le_two_pow (K := ℝ) (finrank ℚ (K i))]
    exact le_of_eq (by push_cast; ring)
  refine h.query item.fst (.resize_small (poly_maxOf (.lam h.conj item.snd))
    (.rat (by poly [h.pbd_cutHeight, h.one]) bound) fun i => ⟨den_baseQuery_le (h.ne i), ?_⟩) bound
    (fun i => valid_baseQuery (h.ne i)) le
  exact (abs_of_pos (valid_baseQuery (h.ne i)).α_pos).trans_le (le i)

/-- Every number `T` that is computed satisfies `|lg T| ≤ poly(β)`. -/
private theorem Node.small_scale (h : Node Γ 𝔳) (hC : 1 ≤ C₂) :
    Small Γ (fun _ => ℚ) fun i T => ∃ θ, FormAns C₂ (j i) (𝔳 i) (T, θ) :=
  (Small.rat (by poly [h.pbd_cutHeight, h.degree])
    (by poly [h.height, h.degree, PBd.size (poly_bigA (C₂ := C₂) h.one h.conj)])).mono fun i _ ⟨_, o⟩ =>
      ⟨o.den_le (h.ne i), o.abs_le hC (nuMax_le_height (h.ne i))⟩

private theorem Node.small_formAns (h : Node Γ 𝔳) (hC : 1 ≤ C₂) :
    Small Γ (fun i => Scaled (K i)) fun i => FormAns C₂ (j i) (𝔳 i) := by
  let scale (i) (T : ℚ) : Prop := ∃ θ, FormAns C₂ (j i) (𝔳 i) (T, θ)
  have family : Small (Γ.ext (fun _ => ℚ) scale) (fun p => Conjugation (K p.1) → K p.1) fun p θ =>
      (∀ c, θ c ∈ c.traceDual (Submodule.span ℤ (Set.range (cutBasis (𝔳 p.1) c)))) ∧ TwoSided (omega (K p.1)) p.2.1 θ :=
    small_twoSided h.one.weaken h.conj.weaken .var h.pbd_cutHeight.weaken (fun p => isBasis_cutBasis (h.ne p.1))
      fun p => htOn_cutBasis (h.ne p.1)
  have number := h.small_scale (j := j) hC
  exact (number.prod (number.bind (β := fun i => Conjugation (K i) → K i) family)).mono fun i r o =>
    ⟨⟨_, o⟩, _, ⟨_, o⟩, fun c => (span_cutBasis (h.ne i) c).symm ▸ o.mem c, o.twoSided⟩

private theorem Node.stepQuery (h : Node Γ 𝔳) (hC : 1 ≤ C₂) {r : ∀ i, Conjugation (K i) → Scaled (K i)}
    (items : Poly Γ fun i c => stepData (𝔳 i) c (r i c))
    (o : ∀ i c, FormAns C₂ (j i) (NumberFields.twists (𝔳 i c)) (r i c)) :
    Poly Γ fun i => NumberFields.stepQuery (𝔳 i) (r i) := by
  have item := (items.weaken (α := fun i => Conjugation (K i)) (P := fun _ _ => True)).app .var
  refine h.query item.fst (poly_maxOf (.lam h.conj item.snd))
    (a := fun i => (bigA (K i) C₂).size + 3 * finrank ℚ (K i) + 2 * NumberFields.height (𝔳 i) + 1)
    (by poly [h.height, h.degree, PBd.size (poly_bigA (C₂ := C₂) h.one h.conj)])
    (fun i => valid_stepQuery (h.ne i) fun c => (o i c).toFormOut) fun i => ?_
  rw [← Rat.cast_le (K := ℝ)]
  refine maxOf_le (by positivity) fun c => Rat.cast_le.2 ?_
  have scale := (le_abs_self _).trans ((o i c).abs_le hC ((nuMax_le_height (twists_ne_zero (h.ne i c))).trans
    (pow_le_pow_right₀ one_le_two (height_twists (h.ne i) c))))
  rw [pow_succ]
  change 4 / 3 * (r i c).1 ≤ _
  linarith [(o i c).pos]

end Node

/-- One bound for the rounds of the LLL algorithm on all matrices of order at most `d` and of at most `s` bits. -/
private theorem exists_rounds {d s : Γ.ι → ℕ} (hd : PBd Γ d) (hs : PBd Γ s) : ∃ ρ, PBd Γ ρ ∧
    ∀ i, ∀ m ≤ d i, ∀ Q : Matrix (Fin m) (Fin m) ℚ, leafCount Q ≤ s i → lllRounds Q ≤ ρ i := by
  let Square := Σ m, Matrix (Fin m) (Fin m) ℚ
  let Short i (x : Square) : Prop := x.1 ≤ d i ∧ leafCount x.2 ≤ s i
  have small : Small Γ (fun _ => Square) Short :=
    .of_le ((((PBd.const 2).mul hd).add (.const 3)).add hs) fun i x hx =>
      add_le_add (leafCount_nat_le_of_le (hx.1.trans Nat.lt_two_pow_self.le)) hx.2
  have square : Poly (Γ.ext (fun _ => Square) Short) fun p => p.2.1 := .var
  have matrix := Poly.sigma_snd (τ := fun _ m => Matrix (Fin m) (Fin m) ℚ) square
  obtain ⟨ρ, bound, le⟩ := (lllRounds.bd matrix).of_ext small
  exact ⟨ρ, bound, fun i m order Q bits => le i ⟨m, Q⟩ ⟨order, bits⟩⟩

variable [∀ i, GaloisOverReal (K i)] (hC : 1 ≤ C₂)

section Rounds

variable {h : Γ.ι → ℕ} (h1 : Poly Γ fun i => (1 : K i)) (hn : PBd Γ fun i => finrank ℚ (K i)) (hh : PBd Γ h)
include h1 hn hh

/-- The proof of Proposition 30.4(b): the runs of the LLL algorithm are short, in terms of the bit lengths of `q₁` and
`q₂`. -/
theorem pbd_leafRounds (lt : ∀ i, j i < jOne (finrank ℚ (K i))) (ne : ∀ i c, 𝔳 i c ≠ 0)
    (framed : ∀ i, Framed (𝔳 i) (h i)) : PBd Γ fun i => leafRounds (j i) (𝔳 i) := by
  have bits : PBd Γ fun i => dualBits (K i) (4 * finrank ℚ (K i) * (h i + 1)) := by poly [dualBits]
  obtain ⟨ρ, bound, rounds⟩ := exists_rounds hn bits
  exact bound.of_le fun i => leafRounds_le (rounds i) (ne i)
    (Nat.mul_le_mul (two_pow_le le_rfl (lt i)) (Nat.succ_le_succ (Nat.sInf_le (framed i).deep)))

theorem pbd_scaledRounds {𝔪 : ∀ i, FractionalIdealOf (K i)} (ne : ∀ i, 𝔪 i ≠ 0)
    (framed : ∀ i, Framed (fun _ => 𝔪 i) (h i)) :
    PBd Γ fun i => scaledRounds (𝔪 i) :=
  pbd_leafRounds h1 hn (hh.add hh) (fun _ => Nat.sub_one_lt (Nat.succ_ne_zero _)) (fun i => twists_ne_zero (ne i))
    fun i => (framed i).twists

end Rounds

/-- An execution of the algorithm of Lemma 30.2 from a node of the recursion tree. -/
private theorem feas_itemTwo (h : Node Γ 𝔳) {x : ∀ i, Conjugation (K i) → Piece (K i) × ℚ} {q : ∀ i, PosQuery (K i)}
    (hq : Poly Γ q) (ok : ∀ i, (q i).Valid) (same : ∀ i, q i = queryOf (x i)) :
    Feas Γ (fun _ => posAns C₂) fun i => itemTwo (x i) := by
  refine .bind (.step _ (hq.congr same)) (.bind (.ask Poly.var ?_) (.step _ .var))
  exact small_correct .var h.one.weaken h.conj.weaken fun p =>
    ((same _).trans (out_step.1 p.2.2).symm) ▸ ok _

private theorem feas_baseItem (h : Node Γ 𝔳) {c : ∀ i, Conjugation (K i)} (hc : Poly Γ c) :
    Feas Γ (fun _ => posAns C₂) fun i => baseItem (omega (K i)) (𝔳 i) (c i) := by
  keep basis := h.basis hc
  have rank : PolyU Γ fun i => finrank ℤ ((c i).cut (𝔳 i (c i))) := (enum_of_le h.one (h.rank_le c) basis).un
  keep gram := h.dualGram basis
  have pos i := posDef_dualGram (h.ne i) (c i)
  keep lll := feas_lllText gram pos, fun i => sure_lllText (pos i)
  keep form := by poly
  keep number := by poly
  exact .pure ((poly_piece basis form (by poly)).mk number)

private theorem feas_base (h : Node Γ 𝔳) : Feas Γ (fun _ => posAns C₂) fun i => formAlg (omega (K i)) 0 (𝔳 i) := by
  refine .step_bind ((Poly.const 0).mk h.ideals) (.bind (.tab h.conj (feas_baseItem h.weaken .var)) ?_)
  enter x hx items
  have data i : x i = baseData (𝔳 i) :=
    funext fun c => (abides_baseItem (ok := ⊤) (h.ne i) c).sure _ (out_tab (items i) c)
  exact feas_itemTwo h (h.baseQuery (hx.congr data)) (fun i => valid_baseQuery (h.ne i))
    fun i => congrArg queryOf (data i).symm

include hC

private theorem feas_stepItem (level : PolyU Γ j) (h : Node Γ 𝔳) {c : ∀ i, Conjugation (K i)} (hc : Poly Γ c)
    (child : Node Γ fun i => twists (𝔳 i (c i))) :
    Feas Γ (fun i => (posAns C₂).add (S' := formSig (K i) (j i)) (FormAns C₂ (j i))) fun i =>
      stepItem (j i) (𝔳 i) (c i) := by
  keep basis := h.basis hc
  refine .bind (.ask ?_ (child.small_formAns hC)) ?_
  · exact (PolyT.const (.nil ⫶ .nil)).cons (level.mk ((h.one.mk h.inner).mk child.ideals))
  enter r hr answer
  keep form := poly_intGram h.one (h.rank_le c) hr.snd basis
  have scale := hr.fst.resize_small (child.small_scale hC) fun i => ⟨_, answer i⟩
  keep number := by poly
  have index := enum_of_le h.one (h.rank_le c) basis
  exact .pure ((poly_piece basis form (by poly)).mk number)

private theorem Feas.step_sure (hj : PolyU Γ fun i => j i + 1) (h : Node Γ 𝔳) :
    Feas Γ (fun i => (posAns C₂).add (S' := formSig (K i) (j i)) (FormAns C₂ (j i))) fun i => formStep (j i) (𝔳 i) := by
  have level : PolyU Γ j := (hj.un_sub (.const (UnaryNumber.mk 1))).congr fun _ => rfl
  have entry : Poly Γ fun i => (j i + 1, 𝔳 i) := hj.toPoly.mk h.ideals
  refine .step_bind entry (.bind (.tab h.conj (feas_stepItem hC level.weaken h.weaken .var h.twists)) ?_)
  enter x hx items
  have item i c := (abides_stepItem (ok := ⊤) trivial).sure _ (out_tab (items i) c)
  let r i c := (item i c).choose
  have answer i c : FormAns C₂ (j i) (twists (𝔳 i c)) (r i c) := (item i c).choose_spec.1
  have data i : x i = fun c => stepData (𝔳 i) c (r i c) := funext fun c => (item i c).choose_spec.2
  exact .inl (feas_itemTwo h (h.stepQuery hC (hx.congr data) answer)
    (fun i => valid_stepQuery (h.ne i) fun c => (answer i c).toFormOut) fun i => congrArg queryOf (data i).symm)

/-- All levels of the recursion at once, in time polynomial in `levelSize`. -/
private theorem feas_levels (h1 : Poly Γ fun i => (1 : K i)) (hk : PolyEnum Γ fun i => Conjugation (K i))
    (hω : Poly Γ fun i => omega (K i)) (hn : PBd Γ fun i => finrank ℚ (K i)) :
    Feas (Γ.tower (fun x => formSig (K x)) (fun _ _ 𝔳 => ∀ c, 𝔳 c ≠ 0) fun _ => levelSize) (fun _ => posAns C₂)
      fun p => formAlg (omega (K p.1)) p.2.1 p.2.2.1 := by
  have given (f : ℕ → ℕ) := levelGiven (Γ := Γ.tower (fun x l => formSig (K x) (f l)) (fun _ _ 𝔳 => ∀ c, 𝔳 c ≠ 0)
    fun _ l => levelSize (f l)) (j := fun p => f p.2.1) (𝔳 := fun p => p.2.2.1) h1.leafCount.older hk.leafCount.older
    hω.leafCount.older hn.older (fun p => p.2.2.2) .inp .newest
  have givenZero :=
    levelGiven (Γ := Γ.above (fun x => {𝔳 : Conjugation (K x) → FractionalIdealOf (K x) // ∀ c, 𝔳 c ≠ 0})
    (fun x 𝔳 => enc (UnaryNumber.mk 0, known (K x), 𝔳.1)) fun _ 𝔳 => levelSize 0 𝔳.1) (j := fun _ => 0) (𝔳 :=
      fun p => p.2.1)
    h1.leafCount.older hk.leafCount.older hω.leafCount.older hn.older (fun p => p.2.2) .inp .newest
  have base := feas_base (C₂ := C₂) givenZero.2
  have step := Feas.step_sure hC (given (· + 1)).1 (given (· + 1)).2
  refine .tower (T := fun x => formSig (K x)) (ans := fun _ => posAns C₂) (cor := fun _ => FormAns C₂)
    (fun x => formAlg (omega (K x))) (fun _ => formStep) (fun _ _ _ => rfl) (fun _ _ _ _ => le_levelSize) ?_ base
      step ?_ ?_
  · exact (given id).1.toPoly.eq (.const 0)
  · exact fun _ l _ ne => sure_formAns hC ne l
  · exact fun _ _ _ ne 𝔴 => asks_formStep ne _ (.inr 𝔴)

section Tree

variable {h : Γ.ι → ℕ} (h1 : Poly Γ fun i => (1 : K i)) (hk : PolyEnum Γ fun i => Conjugation (K i))
  (hω : Poly Γ fun i => omega (K i)) (hn : PBd Γ fun i => finrank ℚ (K i)) (hj : Poly Γ j)
  (lt : ∀ i, j i < jOne (finrank ℚ (K i))) (h𝔳 : Poly Γ 𝔳) (ne : ∀ i c, 𝔳 i c ≠ 0) (hh : PBd Γ h)
  (framed : ∀ i, Framed (𝔳 i) (h i))
include h1 hk hω hn hj lt h𝔳 ne hh framed

/-- Proposition 30.4(b): the steps between the executions, in terms of the bit lengths of `q₁`, `q₂`. -/
theorem feas_formAlg : Feas Γ (fun _ => posAns C₂) fun i => formAlg (omega (K i)) (j i) (𝔳 i) := by
  have width : PBd Γ fun i => 2 ^ j i := ((PBd.const 4).mul hn).of_le fun i => two_pow_le le_rfl (lt i)
  have level : PolyU Γ j := .of_bd hj (width.of_le fun i => (j i).lt_two_pow_self.le)
  have entry : Poly Γ fun i => (UnaryNumber.mk (j i), known (K i), 𝔳 i) := level.mk ((h1.mk hω).mk h𝔳)
  have size_le : PBd Γ fun i => levelSize (j i) (𝔳 i) :=
    width.mul ((hh.of_le fun i => Nat.sInf_le (framed i).deep).add (.const 1))
  exact (feas_levels hC h1 hk hω hn).le (.toOver (ψ := fun i => ⟨i, j i, 𝔳 i, ne i⟩) .refl entry.1 size_le)

/-- The same with the steps of the algorithm of Lemma 30.2, whose executions share the Gram matrix of `b_ω`. -/
theorem feas_formBy : Feas Γ (fun _ => part1Bits b) fun i => formBy C₂ (omega (K i)) (j i) (𝔳 i) := by
  have inner := poly_gram_basis h1 hω
  have root : Node Γ 𝔳 := ⟨h1, hk, hω, hn, h𝔳, ne, hh.of_le fun i => Nat.sInf_le (framed i).deep⟩
  have sure i q (asked : (formAlg (omega (K i)) (j i) (𝔳 i)).Asked (posAns C₂) q) :
      (tick.bind fun _ => q.positive C₂ (omega (K i))).Sure (part1Bits b) (posAns C₂ q) :=
    fun r out => sure_positive hC (ne i) q asked r (out.mono part1Bits_le)
  refine ((feas_formAlg hC h1 hk hω hn hj lt h𝔳 ne hh framed).subst (.bind .tick (feas_positive h1.weaken.weaken
    hω.weaken.weaken hn.weaken.weaken (.weaken .var) inner.weaken.weaken fun p => ?_)) sure
      fun _ _ => trivial).resize_sure (root.small_formAns hC) fun i => (sure_formAns hC (ne i) _).subst_asked (sure i)
  exact formAlg_asks hC (ne _) _ _ p.1.2.2

end Tree

/-- Proposition 30.4(b): the inputs of the executions have polynomially many bits. -/
theorem formAlg_asks_short (h𝔳 : Poly Γ 𝔳) (h1 : Poly Γ fun i => (1 : K i)) (hω : Poly Γ fun i => omega (K i))
    (ne : ∀ i c, 𝔳 i c ≠ 0) (hj : Poly Γ j) (lt : ∀ i, j i < jOne (finrank ℚ (K i))) :
    Γ.Bdd fun i B => (formAlg (omega (K i)) (j i) (𝔳 i)).Asks (posAns C₂) fun x => leafCount x ≤ B :=
  (feas_formAlg hC h1 h𝔳.enum_of_fun hω (by poly) hj lt h𝔳 ne (by poly) fun i =>
    framed_of_leafCount (ne i) (leafCount_apply_le (𝔳 i))).asks

theorem feas_scaled {𝔪 : ∀ i, FractionalIdealOf (K i)} {h : Γ.ι → ℕ} (h1 : Poly Γ fun i => (1 : K i))
    (hk : PolyEnum Γ fun i => Conjugation (K i)) (hω : Poly Γ fun i => omega (K i))
    (hn : PBd Γ fun i => finrank ℚ (K i)) (h𝔪 : Poly Γ 𝔪) (ne : ∀ i, 𝔪 i ≠ 0) (hh : PBd Γ h)
    (framed : ∀ i, Framed (fun _ => 𝔪 i) (h i)) :
    Feas Γ (fun _ => part1Bits b) fun i => scaled C₂ (omega (K i)) (𝔪 i) :=
  have level : Poly Γ fun i => jOne (finrank ℚ (K i)) - 1 := by poly
  feas_formBy hC h1 hk hω hn level (fun _ => Nat.sub_one_lt (Nat.succ_ne_zero _)) (poly_twists h1 hk h𝔪)
    (fun i => twists_ne_zero (ne i)) (hh.add hh) fun i => (framed i).twists

variable {K : Type} [Field K] [NumberField K] [Based K] [Enumeration (Conjugation K)] [GaloisOverReal K]
  (dev : Deviation K C₂) {p : Part1.Query → ℝ≥0∞} {T : ℝ≥0∞} (hp : ∀ x, Part1.Ok (finrank ℚ K) x → p x ≤ T) (τ : ℝ≥0∞)
include dev hp

/-- The expected number of executions is at most `4 k (j + 1) k^j`; one costs `T`, a round of a loop `τ`. -/
theorem formBy_wp_le {𝔳 : Conjugation K → FractionalIdealOf K} (ne : ∀ c, 𝔳 c ≠ 0) (j : ℕ) :
    (formBy C₂ (omega K) j 𝔳).wp (part1Laws.fn p) τ 0 ≤
      4 * (j + 1 : ℕ) * conjugationCount K ^ (j + 1) * (T + (leafRounds j 𝔳 + 5) * τ) := by
  set k := conjugationCount K
  set ρ := leafRounds j 𝔳
  have hk : (1 : ℝ≥0∞) ≤ k := Nat.one_le_cast.2 one_le_conjCount
  have execution (q) (asked : (formAlg (omega K) j 𝔳).Asked (posAns C₂) q) :
      (tick.bind fun _ => q.positive C₂ (omega K)).wp (part1Laws.fn p) τ 0 ≤ τ + (4 * k * T + 5 * (k + 1) * τ) :=
    wp_tick_le.trans (add_le_add_right ((formAlg_asks hC ne j q asked).wp_le hC dev hp τ) _)
  calc _ ≤ (formAlg (omega K) j 𝔳).wp ((Laws.on (posAns C₂)).fn fun _ => τ + (4 * k * T + 5 * (k + 1) * τ)) τ 0 :=
        wp_subst_le_on (good_part1 p) (sure_positive hC ne) execution 0
    _ ≤ (j + 1) * k ^ j * (τ + (4 * k * T + 5 * (k + 1) * τ) + ((ρ + 2) * k + 1) * τ) :=
        formAlg_wp_le j 𝔳 ne le_rfl ..
    _ = (j + 1) * k ^ j * (4 * k * T + 7 * k * τ + 1 * (7 * τ) + 1 * (ρ * k * τ)) := by ring
    _ ≤ (j + 1) * k ^ j * (4 * k * T + 10 * k * τ + k * (10 * τ) + 4 * (ρ * k * τ)) := by gcongr <;> norm_num
    _ = 4 * (j + 1 : ℕ) * k ^ (j + 1) * (T + (ρ + 5) * τ) := by push_cast; ring

/-- Proof of Theorem 26.3(a): the expected number of executions is at most `4 j₁ k^j₁`; costs as above. -/
theorem scaled_wp_le {𝔪 : FractionalIdealOf K} (h𝔪 : 𝔪 ≠ 0) : (scaled C₂ (omega K) 𝔪).wp (part1Laws.fn p) τ 0 ≤
    4 * jOne (finrank ℚ K) * conjugationCount K ^ jOne (finrank ℚ K) * (T + (scaledRounds 𝔪 + 5) * τ) :=
  formBy_wp_le hC dev hp τ (twists_ne_zero h𝔪) _

end QL.NumberFields
