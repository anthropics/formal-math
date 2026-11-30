/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.BLPRS13.Basic
import QL.Lattice.Gauss.Law.Image
import QL.Prob.Laws.Given
import QL.Prob.Measure.Kernel
import QL.Lattice.Smoothing.Bounds
import QL.Lattice.Euclid.Flag.Basic

/-! # BLPRS13, Section 3: modulus-dimension switching -/

public section

namespace QL.BLPRS

open MeasureTheory Matrix Common Real Euclid
open scoped ENNReal NNReal

variable {n n' m q : ℕ} [NeZero q] {ε r B α β δ ζ : ℝ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-! ## The map of Lemma 3.5 -/

/-- `u/q` -/
@[expose] noncomputable def frac (q : ℕ) : (Fin n → ℤ) →ₗ[ℤ] E n where
  toFun u := (q : ℝ)⁻¹ • integerPoint u
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [mul_left_comm]

/-- The representative in `[0, 1)^n` of an element of `𝕋_q^n`. -/
@[expose] noncomputable def rep (a : Fin n → ZMod q) : E n := frac q fun j => (a j).val

section
variable (G : Matrix (Fin n') (Fin n) ℤ) (q' : ℕ) [NeZero q']

/-- `Λ = q'⁻¹ Gᵀ ℤ^n' + ℤ^n` -/
@[expose] noncomputable def switchLat : Submodule ℤ (E n) :=
  LinearMap.range (frac q' ∘ₗ Gᵀ.mulVecLin) ⊔ integerLattice (Fin n)

variable {q'} in
/-- A representative of `Gᵀ a'`. -/
@[expose] noncomputable def image (a' : Fin n' → ZMod q') : E n := frac q' (Gᵀ *ᵥ fun i => (a' i).val)

open Classical in
/-- The solutions `a'` of `Gᵀ a' = v mod ℤ^n`. -/
@[expose] noncomputable def solutions (v : E n) : Finset (Fin n' → ZMod q') :=
  Finset.univ.filter fun a' => image G a' - v ∈ integerLattice (Fin n)

/-- The choices for `a`: `f ∼ D_(Λ-a,r)`, then a uniform solution `a'` for `v = a + f`. -/
@[expose] noncomputable def choices (r : ℝ) (a : Fin n → ZMod q) : PMF ((E n) × (Fin n' → ZMod q')) :=
  (cosetLaw (switchLat G q') r (-rep a)).bind fun f => (PMF.uniformOnSet (solutions G q' (rep a + f))).map (f, ·)

/-- The map of Lemma 3.5: `(a, b) ↦ (a', b + e')` for `e' ∼ D_(rB)`. -/
@[expose] noncomputable def switch (r B : ℝ) (x : Pair n q) : Measure (Pair n' q') :=
  (((choices G q' r x.1).map Prod.snd).toMeasure.prod (realGaussian (r * B))).map fun p =>
    (p.1, x.2 + (p.2 : UnitAddCircle))

/-- The map on `m` samples. -/
@[expose] noncomputable def switchEach (r B : ℝ) (x : Fin m → Pair n q) : Measure (Fin m → Pair n' q') :=
  .pi fun i => switch G q' r B (x i)

theorem isRandom_switch (r B : ℝ) : IsRandom (switch (q := q) G q' r B) := by
  have chosen : IsRandom fun a : Fin n → ZMod q => ((choices G q' r a).map Prod.snd).toMeasure :=
    .of_countable fun _ => inferInstance
  exact ((chosen.comp measurable_fst).prod (.const _)).map₂ (by unfold Function.uncurry; fun_prop)

theorem isRandom_switchEach (r B : ℝ) : IsRandom (switchEach (m := m) (q := q) G q' r B) :=
  .pi fun _ => isRandom_switch G q' r B

end

variable {G : Matrix (Fin n') (Fin n) ℤ} {q' : ℕ}

/-! ## The solutions of `Gᵀ a' = v` -/

private theorem frac_apply {q : ℕ} (u : Fin n → ℤ) (j) : frac q u j = u j / q := (div_eq_inv_mul ..).symm

private theorem frac_mem_intLat {u : Fin n → ℤ} : frac q u ∈ integerLattice (Fin n) ↔ ∀ j, (u j : ZMod q) = 0 := by
  have hq : (q : ℝ) ≠ 0 := NeZero.ne _
  refine forall_congr' fun j => ?_
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, frac_apply]
  refine exists_congr fun z => ?_
  rw [div_eq_iff hq, mul_comm]
  exact_mod_cast Iff.rfl

private theorem frac_mul (z : Fin n → ℤ) : frac q (fun j => q * z j) = integerPoint z := by
  ext j
  simp [frac_apply, NeZero.ne]

/-- `Gᵀ a'` modulo `ℤ^n` may be computed from any integer vector that represents `a'`. -/
private theorem image_sub_mem [NeZero q'] {a' : Fin n' → ZMod q'} {x : Fin n' → ℤ} (h : ∀ i, (x i : ZMod q') = a' i) :
    image G a' - frac q' (Gᵀ *ᵥ x) ∈ integerLattice (Fin n) := by
  rw [image, ← map_sub, frac_mem_intLat]
  simp [mulVec, dotProduct, h]

private theorem mem_solutions [NeZero q'] {v : E n} {a' : Fin n' → ZMod q'} :
    a' ∈ solutions G q' v ↔ image G a' - v ∈ integerLattice (Fin n) := by simp [solutions]

private theorem intLat_le : integerLattice (Fin n) ≤ switchLat G q' := le_sup_right

private theorem image_mem (a' : Fin n' → ZMod q') : image G a' ∈ switchLat G q' :=
  Submodule.mem_sup_left ⟨_, rfl⟩

private theorem solutions_nonempty [NeZero q'] {v : E n} (hv : v ∈ switchLat G q') : (solutions G q' v).Nonempty := by
  obtain ⟨_, ⟨x, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
  refine ⟨fun i => x i, mem_solutions.2 ?_⟩
  rw [← sub_sub]
  exact sub_mem (image_sub_mem fun _ => rfl) hw

/-- Each `v` has the same number of solutions. -/
private theorem card_solutions [NeZero q'] {v : E n} {a' : Fin n' → ZMod q'} (h : a' ∈ solutions G q' v) :
    (solutions G q' v).card = (solutions G q' 0).card := by
  refine (Finset.card_equiv (Equiv.addRight a') fun x => ?_).symm
  have additive : image G (x + a') - (image G x + image G a') ∈ integerLattice (Fin n) := by
    rw [image.eq_1 G x, image.eq_1 G a', ← map_add, ← mulVec_add]
    exact image_sub_mem fun i => by simp
  rw [mem_solutions, mem_solutions, Equiv.coe_addRight, sub_zero,
    ← (integerLattice _).add_mem_iff_left (add_mem additive (mem_solutions.1 h))]
  congr! 1
  abel

/-! ## The joint law of `a`, `f` and `a'` -/

variable (q G q') in
/-- The joint law of `(a, f, a')` for a uniform `a`. -/
private noncomputable def joint [NeZero q'] (r : ℝ) : PMF ((Fin n → ZMod q) × (E n) × (Fin n' → ZMod q')) :=
  (uniformLaw (Fin n → ZMod q)).bind fun a => (choices G q' r a).map (a, ·)

variable (q G) in
/-- The triple `(a, f, a')` with `-f = u/q - v` for `v = Gᵀ a'`; then `a = v - f = u/q` modulo `ℤ^n`. -/
private noncomputable def triple (a' : Fin n' → ZMod q') (u : Fin n → ℤ) :
    (Fin n → ZMod q) × (E n) × (Fin n' → ZMod q') := (fun j => u j, image G a' - frac q u, a')

variable (q G) in
/-- `D_(q⁻¹ℤ^n-v,r)` for `v = Gᵀ a'`; the point `u/q - v` is held as `u`. -/
private noncomputable def ideal (r : ℝ) (a' : Fin n' → ZMod q') : PMF (Fin n → ℤ) :=
  zGauss (q * r) ((q : ℝ) • image G a').ofLp

/-- `ρ_r(q⁻¹ℤ^n - v)` for `v = Gᵀ a'`. -/
private noncomputable def mass (q : ℕ) (G : Matrix (Fin n') (Fin n) ℤ) (r : ℝ) (a' : Fin n' → ZMod q') : ℝ :=
  rhoCoset (q * r) (integerLattice (Fin n)) (-((q : ℝ) • image G a'))

variable (q G q') in
/-- The law that the joint law is compared with: `a'` is uniform, and `-f ∼ D_(q⁻¹ℤ^n-v,r)`. -/
private noncomputable def model [NeZero q'] (r : ℝ) : PMF ((Fin n → ZMod q) × (E n) × (Fin n' → ZMod q')) :=
  ((uniformLaw _).bind fun a' => (ideal q G r a').map (a', ·)).map (triple q G).uncurry

private theorem injective_triple : Function.Injective (triple q G (q' := q')).uncurry := by
  rintro ⟨a', u⟩ ⟨a'', u'⟩ e
  obtain ⟨-, offset, rfl⟩ : _ ∧ _ ∧ a' = a'' := by simpa [triple] using e
  refine Prod.ext rfl (funext fun j => ?_)
  simpa [frac_apply, NeZero.ne] using congrArg (· j) (sub_right_injective offset)

private theorem joint_apply [NeZero q'] (a : Fin n → ZMod q) (f : E n) (a' : Fin n' → ZMod q') :
    joint q G q' r (a, f, a') =
      uniformLaw _ a * (cosetLaw (switchLat G q') r (-rep a) f * PMF.uniformOnSet (solutions G q' (rep a + f)) a') := by
  rw [joint, PMF.bind_map_prod_apply, choices, PMF.bind_map_prod_apply]

private theorem gaussianWeight_offset (pos : 0 < r) (a' : Fin n' → ZMod q') (u : Fin n → ℤ) :
    gaussianWeight r (image G a' - frac q u) = mass q G r a' * (ideal q G r a').real u := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos _)
  have scaled : integerPoint u - (q : ℝ) • image G a' = (q : ℝ) • -(image G a' - frac q u) := by
    rw [neg_sub, smul_sub]
    exact congrArg (· - _) (smul_inv_smul₀ hq.ne' _).symm
  have mass_pos : 0 < mass q G r a' := rhoCoset_pos isLat_integerLattice (by positivity) _
  rw [ideal, zGauss, real_pi_integerGaussianAt (by positivity), scaled, gaussianWeight_smul hq.ne', gaussianWeight_neg,
    ← mass, mul_div_cancel₀ _ mass_pos.ne']

variable [NeZero q']

section
variable (h : IsDiscreteLattice (switchLat G q')) (pos : 0 < r)
include h pos

/-- Only the triples `triple a' u` occur. -/
private theorem exists_triple {p} (hp : joint q G q' r p ≠ 0) : ∃ u, triple q G p.2.2 u = p := by
  obtain ⟨a, f, a'⟩ := p
  obtain ⟨occurs, chosen⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul (joint_apply a f a' ▸ hp))
  have point : rep a + f ∈ switchLat G q' := by simpa [add_comm] using (mem_support_cosetLaw h pos).1 occurs
  have solves : a' ∈ solutions G q' (rep a + f) := (PMF.mem_support_uniformOnSet (solutions_nonempty point)).1 chosen
  obtain ⟨z, hz⟩ := (intCoords _).surjective ⟨_, mem_solutions.1 solves⟩
  have shift : integerPoint z = image G a' - (rep a + f) := congrArg Subtype.val hz
  refine ⟨(fun j => ((a j).val : ℤ)) + fun j => q * z j, Prod.ext (by ext; simp [triple]) (Prod.ext ?_ rfl)⟩
  simp only [triple, map_add, frac_mul, shift, rep]
  abel

/-- Equation (3.1). -/
private theorem proportional_triple (hε : 0 < ε) (hε' : ε < 1) (hr : smoothingParameter ε (switchLat G q') ≤ r) :
    Proportional (nearRatio ε) (fun z : (Fin n' → ZMod q') × (Fin n → ℤ) => joint q G q' r (triple q G z.1 z.2))
      fun z => .ofReal (gaussianWeight r (image G z.1 - frac q z.2)) := by
  have lifted (u : Fin n → ℤ) : rep (fun j => (u j : ZMod q)) - frac q u ∈ integerLattice (Fin n) := by
    rw [rep, ← map_sub, frac_mem_intLat]
    simp
  have solves (a' u) : a' ∈ solutions G q' (rep (fun j => (u j : ZMod q)) + (image G a' - frac q u)) := by
    rw [mem_solutions, ← neg_mem_iff]
    convert lifted u using 1
    abel
  have point (a' : Fin n' → ZMod q') (u) : image G a' - frac q u - -rep (fun j => (u j : ZMod q)) ∈ switchLat G q' := by
    convert add_mem (image_mem a') (intLat_le (lifted u)) using 1
    abel
  have full : linearSpan (switchLat G q') = ⊤ := top_unique
    (linearSpan_integerLattice.ge.trans (Submodule.span_mono intLat_le))
  have card : (solutions G q' 0).card ≠ 0 := (solutions_nonempty (zero_mem _)).card_ne_zero
  have offsets : Proportional (nearRatio ε) (fun z : (Fin n' → ZMod q') × (Fin n → ℤ) =>
      cosetLaw (switchLat G q') r (-rep fun j => (z.2 j : ZMod q)) (image G z.1 - frac q z.2))
      fun z => .ofReal (gaussianWeight r (image G z.1 - frac q z.2)) :=
    (((nearConst_of_eta h full hε pos hr).comp _).proportional_div hε' _).congr (fun z => by
      rw [← real_cosetLaw h pos (point z.1 z.2), PMF.ofReal_real]) fun _ => rfl
  refine .one_trans (.of_eq (C := uniformLaw (Fin n → ZMod q) 0 * ((solutions G q' 0).card : ℝ≥0∞)⁻¹) (by simp)
    (by simp [ENNReal.mul_eq_top, card, NeZero.ne]) fun z => ?_) offsets
  rw [triple, joint_apply, PMF.uniformOnSet_apply ⟨_, solves ..⟩, ite_eq_left (solves ..), card_solutions (solves ..),
    mul_assoc, mul_comm _⁻¹]
  simp

/-- By Claim 2.1 and Lemma 2.7 for `q⁻¹ℤ^n`: `a'` is nearly uniform, and given `a'` the vector `-f` is close to
`D_(q⁻¹ℤ^n-v,r)`. -/
private theorem tv_joint_le (hε : 0 < ε) (hε' : ε < 1) (hr : smoothingParameter ε (switchLat G q') ≤ r)
    (hq : etaBound n ε ≤ q * r) :
    (joint q G q' r).totalVariation (model q G q' r) ≤ 4 * ε := by
  have smooth : smoothingParameter ε (integerLattice (Fin n)) ≤ q * r :=
    (eta_integerLattice_le hε).trans (by simpa [etaBound] using hq)
  have masses : NearConst ε (mass q G r (q' := q')) :=
    (nearConst_of_eta isLat_integerLattice linearSpan_integerLattice hε
    (mul_pos (Nat.cast_pos.2 (NeZero.pos _)) pos) smooth).comp _
  have weights : Proportional (nearRatio ε) (fun z => .ofReal (gaussianWeight r (image G z.1 - frac q z.2)))
      ((uniformLaw _).bind fun a' : Fin n' → ZMod q' => (ideal q G r a').map (a', ·)) := by
    refine (((masses.proportional.trans_one (Proportional.uniform _).symm).comp Prod.fst).mul_right
      fun z => ideal q G r z.1 z.2).congr (fun z => ?_) fun z => PMF.bind_map_prod_apply ..
    rw [gaussianWeight_offset pos, ENNReal.ofReal_mul' (PMF.real_nonneg ..), PMF.ofReal_real]
  have on_triples := ((proportional_triple (q := q) h pos hε hε' hr).trans weights).congr (fun _ => rfl)
    (PMF.map_apply_of_injective _ (injective_triple (q := q) (G := G)))
  have near : Proportional (nearRatio ε * nearRatio ε) (joint q G q' r) (model q G q' r) := by
    refine on_triples.of_comp (fun p out => by_contra fun occurs => ?_) fun p out =>
      (PMF.apply_eq_zero_iff _ _).2 fun mem => out (Set.image_subset_range _ _ (PMF.support_map .. ▸ mem))
    obtain ⟨u, hu⟩ := exists_triple h pos occurs
    exact out ⟨(_, u), hu⟩
  have loss : 1 - 4 * ε ≤ (nearRatio ε * nearRatio ε : ℝ≥0) := by
    push_cast
    nlinarith [one_sub_le_nearRatio hε.le, sq_nonneg (1 - nearRatio ε : ℝ)]
  exact tv_le_of_mul_le fun p => (mul_le_mul_of_nonneg_right loss (PMF.real_nonneg ..)).trans (near.mul_pmf_real_le p)

end

/-! ## Lemma 3.5 -/

/-- The law of the output on the input `(a, g a e)`, for uniform `a` and `e ∼ φ`. -/
private theorem mix_bind_switch {X : Type} [MeasurableSpace X] (φ : Measure X) [IsProbabilityMeasure φ]
    {g : (Fin n → ZMod q) → X → UnitAddCircle} (hg : ∀ a, Measurable (g a)) :
    ((uniformLaw _).mix fun a => φ.map fun e => (a, g a e)).bind (switch G q' r B) = (joint q G q' r).mix fun p =>
      ((realGaussian (r * B)).prod φ).map fun e => (p.2.2, g p.1 e.2 + (e.1 : UnitAddCircle)) := by
  have random : Measurable (switch (q := q) G q' r B) := (isRandom_switch ..).measurable
  have output (b : UnitAddCircle) : Measurable fun p : (Fin n' → ZMod q') × ℝ =>
      ((p.1, b + (p.2 : UnitAddCircle)) : Pair n' q') := by fun_prop
  rw [PMF.bind_mix _ _ random, joint, PMF.mix_bind]
  congr 1 with a : 1
  have joint_output (a' : Fin n' → ZMod q') : Measurable fun e : ℝ × X =>
      ((a', g a e.2 + (e.1 : UnitAddCircle)) : Pair n' q') := by fun_prop
  rw [Measure.bind_map _ (by fun_prop) random, PMF.mix_map, ← PMF.mix_map (f := Prod.snd) (K := fun a' =>
    ((realGaussian (r * B)).prod φ).map fun e : ℝ × X => ((a', g a e.2 + (e.1 : UnitAddCircle)) : Pair n' q'))]
  simp only [switch, PMF.toMeasure_prod_eq_mix, PMF.map_mix _ _ (output _),
    Measure.map_map (output _) measurable_prodMk_left, Function.comp_def]
  rw [Measure.bind_mix_comm _ _ fun y => Measure.measurable_map_right _ (by unfold Function.uncurry; fun_prop)]
  congr 1 with y : 1
  rw [Measure.map_prod_eq_bind _ _ (joint_output y), Measure.bind_map_comm _ _ (joint_output y)]

/-- By Lemma 2.9, `⟨-f, s⟩ + e' + e` is close to a Gaussian; `u - c = -q f`. -/
private theorem tv_error_le (hε : 0 < ε) (hε' : ε < 1 / 2) (hn : 1 ≤ n) (hr : √2 * etaBound n ε ≤ q * r) (hB : 0 ≤ B)
    {s : Fin n → ℤ} (hs : (s ⬝ᵥ s : ℤ) ≤ B ^ 2) (c : Fin n → ℝ) :
    ((zGauss (q * r) c).mix fun u => ((realGaussian (r * B)).prod (realGaussian α)).map fun e =>
      (fun j => s j / q : Fin n → ℝ) ⬝ᵥ (fun j => u j - c j) + e.1 + e.2).totalVariation
        (realGaussian √(α ^ 2 + r ^ 2 * ((s ⬝ᵥ s : ℤ) + B ^ 2))) ≤ 4 * ε := by
  set z : Fin n → ℝ := fun j => s j / q
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos _)
  have pos : 0 < r := (mul_pos_iff_of_pos_left hq).1 (hr.trans_lt' (by positivity))
  have scale : (q * r) ^ 2 * z ⬝ᵥ z = r ^ 2 * (s ⬝ᵥ s : ℤ) := by
    simp only [z, dotProduct, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have dot_nonneg : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun j _ => mul_self_nonneg (z j)
  have widths : α ^ 2 + r ^ 2 * ((s ⬝ᵥ s : ℤ) + B ^ 2) = √((q * r) ^ 2 * z ⬝ᵥ z + (r * B) ^ 2) ^ 2 + α ^ 2 := by
    rw [sq_sqrt (by positivity), scale]
    ring
  have short : (q * r) ^ 2 * z ⬝ᵥ z ≤ (r * B) ^ 2 := by
    rw [scale, mul_pow]
    gcongr
  have close := tv_inner_add_realGaussian_of_le hε hε' hn hr (mul_nonneg pos.le hB) z c short
  have shift (x : ℝ) : ((realGaussian (r * B)).prod (realGaussian α)).map (fun e => x + e.1 + e.2) =
      (((realGaussian (r * B)).map (x + ·)).prod (realGaussian α)).map fun e => e.1 + e.2 :=
    ((measurable_add.measurePreserving _).comp
      (((measurable_const_add x).measurePreserving _).prod (.id _))).map_eq
  simp only [shift]
  rw [widths, ← realGaussian_conv, Measure.conv, ← PMF.map_mix _ _ measurable_add, ← PMF.mix_prod]
  calc _ ≤ _ := Measure.tv_map_le _ _ measurable_add
    _ ≤ _ + (realGaussian α).totalVariation (realGaussian α) := Measure.tv_prod_le ..
    _ ≤ 4 * ε := by simpa using close

/-- `⟨a, s⟩ = ⟨a', G s⟩ + ⟨-f, s⟩` modulo one, for `a = u/q` and `-f = u/q - Gᵀ a'`. -/
private theorem toAddCircle_eq_add (u s : Fin n → ℤ) (a' : Fin n' → ZMod q') :
    ZMod.toAddCircle ((fun j => (u j : ZMod q)) ⬝ᵥ fun j => (s j : ZMod q)) =
      ZMod.toAddCircle (a' ⬝ᵥ fun i => ((G *ᵥ s) i : ZMod q')) +
        (((fun j => s j / q : Fin n → ℝ) ⬝ᵥ fun j => u j - q * image G a' j : ℝ) : UnitAddCircle) := by
  have lift : a' = fun i => (((a' i).val : ℤ) : ZMod q') := by simp
  conv_rhs => enter [1]; rw [lift]
  rw [toAddCircle_dotProduct, toAddCircle_dotProduct, ← AddCircle.coe_add, dotProduct_mulVec, ← mulVec_transpose]
  simp only [image, frac_apply]
  generalize Gᵀ *ᵥ (fun i => ((a' i).val : ℤ)) = v
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div, ← Finset.sum_add_distrib]
  congr 2 with j
  field

section
variable {b : Fin n → E n} (hb : IsBasis b (switchLat G q')) (hε : 0 < ε) (hε' : ε < 1 / 2) (hn : 1 ≤ n)
  (hr : max (q : ℝ)⁻¹ (maxGramSchmidtNorm b) * (√2 * etaBound n ε) ≤ r)
include hb hε hn hr

omit [NeZero q'] in
/-- `r ≥ η_ε(Λ)` and `r ≥ √2 η_ε(q⁻¹ℤ^n)`, by Lemma 2.5. -/
private theorem smooth_of_le :
    0 < r ∧ smoothingParameter ε (switchLat G q') ≤ r ∧ etaBound n ε ≤ q * r ∧ √2 * etaBound n ε ≤ q * r := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos _)
  have eta_pos : 0 < etaBound n ε := etaBound_pos hε hn
  have eta_le : etaBound n ε ≤ √2 * etaBound n ε := le_mul_of_one_le_left eta_pos.le (one_le_sqrt.2 one_le_two)
  have grid : (q : ℝ)⁻¹ * (√2 * etaBound n ε) ≤ r := le_trans (by gcongr; exact le_max_left ..) hr
  have wide := (inv_mul_le_iff₀ hq).1 grid
  refine ⟨grid.trans_lt' (by positivity), (eta_le_etaBound hb hε).trans (le_trans ?_ hr), eta_le.trans wide, wide⟩
  gcongr
  exact le_max_right ..

include hε'

/-- BLPRS13 Lemma 3.5, first item. -/
theorem tv_switch_unif : ((unifPair n q).bind (switch G q' r B)).totalVariation (unifPair n' q') ≤ 4 * ε := by
  obtain ⟨pos, smooth, grid, -⟩ := smooth_of_le hb hε hn hr
  have shift (v : Fin n' → ZMod q') : ((realGaussian (r * B)).prod volume).map
      (fun e : ℝ × UnitAddCircle => (v, e.2 + (e.1 : UnitAddCircle))) = volume.map (v, ·) := by
    have invariant (e : ℝ) : volume.map (fun b : UnitAddCircle => (v, b + e)) = volume.map (v, ·) :=
      ((measurable_prodMk_left.measurePreserving _).comp (measurePreserving_add_right volume _)).map_eq
    simp [Measure.map_prod_eq_bind _ _ (f := fun e : ℝ × UnitAddCircle => (v, e.2 + (e.1 : UnitAddCircle)))
      (by fun_prop), invariant]
  have uniform : unifPair n' q' = (model q G q' r).mix fun p => volume.map (p.2.2, ·) := by
    simp [unifPair_eq_mix, model, PMF.mix_map, PMF.mix_bind, triple]
  rw [uniform, unifPair_eq_mix, mix_bind_switch volume fun _ => measurable_id']
  simp only [shift]
  exact (PMF.tv_mix_le ..).trans (tv_joint_le hb.isLat pos hε (by linarith) smooth grid)

/-- BLPRS13 Lemma 3.5, second item. -/
theorem tv_switch_lwe (hB : 0 ≤ B) (α : ℝ) (s : Fin n → ℤ) (hs : (s ⬝ᵥ s : ℤ) ≤ B ^ 2) :
    ((torusSample α (q := q) fun j => s j).bind (switch G q' r B)).totalVariation
      (torusSample √(α ^ 2 + r ^ 2 * ((s ⬝ᵥ s : ℤ) + B ^ 2)) (q := q') fun i => (G *ᵥ s) i) ≤ 10 * ε := by
  obtain ⟨pos, smooth, grid, wide⟩ := smooth_of_le hb hε hn hr
  let output (p : (Fin n → ZMod q) × (E n) × (Fin n' → ZMod q')) : Measure (Pair n' q') :=
    ((realGaussian (r * B)).prod (realGaussian α)).map fun e =>
      (p.2.2, ZMod.toAddCircle (p.1 ⬝ᵥ fun j => (s j : ZMod q)) + (e.2 : UnitAddCircle) + (e.1 : UnitAddCircle))
  let sample (a' : Fin n' → ZMod q') (x : ℝ) : Pair n' q' :=
    (a', ZMod.toAddCircle (a' ⬝ᵥ fun i => ((G *ᵥ s) i : ZMod q')) + (x : UnitAddCircle))
  have hsample (a') : Measurable (sample a') := by fun_prop
  have offset :
      ((torusSample α (q := q) fun j => s j).bind (switch G q' r B)).totalVariation ((model q G q' r).mix output) ≤
      4 * ε := by
    rw [torusSample_eq_mix, mix_bind_switch _ fun _ => by fun_prop]
    exact (PMF.tv_mix_le ..).trans (tv_joint_le hb.isLat pos hε (by linarith) smooth grid)
  have error : ((model q G q' r).mix output).totalVariation
      (torusSample √(α ^ 2 + r ^ 2 * ((s ⬝ᵥ s : ℤ) + B ^ 2)) (q := q') fun i => (G *ᵥ s) i) ≤ 4 * ε := by
    simp only [torusSample_eq_mix, model, PMF.mix_map, PMF.mix_bind]
    refine PMF.tv_mix_mix_le _ _ _ fun a' => ?_
    have close := tv_error_le (α := α) hε hε' hn wide hB hs ((q : ℝ) • image G a').ofLp
    refine le_of_eq_of_le ?_ ((Measure.tv_map_le _ _ (hsample a')).trans close)
    rw [PMF.map_mix _ _ (hsample a')]
    congr 2 with u : 1
    rw [Measure.map_map (hsample a') (by fun_prop)]
    simp [output, triple, sample, toAddCircle_eq_add (G := G) u s a', Function.comp_def, add_comm, add_left_comm]
  have := (isRandom_switch (q := q) G q' r B).isProbabilityMeasure_bind (μ := torusSample α fun j => s j)
  exact (Measure.tv_triangle ..).trans ((add_le_add offset error).trans (by linarith))

end

/-! ## Theorem 3.1 -/

section
variable {T : (Fin m → Pair n q) → ℝ} (hT : IsAcceptanceFunction T)
include hT

private theorem abs_integral_sub_le (s : Fin n → ZMod q) {t t' : ℝ} (pos : 0 < t) (le : t ≤ t') :
    |∫ x, T x ∂(.pi fun _ => torusSample t s) - ∫ x, T x ∂.pi fun _ => torusSample t' s| ≤ m * (t' / t - 1) := by
  have one : (torusSample t s).totalVariation (torusSample t' s) ≤ t' / t - 1 := by
    rw [torusSample_eq_mix, torusSample_eq_mix]
    exact PMF.tv_mix_mix_le _ _ _ fun a => (Measure.tv_map_le _ _ (by fun_prop)).trans (tv_realGaussian_le pos le)
  calc _ ≤ _ := hT.abs_integral_sub_le_tv ..
    _ ≤ ∑ _ : Fin m, (torusSample t s).totalVariation (torusSample t' s) := Measure.tv_pi_le ..
    _ ≤ m * (t' / t - 1) := by simpa using mul_le_mul_of_nonneg_left one m.cast_nonneg

/-- The probability of acceptance depends continuously on the noise rate. -/
private theorem continuousOn_integral (s : Fin n → ZMod q) :
    ContinuousOn (fun t => ∫ x, T x ∂.pi fun _ => torusSample t s) (.Ioi 0) := by
  intro t₀ (pos : 0 < t₀)
  have bound : ContinuousAt (fun t => m * (max t t₀ / min t t₀ - 1)) t₀ := by
    fun_prop (disch := simp [pos.ne'])
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (by simpa [pos.ne'] using bound.continuousWithinAt.tendsto))
  filter_upwards [self_mem_nhdsWithin] with t (t_pos : 0 < t)
  obtain le | le := le_total t t₀
  · simpa [dist_eq, le] using abs_integral_sub_le hT s t_pos le
  · simpa [dist_eq, le, abs_sub_comm] using abs_integral_sub_le hT s pos le

/-- The noise rate may depend on more than the secret: given the secret, the mean of the probabilities of acceptance is
the probability for one rate. -/
theorem Wins.le_adv_mix {A : Type} {D : PMF A} {g : A → Fin n → ℤ} {β ζ : ℝ} (h : Wins T (D.map g) β ζ) {ρ : A → ℝ}
    (hρ : ∀ a, ρ a ∈ Set.Ioc 0 β) :
    ζ ≤ adv T (D.mix fun a => .pi fun _ => torusSample (ρ a) fun j => g a j) (unifLaw n m q) := by
  let p (s : Fin n → ℤ) (t : ℝ) : ℝ := ∫ x, T x ∂.pi fun _ => torusSample t (q := q) fun j => s j
  have mem (s t) : p s t ∈ Set.Icc 0 1 := hT.integral_mem _
  choose rate rate_mem mean using fun s => PMF.exists_eq_ex (D.given {a | g a = s}) isPreconnected_Ioc
    ((continuousOn_integral hT _).mono Set.Ioc_subset_Ioi_self) (mem s) hρ
  have total : ((D.map g).expectation fun s => (D.given {a | g a = s}).expectation fun a => p s (ρ a)) =
      D.expectation fun a => p (g a) (ρ a) := by
    have bounded (z : (Fin n → ℤ) × A) : |p z.1 (ρ z.2)| ≤ 1 := abs_le.2 ⟨by linarith [(mem z.1 (ρ z.2)).1], (mem ..).2⟩
    have joint := congrArg (·.expectation fun z => p z.1 (ρ z.2)) (D.bind_given g fun s a => .pure (s, a))
    simpa only [(PMF.Bdd.of_abs_le bounded).hasEx.ex_bind, PMF.ex_pure] using joint
  refine (h rate rate_mem).trans_eq ?_
  rw [adv, adv, lweLaw_eq_mix, hT.integral_mix, hT.integral_mix, ← total]
  simp only [← mean, p]

end

/-- The square of the least `r` that Lemma 3.5 allows, for `w = max(q⁻¹, ‖B̃‖)`. -/
theorem least_sq (w : ℝ) (hε : 0 < ε) (hn : 1 ≤ n) :
    (w * (√2 * etaBound n ε)) ^ 2 = 2 / π * log (2 * n * (1 + 1 / ε)) * w ^ 2 := by
  have log_pos : 0 < log (2 * n * (1 + 1 / ε)) / π := sqrt_pos.1 (etaBound_pos hε hn)
  simp only [mul_pow, sq_sqrt zero_le_two, etaBound, sq_sqrt log_pos.le]
  ring

/-- P04, proof of Corollary 8.3: if `β² = α² + 2 (rB)²`, then the inequality in the hypothesis of Theorem 3.1 and
Corollary 3.2 is equivalent to the lower bound for `r` in Lemma 3.5. -/
theorem printed_iff_le_width {w : ℝ} (hε : 0 < ε) (hn : 1 ≤ n) (hr : 0 ≤ r) (hB : 0 < B)
    (rate : β ^ 2 = α ^ 2 + 2 * (r * B) ^ 2) :
    α ^ 2 + 4 / π * log (2 * n * (1 + 1 / ε)) * (w * B) ^ 2 ≤ β ^ 2 ↔ |w| * (√2 * etaBound n ε) ≤ r := by
  have term : 4 / π * log (2 * n * (1 + 1 / ε)) * (w * B) ^ 2 = (|w| * (√2 * etaBound n ε)) ^ 2 * (2 * B ^ 2) := by
    rw [least_sq _ hε hn, sq_abs]
    ring
  have bound : 2 * (r * B) ^ 2 = r ^ 2 * (2 * B ^ 2) := by ring
  rw [rate, add_le_add_iff_left, term, bound, mul_le_mul_iff_left₀ (by positivity), sq_le_sq₀ (by positivity) hr]

section
variable {b : Fin n → E n} (hb : IsBasis b (switchLat G q')) {D : PMF (Fin n → ℤ)}
  {T : (Fin m → Pair n' q') → ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hn : 1 ≤ n)
  (hB : 0 ≤ B) (hβ : 0 < β) (hD : D.prob {s | B ^ 2 < (s ⬝ᵥ s : ℤ)} ≤ δ)
include hb hε hε' hn hB hβ hD

/-- BLPRS13 Theorem 3.1, the loss in advantage, for every `r` as in Lemma 3.5 with `α² + 2 (rB)² ≤ β²` (see
`printed_iff_le_width`). The noise rate of the output depends on `s`; `Wins.le_adv_mix` passes to rates that depend on
the new secret `G s` only, as in Definition 2.14. -/
theorem wins_switchEach (width : max (q : ℝ)⁻¹ (maxGramSchmidtNorm b) * (√2 * etaBound n ε) ≤ r)
    (le : α ^ 2 + 2 * (r * B) ^ 2 ≤ β ^ 2) (hT : IsAcceptanceFunction T) (h : Wins T (D.map (G *ᵥ ·)) β ζ) :
    Wins (q := q) (after (switchEach G q' r B) T) D α (ζ - (δ + 14 * ε * m)) := by
  intro a ha
  have one : IsRandom (switch (q := q) G q' r B) := isRandom_switch ..
  have all : IsRandom (switchEach (m := m) (q := q) G q' r B) := isRandom_switchEach ..
  have _ (μ) [IsProbabilityMeasure μ] := all.isProbabilityMeasure_bind (μ := μ)
  let rate (s : Fin n → ℤ) : ℝ := √(a s ^ 2 + r ^ 2 * ((s ⬝ᵥ s : ℤ) + B ^ 2))
  have rate_pos (s) : 0 < rate s := by
    have dot_nonneg : (0 : ℝ) ≤ (s ⬝ᵥ s : ℤ) := mod_cast Finset.sum_nonneg fun j _ => mul_self_nonneg (s j)
    have noise_pos := (ha s).1
    positivity
  have rate_le (s) (hs : (s ⬝ᵥ s : ℤ) ≤ B ^ 2) : rate s ≤ β := by
    refine sqrt_le_iff.2 ⟨hβ.le, ?_⟩
    calc a s ^ 2 + r ^ 2 * ((s ⬝ᵥ s : ℤ) + B ^ 2) ≤ α ^ 2 + r ^ 2 * (B ^ 2 + B ^ 2) := by
          gcongr
          exacts [(ha s).1.le, (ha s).2]
      _ = α ^ 2 + 2 * (r * B) ^ 2 := by ring
      _ ≤ β ^ 2 := le
  let output : Measure (Fin m → Pair n' q') :=
    D.mix fun s => .pi fun _ => torusSample (min (rate s) β) fun i => (G *ᵥ s) i
  have unif_close : ((unifLaw n m q).bind (switchEach G q' r B)).totalVariation (unifLaw n' m q') ≤ m * (4 * ε) :=
    one.tv_pi_bind_le (tv_switch_unif hb hε hε' hn width) m
  have lwe_close : ((lweLaw m q D a).bind (switchEach G q' r B)).totalVariation output ≤ m * (10 * ε) + δ := by
    rw [lweLaw_eq_mix, PMF.bind_mix _ _ all.measurable]
    refine (PMF.tv_mix_mix_le_add_pr (by positivity) fun s _ hs => ?_).trans (add_le_add le_rfl hD)
    simp only [min_eq_left (rate_le s (not_lt.1 hs))]
    exact one.tv_pi_bind_le (tv_switch_lwe hb hε hε' hn width hB _ s (not_lt.1 hs)) m
  have wins : ζ ≤ adv T output (unifLaw n' m q') := h.le_adv_mix hT fun s => ⟨lt_min (rate_pos s) hβ, min_le_right ..⟩
  rw [adv_after hT all]
  linarith [adv_le_adv_add hT (μ := output) (ν := unifLaw n' m q')
    (μ' := (lweLaw m q D a).bind (switchEach G q' r B)) (ν' := (unifLaw n m q).bind (switchEach G q' r B))]

end

/-! ## Corollary 3.2: `G = I`, `B = I/q'` -/

open Pointwise in
private theorem switchLat_one : switchLat (1 : Matrix (Fin n) (Fin n) ℤ) q' = (q' : ℝ)⁻¹ • integerLattice (Fin n) := by
  ext v
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · intro hv
    obtain ⟨_, ⟨x, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨z, rfl⟩ : ∃ z, integerPoint z = w := ((intCoords _).surjective ⟨w, hw⟩).imp fun _ => congrArg Subtype.val
    refine ⟨_, (intCoords _ (x + fun j => q' * z j)).2, (map_add (frac q') x fun j => q' * z j).trans ?_⟩
    simp [frac_mul]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨z, rfl⟩ : ∃ z, integerPoint z = w := ((intCoords _).surjective ⟨w, hw⟩).imp fun _ => congrArg Subtype.val
    exact Submodule.mem_sup_left ⟨z, by simp [frac]⟩

/-- For `G = I` the solution is unique: `a' = y` modulo `q'`, for the integer vector `y = q'(a + f)`. -/
theorem map_snd_choices_one (hr : 0 < r) (a : Fin n → ZMod q) : (choices 1 q' r a).map Prod.snd =
    (zGauss (q' * r) fun j => q' * ((a j).val / q : ℝ)).map fun y j => (y j : ZMod q') := by
  have hq' : (0 : ℝ) < q' := Nat.cast_pos.2 (NeZero.pos _)
  have width_pos : 0 < q' * r := mul_pos hq' hr
  have offset : cosetLaw (switchLat (n' := n) 1 q') r (-rep a) =
      (zGauss (q' * r) ((q' : ℝ) • rep a).ofLp).map fun y => frac q' y - rep a := by
    have scaled := map_smul_cosetLaw (isLat_integerLattice (ι := Fin n)) width_pos (inv_pos.2 hq') (-((q' : ℝ) • rep a))
    rw [inv_mul_cancel_left₀ hq'.ne', smul_neg, inv_smul_smul₀ hq'.ne'] at scaled
    rw [switchLat_one, ← scaled, cosetLaw_eq, neg_neg, ← map_intCoords_pi_integerGaussianAt width_pos, PMF.map_comp,
      PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun y => by simp [frac, sub_eq_add_neg, hq'.ne'])
  have unique (y : Fin n → ℤ) : solutions (n' := n) 1 q' (frac q' y) = {fun j => (y j : ZMod q')} := by
    ext a'
    simp [mem_solutions, image, ← map_sub, frac_mem_intLat, sub_eq_zero, funext_iff]
  have single (a' : Fin n → ZMod q') : PMF.uniformOnSet ({a'} : Finset _) = .pure a' := PMF.ext fun x => by
    simp [PMF.uniformOnSet_apply, PMF.pure_apply]
  have center : ((q' : ℝ) • rep a).ofLp = fun j => q' * ((a j).val / q : ℝ) := by
    ext j
    simp [rep, frac_apply]
  simp only [choices, offset, center, PMF.bind_map', add_sub_cancel, unique, single, PMF.pure_map, PMF.map_bind]
  rfl

variable (q') in
/-- The map of Corollary 3.2. -/
@[expose] noncomputable def switchAll (r B : ℝ) : (Fin m → Pair n q) → Measure (Fin m → Pair n q') :=
  switchEach 1 q' r B

variable (q') in
theorem isRandom_switchAll (r B : ℝ) : IsRandom (switchAll (m := m) (n := n) (q := q) q' r B) :=
  isRandom_switchEach ..

section
variable {D : PMF (Fin n → ℤ)} {T : (Fin m → Pair n q') → ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hn : 1 ≤ n) (hq : q' ≤ q)
include hε hε' hn hq

/-- BLPRS13 Corollary 3.2, the loss in advantage: Theorem 3.1 for `G = I`. -/
theorem wins_switchAll (hB : 0 ≤ B) (hβ : 0 < β) (hD : D.prob {s | B ^ 2 < (s ⬝ᵥ s : ℤ)} ≤ δ)
    (width : (q' : ℝ)⁻¹ * (√2 * etaBound n ε) ≤ r) (le : α ^ 2 + 2 * (r * B) ^ 2 ≤ β ^ 2) (hT : IsAcceptanceFunction T)
    (h : Wins T D β ζ) : Wins (q := q) (after (switchAll q' r B) T) D α (ζ - (δ + 14 * ε * m)) := by
  have hq' : (0 : ℝ) < q' := Nat.cast_pos.2 (NeZero.pos _)
  let unit := EuclideanSpace.basisFun (Fin n) ℝ
  have basis : IsBasis (fun i => (q' : ℝ)⁻¹ • unit i) (switchLat 1 q') := switchLat_one (q' := q') ▸
    IsBasis.smul ⟨unit.orthonormal.linearIndependent, integerLattice_eq_span.symm⟩ (inv_ne_zero hq'.ne')
  have longest : max (q : ℝ)⁻¹ (maxGramSchmidtNorm fun i => (q' : ℝ)⁻¹ • unit i) ≤ (q' : ℝ)⁻¹ :=
    max_le (by gcongr) (maxGramSchmidtNorm_le_of_norm_le
      (by positivity) fun i => by simp [norm_smul, unit.orthonormal.1 i])
  refine wins_switchEach basis hε hε' hn hB hβ hD (le_trans ?_ width) le hT
    (by simpa [PMF.map_id'] using h)
  gcongr

end

end QL.BLPRS
