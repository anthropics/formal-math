/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Uniform.Matrix
import QL.P02.Sis.Trial
import Mathlib.Data.ZMod.Units
public import QLStatement.P02.Lemmas.Ideal
import QL.Prob.Tail.Chernoff
import QL.Prob.Pmf.FoldlM

/-! # Paper 2, Section 11.2: `ℚ/ℤ`, inequality (11.1), Lemma 11.7; locality and averages over subgroups -/

public section

namespace QL.P02

open Euclid Real Submodule Matrix InnerProductSpace
open Common hiding latticeOf HasIndependentColumns
open PMF (uniformOnSet mem_of_mem_support_uniformOnSet)
open scoped ENNReal

/-! ## The group `ℚ/ℤ` -/

/-- `ℚ/ℤ` -/
abbrev Tor : Type := AddCircle (1 : ℚ)

/-- Division by `q`. -/
@[expose] noncomputable def toTor (q : ℕ) [NeZero q] : ZMod q →+ Tor :=
  ZMod.lift q ⟨AddMonoidHom.mk' (fun z : ℤ => ((z / q : ℚ) : Tor)) fun a b => by simp [add_div],
    by simp [NeZero.ne q]⟩

/-- The inverse of `toTor` on `𝕋_q`. -/
@[expose] noncomputable def ofTor (q : ℕ) (x : Tor) : ZMod q := readRat q (AddCircle.equivIco 1 0 x)

theorem ofTor_coe (q : ℕ) (x : ℚ) : ofTor q x = readRat q x := by
  have fract : (AddCircle.equivIco (1 : ℚ) 0 x : ℚ) = Int.fract x := toIcoMod_zero_one x
  rw [ofTor, fract, readRat, readRat, Int.fract_fract]

section
variable {q : ℕ} [NeZero q]

theorem toTor_intCast (z : ℤ) : toTor q z = ((z / q : ℚ) : Tor) := by
  rw [toTor, ZMod.lift_coe]
  rfl

theorem toTor_val (x : ZMod q) : toTor q x = ((x.val / q : ℚ) : Tor) := by
  simpa using toTor_intCast (q := q) x.val

theorem toTor_injective : Function.Injective (toTor q) := by
  refine (injective_iff_map_eq_zero _).2 fun x h => ?_
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [toTor_intCast, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul, mul_one, eq_div_iff (NeZero.ne (q : ℚ))] at hk
  obtain rfl : k * q = z := mod_cast hk
  simp

theorem exists_toTor_eq {x : Tor} : (∃ y, toTor q y = x) ↔ q • x = 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨y, rfl⟩
    simp [← map_nsmul]
  · induction x using QuotientAddGroup.induction_on with | _ x
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hk
    exact ⟨k, by rw [toTor_intCast, hk, mul_div_cancel_left₀ _ (NeZero.ne (q : ℚ))]⟩

theorem ofTor_toTor (x : ZMod q) : ofTor q (toTor q x) = x := by
  have hq : (0 : ℚ) < q := mod_cast NeZero.pos q
  have fract : Int.fract (x.val / q : ℚ) = x.val / q :=
    Int.fract_eq_self.2 ⟨by positivity, (div_lt_one hq).2 (mod_cast x.val_lt)⟩
  rw [toTor_val, ofTor_coe, readRat, fract, mul_div_cancel₀ _ hq.ne', Int.floor_natCast, Int.cast_natCast,
    ZMod.natCast_zmod_val]

theorem toTor_ofTor {x : Tor} (h : q • x = 0) : toTor q (ofTor q x) = x := by
  obtain ⟨y, rfl⟩ := exists_toTor_eq.2 h
  rw [ofTor_toTor]

theorem ofTor_add {u w : Tor} (hu : q • u = 0) (hw : q • w = 0) : ofTor q (u + w) = ofTor q u + ofTor q w := by
  obtain ⟨u, rfl⟩ := exists_toTor_eq.2 hu
  obtain ⟨w, rfl⟩ := exists_toTor_eq.2 hw
  rw [← map_add, ofTor_toTor, ofTor_toTor, ofTor_toTor]

end

/-! ## The elements `𝐚(c)`; Lemma 11.7 -/

section
variable {n m : ℕ} {q : Fin m → ℕ} [∀ l, NeZero (q l)]

/-- `𝐚_l ∈ (ℚ/ℤ)^n` -/
@[expose] noncomputable def Input.el (a : Input n q) (l : Fin m) : Fin n → Tor := fun i => toTor (q l) (a l i)

/-- `𝐚(c) = ∑_l c_l 𝐚_l` -/
@[expose] noncomputable def Input.tor (a : Input n q) (c : Fin m → ℤ) : Fin n → Tor := ∑ l, c l • a.el l

theorem Input.tor_apply (a : Input n q) (c) (i) : a.tor c i = (a.eval c i : Tor) := by
  simp only [tor, el, eval, Finset.sum_apply, Pi.smul_apply, toTor_val, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) _ _).symm

theorem Input.tor_add (a : Input n q) (c c') : a.tor (c + c') = a.tor c + a.tor c' := by
  simp [tor, add_smul, Finset.sum_add_distrib]

theorem Input.tor_smul (a : Input n q) (k : ℤ) (c) : a.tor (k • c) = k • a.tor c := by
  simp [tor, Finset.smul_sum, mul_smul]

theorem Input.tor_sum (a : Input n q) {ι : Type} (s : Finset ι) (c : ι → Fin m → ℤ) :
    a.tor (∑ i ∈ s, c i) = ∑ i ∈ s, a.tor (c i) := map_sum (AddMonoidHom.mk' a.tor a.tor_add) c s

theorem Input.tor_single (a : Input n q) (l) (k : ℤ) : a.tor (Pi.single l k) = k • a.el l := by
  simp [tor, Pi.single_apply]

theorem Input.add_tor (a a' : Input n q) (c) : (a + a').tor c = a.tor c + a'.tor c := by
  have el_add (l) : (a + a').el l = a.el l + a'.el l := funext fun i => map_add ..
  simp [tor, el_add, Finset.sum_add_distrib]

theorem Input.tor_eq_zero {a : Input n q} {c} : a.tor c = 0 ↔ ∀ i, ∃ z : ℤ, a.eval c i = z := by
  simp only [funext_iff, tor_apply, Pi.zero_apply, AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one,
    eq_comm (a := a.eval c _)]

theorem Input.read_eq (a : Input n q) (Q : ℕ) (c) : a.read Q c = fun i => ofTor Q (a.tor c i) := by
  ext i
  rw [tor_apply, ofTor_coe, read]

/-- The Gram-Schmidt vectors of a triangular family. -/
private theorem gs_of_triangular {f : Fin m → Vec (Fin m)} (pos : ∀ l, 0 < f l l)
    (tri : ∀ l l', l < l' → f l l' = 0) (l) : gramSchmidt ℝ f l = EuclideanSpace.single l (f l l) := by
  refine gramSchmidtVector_eq_of_triangular (g := fun l => EuclideanSpace.single l (f l l)) isLowerSet_univ
    (fun i _ j lt => by simp [EuclideanSpace.inner_single_left, lt.ne]) (fun i _ => ?_) trivial
  have expand : f i - .single i (f i i) = ∑ j ∈ Finset.Iio i, (f i j / f j j) • EuclideanSpace.single j (f j j) := by
    ext j
    rcases lt_trichotomy j i with h | rfl | h
    · simp [Finset.sum_apply, Pi.single_apply, h, h.ne, (pos j).ne']
    · simp [Finset.sum_apply, Pi.single_apply]
    · simp [Finset.sum_apply, Pi.single_apply, h.ne', h.not_gt, tri i j h]
  exact expand ▸ sum_mem fun j hj => smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.1 hj, rfl⟩)

/-- A translation by `v ⊗ x` does not change `𝐚(c)` if `⟨x, ĉ⟩` is an integer. -/
private theorem Translate.tor_eq {r : Fin m → ℚ} {a a' : Input n q} {v x} (h : Translate r v x a a') {c} {z : ℤ}
    (hz : ⟪x, hat r c⟫_ℝ = z) : a'.tor c = a.tor c := by
  choose k hk shift using h
  have integral : ∑ l, (c l : ℚ) * (k l / q l) = z := by
    refine Rat.cast_injective (α := ℝ) ?_
    push_cast
    rw [← hz, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [hk, hat]
    field_simp [NeZero.ne (q l : ℝ)]
  ext i
  simp only [Input.tor, Input.el, Finset.sum_apply, Pi.smul_apply, shift, map_add, smul_add, Finset.sum_add_distrib,
    toTor_intCast, add_eq_left, ← AddCircle.coe_zsmul]
  rw [← QuotientAddGroup.mk_sum, AddCircle.coe_eq_zero_iff]
  refine ⟨z * v i, ?_⟩
  simp only [zsmul_eq_mul, mul_one, Int.cast_mul, ← integral, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- PAPER. P02 Lemma 11.7. -/
theorem read_translate {q : Fin m → ℕ} [∀ l, NeZero (q l)] {r : Fin m → ℚ} {f : Fin m → Vec (Fin m)}
    (diag : ∀ l, 1 ≤ f l l) (tri : ∀ l l', l < l' → f l l' = 0)
    (mem : ∀ l, EuclideanSpace.single l ((q l : ℝ) * r l) ∈ spannedLattice f) :
    LinearIndependent ℝ f ∧ IsBasis (dualFamily f ∘ Fin.rev) (Euclid.dual (spannedLattice f)) ∧
      maxGramSchmidtNorm (dualFamily f ∘ Fin.rev) ≤ 1 ∧
        (∀ x ∈ Euclid.dual (spannedLattice f), ∀ l, ∃ k : ℤ, (k : ℝ) = q l * r l * x l) ∧
      ∀ (a a' : Input n q) v, ∀ x ∈ Euclid.dual (spannedLattice f), Translate r v x a a' →
        ∀ c, hat r c ∈ spannedLattice f → ∀ i, (a'.eval c i : AddCircle (1 : ℚ)) = a.eval c i := by
  have pos (l) : 0 < f l l := one_pos.trans_le (diag l)
  have ind : LinearIndependent ℝ f := by
    refine .of_comp (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap
      (linearIndependent_rows_of_det_ne_zero (A := of fun l l' => f l l') ?_)
    rw [det_of_isLowerTriangular (of fun l l' => f l l') fun i j h => tri i j h]
    exact Finset.prod_ne_zero_iff.2 fun l _ => (pos l).ne'
  refine ⟨ind, (IsBasis.dual ⟨ind, rfl⟩).rev, maxGramSchmidtNorm_le one_pos.le fun i => ?_, fun x hx l => ?_,
    fun a a' v x hx h c hc i => ?_⟩
  · rw [norm_gs_dualFamily_rev ind, gs_of_triangular pos tri, PiLp.norm_single, norm_of_nonneg (pos _).le]
    exact inv_le_one_of_one_le₀ (diag _)
  · obtain ⟨k, hk⟩ := (mem_dual.1 hx).2 _ (mem l)
    exact ⟨k, by simpa [EuclideanSpace.inner_single_right] using hk.symm⟩
  · obtain ⟨z, hz⟩ := (mem_dual.1 hx).2 _ hc
    rw [← Input.tor_apply, ← Input.tor_apply, h.tor_eq hz]

end

/-! ## Conditioning on the coset of a subgroup -/

section
variable {G G' S : Type} [AddCommGroup G] [Fintype G] [AddCommGroup G'] [Fintype G']

/-- A uniform element, given its coset. -/
theorem filter_uniformLaw_coset (H : AddSubgroup G) (a : G) (h) :
    (uniformLaw G).filter {x | x - a ∈ H} h = (uniformOnSet H).map (a + ·) := by
  classical
  have coset : Set.BijOn (a + ·) H (Finset.univ.filter (· - a ∈ H)) :=
    ⟨by simp [Set.MapsTo], (add_right_injective a).injOn, fun x hx => ⟨x - a, by simpa using hx, by simp⟩⟩
  have ne : (Finset.univ.filter (· - a ∈ H)).Nonempty := ⟨a, by simp⟩
  rw [PMF.map_uniformOnSet_of_finite (T := Finset.univ.filter (· - a ∈ H)) (Set.toFinite _) ⟨0, H.zero_mem⟩ coset]
  refine PMF.ext_real fun x => ?_
  rw [PMF.real_filter, PMF.real_uniformOnSet ne, PMF.pr_uniform, PMF.real_uniform]
  simp [div_div_eq_mul_div]

theorem uniformOnSet_bind {H K : AddSubgroup G} (le : K ≤ H) (f : G → PMF S) :
    (uniformOnSet H).bind f = (uniformOnSet H).bind fun e => (uniformOnSet K).bind fun k => f (e + k) := by
  conv_lhs => rw [← PMF.bind_map_add_uniformOnSet (μ := uniformOnSet K) (f := id) fun k hk =>
    le (mem_of_mem_support_uniformOnSet hk)]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, id]
  exact (PMF.bind_comm ..).trans (by simp only [add_comm])

variable {H : AddSubgroup G} {N : ℕ} {K : Fin N → AddSubgroup G} {U : Fin N → G → ℝ} (le : ∀ i, K i ≤ H)
include le

/-- A uniform element of `H` plus independent uniform elements of the subgroups `K i` is uniform. -/
private theorem uniformOnSet_eq_bind_pi :
    uniformOnSet H = (uniformOnSet H).bind fun e => (PMF.pi fun i => uniformOnSet (K i)).map fun k => e + ∑ i, k i := by
  conv_lhs => rw [← PMF.bind_map_add_uniformOnSet (μ := .pi fun i => uniformOnSet (K i)) (f := (∑ i, · i)) fun k hk =>
    sum_mem fun i _ => le i (mem_of_mem_support_uniformOnSet (PMF.mem_support_pi.1 hk i))]
  simp only [← PMF.bind_pure_comp, Function.comp_def, add_comm]
  exact PMF.bind_comm ..

variable (inv : ∀ i j, i ≠ j → ∀ e ∈ H, ∀ k ∈ K j, U i (e + k) = U i e)
include inv

omit [Fintype G] in
private theorem apply_add_sum {k : Fin N → G} (hk : ∀ i, k i ∈ K i) {i} {s : Finset (Fin N)} (hs : i ∉ s) {e}
    (he : e ∈ H) : U i (e + ∑ j ∈ s, k j) = U i e := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.mem_insert, not_or] at hs
    have mem : e + ∑ j ∈ s, k j ∈ H := add_mem he (sum_mem fun j _ => le j (hk j))
    rw [Finset.sum_insert hj, add_comm (k j), ← add_assoc, inv i j hs.1 _ mem _ (hk j), ih hs.2]

/-- The Chernoff bound for numbers `U i ∈ [0, 1]` that depend on independent parts. -/
theorem pr_sum_le_half {g : ℝ} (hg : 0 ≤ g) (mem : ∀ i e, U i e ∈ Set.Icc (0 : ℝ) 1)
    (mean : ∀ i, ∀ e ∈ H, g ≤ (uniformOnSet (K i)).expectation fun k => U i (e + k)) :
    (uniformOnSet H).prob {e | ∑ i, U i e ≤ N * (g / 2)} ≤ exp (-(N * g / 8)) := by
  rw [uniformOnSet_eq_bind_pi le]
  refine PMF.pr_bind_le_of_forall fun e he => ?_
  replace he := mem_of_mem_support_uniformOnSet he
  have indep (k : Fin N → G) (hk : ∀ i, k i ∈ K i) (i) : U i (e + ∑ j, k j) = U i (e + k i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← add_assoc]
    exact apply_add_sum le inv hk (Finset.notMem_erase i _) (add_mem he (le i (hk i)))
  have means : N * g ≤ ∑ i, (uniformOnSet (K i)).expectation fun k => U i (e + k) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mean i e he
  refine le_trans ?_ (PMF.pr_pi_sum_le_half _ (fun _ _ => mem ..) (by positivity) means)
  rw [PMF.pr_map]
  refine PMF.pr_le_of_support fun k hk small => ?_
  simpa [indep k fun i => mem_of_mem_support_uniformOnSet (PMF.mem_support_pi.1 hk i), mul_div_assoc] using small

end

/-! ## Inhomogeneous SIS -/

variable {m q : ℕ} [NeZero q]

/-- The uniform distribution on the units modulo `q`. -/
@[expose] noncomputable def unitLaw (q : ℕ) [NeZero q] : PMF (ZMod q) := (uniformLaw (ZMod q)ˣ).map (↑)

theorem unitLaw_eq : unitLaw q = .uniformOnSet (Finset.univ.filter IsUnit) :=
  (PMF.map_uniform_of_injective Units.val_injective).trans (PMF.uniformOnSet_congr fun x => by simp [IsUnit])

section
variable {f : ℕ} (fq : f ∣ q)

omit [NeZero q] in
/-- The values `⟨w, z⟩` modulo `q` are the multiples of `gcd(z, q)`. -/
private theorem range_dotProduct {z : Fin m → ℤ} (hf : Int.gcd (Finset.univ.gcd z) q = f) (x : ZMod q) :
    (∃ w : Fin m → ZMod q, (w ⬝ᵥ fun t => (z t : ZMod q)) = x) ↔ ZMod.castHom fq (ZMod f) x = 0 := by
  subst hf
  have dvd (t) : (Int.gcd (Finset.univ.gcd z) q : ℤ) ∣ z t :=
    (Int.gcd_dvd_left (Finset.univ.gcd z) q).trans (Finset.gcd_dvd (Finset.mem_univ t))
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨w, rfl⟩
    simp [dotProduct, -ZMod.castHom_apply, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (dvd _)]
  · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    obtain ⟨c, rfl⟩ := h
    obtain ⟨g, hg⟩ := Finset.gcd_eq_sum_mul Finset.univ z
    refine ⟨fun t => (c * Int.gcdA (Finset.univ.gcd z) q * g t : ℤ), ?_⟩
    rw [Int.gcd_eq_gcd_ab]
    conv_rhs => enter [1, 1, 1, 1]; rw [hg]
    simp [dotProduct, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

/-- Each multiple of `f = gcd(z, q)` is attained with probability at least `f / q`. -/
private theorem le_pr_dotProduct {z : Fin m → ℤ} (hf : Int.gcd (Finset.univ.gcd z) q = f) {x : ZMod q}
    (hx : ZMod.castHom fq (ZMod f) x = 0) :
    f / (q : ℝ) ≤ (uniformLaw (Fin m → ZMod q)).prob {w | (w ⬝ᵥ fun t => (z t : ZMod q)) = x} := by
  have : NeZero f := ⟨fun e => NeZero.ne q (Nat.eq_zero_of_zero_dvd (e ▸ fq))⟩
  let S : (Fin m → ZMod q) →+ ZMod q := .mk' (· ⬝ᵥ fun t => (z t : ZMod q)) fun a b => add_dotProduct ..
  set K := (ZMod.castHom fq (ZMod f)).toAddMonoidHom.ker
  have range : AddSubgroup.map S ⊤ = K := AddSubgroup.ext fun x => by simpa [S, K] using range_dotProduct fq hf x
  have card : Nat.card K * f = q := by
    have index : K.index = f := by
      rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 (ZMod.castHom_surjective fq), AddSubgroup.card_top,
        Nat.card_zmod]
    rw [← index, K.card_mul_index, Nat.card_zmod]
  have hf : (0 : ℝ) < f := mod_cast NeZero.pos f
  calc (f / q : ℝ) = (Nat.card K : ℝ)⁻¹ := by
        rw [show (q : ℝ) = Nat.card K * f from mod_cast card.symm, div_mul_cancel_right₀ hf.ne']
    _ = (uniformOnSet K).prob {x} := by
        rw [PMF.pr_singleton, PMF.real_uniformOnSet_of_finite (Set.toFinite _) ⟨x, hx⟩]
        exact (Set.indicator_of_mem (show x ∈ (K : Set _) from hx) fun _ => (Nat.card K : ℝ)⁻¹).symm
    _ ≤ _ := by
        rw [← PMF.map_hom_uniformOnSet (range ▸ (AddSubgroup.coe_map ..).symm),
          PMF.uniformOnSet_of_forall AddSubgroup.mem_top, PMF.pr_map]
        exact le_rfl

/-- A uniform unit modulo `q` is the inverse of `k` modulo `f` with probability at least `1 / f`. -/
private theorem le_pr_unitLaw {k : ℤ} (cop : IsCoprime k f) :
    1 / (f : ℝ) ≤ (unitLaw q).prob {u | ZMod.castHom fq (ZMod f) (u * k) = 1} := by
  have : NeZero f := ⟨fun e => NeZero.ne q (Nat.eq_zero_of_zero_dvd (e ▸ fq))⟩
  let v : (ZMod f)ˣ := ((ZMod.coe_int_isUnit_iff_isCoprime _ _).2 cop.symm).unit
  have reduce : (uniformLaw (ZMod q)ˣ).map (ZMod.unitsMap fq) = uniformLaw (ZMod f)ˣ := by
    convert PMF.map_uniform_of_surjective (ZMod.unitsMap fq).toAdditive (ZMod.unitsMap_surjective fq) <;> rfl
  have card : Fintype.card (ZMod f)ˣ ≤ f := (Fintype.card_le_of_injective _ Units.val_injective).trans_eq (ZMod.card f)
  calc 1 / (f : ℝ) ≤ (Fintype.card (ZMod f)ˣ : ℝ)⁻¹ := by
        rw [one_div]
        gcongr
    _ = (uniformLaw (ZMod q)ˣ).prob (ZMod.unitsMap fq ⁻¹' {v⁻¹}) := by
        rw [← PMF.pr_map, reduce, PMF.pr_singleton, PMF.real_uniform]
    _ ≤ _ := by
        rw [unitLaw, PMF.pr_map]
        refine PMF.pr_mono _ fun u hu => ?_
        have inv : ZMod.castHom fq (ZMod f) u = (v⁻¹ : (ZMod f)ˣ) := congrArg Units.val hu
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_mul, inv, map_intCast]
        exact v.inv_mul

end

/-- If `gcd(z, q) = 1`, then `z_i` is coprime to the gcd of `q` and the other entries. -/
private theorem isCoprime_gcd_update {z : Fin m → ℤ} {q : ℕ} (hz : Int.gcd (Finset.univ.gcd z) q = 1) (i : Fin m) :
    IsCoprime (z i) (Int.gcd (Finset.univ.gcd (Function.update z i 0)) q) := by
  set f := Int.gcd (Finset.univ.gcd (Function.update z i 0)) q
  have dvd_entry (t) : (Int.gcd (z i) f : ℤ) ∣ z t := by
    obtain rfl | ne := eq_or_ne t i
    · exact Int.gcd_dvd_left ..
    · have other : (f : ℤ) ∣ Function.update z i 0 t := (Int.gcd_dvd_left ..).trans (Finset.gcd_dvd (Finset.mem_univ t))
      rw [Function.update_of_ne ne] at other
      exact (Int.gcd_dvd_right ..).trans other
  have dvd_q : (Int.gcd (z i) f : ℤ) ∣ q := (Int.gcd_dvd_right ..).trans (Int.gcd_dvd_right ..)
  rw [Int.isCoprime_iff_gcd_eq_one, ← Nat.dvd_one, ← hz]
  exact Int.dvd_gcd (Finset.dvd_gcd fun t _ => dvd_entry t) dvd_q

/-- Given `i₀ = i`, we have `⟨φ, z⟩ ≡ 1` with probability at least `(1/f) (f/q)`. -/
private theorem le_pr_inner_eq_one {z : Fin m → ℤ} (hz : Int.gcd (Finset.univ.gcd z) q = 1) (i : Fin m) :
    1 / (q : ℝ) ≤ (PMF.pi (Function.update (fun _ => uniformLaw (ZMod q)) i (unitLaw q))).prob
      {φ | (φ ⬝ᵥ fun t => (z t : ZMod q)) = 1} := by
  rw [PMF.pi_update, PMF.pi_uniform]
  have cop := isCoprime_gcd_update hz i
  set z' := Function.update z i 0
  set f := Int.gcd (Finset.univ.gcd z') q with hf
  have fq : f ∣ q := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right ..)
  have split (w : Fin m → ZMod q) (u) : (Function.update w i u ⬝ᵥ fun t => (z t : ZMod q)) =
      (w ⬝ᵥ fun t => (z' t : ZMod q)) + u * z i := by
    simp only [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [add_comm, Finset.sum_congr rfl (g := fun t => w t * z' t) fun t ht => by simp [z', Finset.ne_of_mem_erase ht]]
    simp [z']
  have f0 : (0 : ℝ) < f := by exact_mod_cast Nat.pos_of_dvd_of_pos fq (NeZero.pos q)
  calc 1 / (q : ℝ) = f / q * (1 / f) := by field_simp
    _ ≤ f / q * (unitLaw q).prob {u | ZMod.castHom fq (ZMod f) (u * z i) = 1} := by
        gcongr
        exact le_pr_unitLaw fq cop
    _ ≤ _ := PMF.mul_pr_le_pr_bind fun u _ hu => ?_
  have multiple : ZMod.castHom fq (ZMod f) (1 - u * z i) = 0 := by rw [map_sub, map_one, hu, sub_self]
  rw [PMF.pr_map]
  refine (le_pr_dotProduct fq hf.symm multiple).trans (PMF.pr_mono _ fun w hw => ?_)
  simpa [split, eq_sub_iff_add_eq] using hw

variable {n : ℕ} [NeZero m]

/-- The distribution of `(i₀, φ)`. -/
@[expose] noncomputable def pairLaw (m q : ℕ) [NeZero m] [NeZero q] : PMF (Fin m × (Fin m → ZMod q)) :=
  PMF.uniformOnSet (Finset.univ.filter fun x => IsUnit (x.2 x.1))

/-- A pair, a uniform instance and the answer. -/
@[expose] noncomputable def goodLaw (𝒪 : SisOrc n m q) :
    PMF ((Fin m × (Fin m → ZMod q)) × Matrix (Fin n) (Fin m) (ZMod q) × Option (Fin m → ℤ)) :=
  (pairLaw m q).bind fun x => (uniformLaw _).bind fun A => (𝒪 A).map fun o => (x, A, o)

theorem mem_support_pairLaw {x} : x ∈ (pairLaw m q).support ↔ IsUnit (x.2 x.1) := by
  rw [pairLaw, PMF.mem_support_uniformOnSet ⟨(0, 1), by simp⟩]
  simp

/-- Given `i₀`, the entries of `φ` are independent, `φ_i₀` is uniform among the units, the others are uniform. -/
theorem pairLaw_eq : pairLaw m q = (uniformLaw (Fin m)).bind fun i =>
    (PMF.pi (Function.update (fun _ => uniformLaw (ZMod q)) i (unitLaw q))).map (i, ·) := by
  have others (i : Fin m) (φ : Fin m → ZMod q) : ∏ t ∈ Finset.univ.erase i,
      Function.update (fun _ => uniformLaw (ZMod q)) i (unitLaw q) t (φ t) = (q : ℝ≥0∞)⁻¹ ^ (m - 1) := by
    rw [Finset.prod_congr rfl (g := fun _ => (q : ℝ≥0∞)⁻¹) fun t ht => by simp [Finset.ne_of_mem_erase ht]]
    simp
  rw [pairLaw, PMF.uniformOnSet_eq ⟨(0, 1), by simp⟩, eq_comm]
  refine PMF.eq_uniformOfFinset _ (c := (m : ℝ≥0∞)⁻¹ * (((Finset.univ.filter IsUnit : Finset (ZMod q)).card : ℝ≥0∞)⁻¹ *
    (q : ℝ≥0∞)⁻¹ ^ (m - 1)))
    (fun ⟨i, φ⟩ h => ?_) fun ⟨i, φ⟩ h => ?_
  all_goals
    rw [PMF.bind_map_prod_apply, PMF.pi_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), others,
      Function.update_self, unitLaw_eq, PMF.uniformOnSet_apply ⟨1, by simp⟩]
    simp_all

/-- The bound (11.1), given the answer `z`. -/
private theorem le_pr_hits {bsq : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod q)} {z} (sol : (SIS n m q √bsq).IsSolution A z)
    (cop : Int.gcd (Finset.univ.gcd z) q = 1) : 1 / ((m : ℝ) * q) ≤ (pairLaw m q).prob {x | Hits bsq x A z} := by
  have position : 1 / (m : ℝ) ≤ (uniformLaw (Fin m)).prob {i | z i ≠ 0} := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 sol.2.1
    exact le_trans (by simp [PMF.real_uniform]) (PMF.pr_mono _ (Set.singleton_subset_iff.2 hi))
  rw [pairLaw_eq]
  calc 1 / ((m : ℝ) * q) = 1 / q * (1 / m) := by field
    _ ≤ 1 / q * (uniformLaw (Fin m)).prob {i | z i ≠ 0} := by gcongr
    _ ≤ _ := PMF.mul_pr_le_pr_bind fun i _ hi => ?_
  rw [PMF.pr_map]
  exact (le_pr_inner_eq_one cop i).trans (PMF.pr_mono _ fun φ hφ => ⟨sol, hφ, hi⟩)

/-- The admitted vectors of Proposition 11.6. -/
@[expose]
def coprimeSet (m q bsq : ℕ) : Set (Fin m → ℤ) := {z | √(∑ j, z j ^ 2 : ℤ) ≤ √bsq ∧ Int.gcd (Finset.univ.gcd z) q = 1}

/-- PAPER. P02 (11.1): `x` is the pair `(i₀, φ)`, `A` the instance and `o` the answer (`goodLaw`). -/
theorem le_pr_goodLaw {n m q bsq : ℕ} [NeZero m] [NeZero q] {δ : ℝ} {𝒪 : SisOrc n m q}
    (h : δ ≤ 𝒪.success (SISIn n m q {z | √(∑ j, z j ^ 2 : ℤ) ≤ √bsq ∧ Int.gcd (Finset.univ.gcd z) q = 1})
      (uniformLaw _)) :
    δ / (m * q) ≤
      ((uniformOnSet (Finset.univ.filter fun x : Fin m × (Fin m → ZMod q) => IsUnit (x.2 x.1))).bind fun x =>
      (uniformLaw _).bind fun A => (𝒪 A).map fun o => (x, A, o)).prob {y | ∃ z ∈ y.2.2, Hits bsq y.1 y.2.1 z} := by
  change _ ≤ (goodLaw 𝒪).prob _
  have swap : goodLaw 𝒪 = ((uniformLaw _).bind fun A => (𝒪 A).map (⟨A, ·⟩ : _ → Σ _, Option (Fin m → ℤ))).bind fun y =>
      (pairLaw m q).map fun x => (x, y.1, y.2) := by
    simp only [goodLaw, PMF.bind_bind, ← PMF.bind_pure_comp, Function.comp_def, PMF.pure_bind]
    rw [PMF.bind_comm]
    exact congrArg _ (funext fun A => PMF.bind_comm ..)
  rw [swap, div_eq_mul_one_div, mul_comm]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (PMF.mul_pr_le_pr_bind fun y _ ⟨z, hz, sol⟩ => ?_)
  rw [PMF.pr_map]
  exact (le_pr_hits ⟨sol.1.1, sol.2⟩ sol.1.2).trans (PMF.pr_mono _ fun x hx => ⟨z, hz, hx⟩)

/-! ## The probability of a transcript depends only on the values that it reads -/

variable {Q Q' V S S' ι : Type}

/-- The probability of `s` depends only on the values of `E` on `rd s`. -/
@[expose] def Local (K : (Q → V) → PMF S) (rd : S → Set Q) : Prop := ∀ E E' s, (∀ x ∈ rd s, E x = E' x) → K E s = K E' s

variable {K : (Q → V) → PMF S} {rd : S → Set Q} {rd' : S' → Set Q}

theorem Local.const (μ : PMF S) (rd : S → Set Q) : Local (V := V) (fun _ => μ) rd := fun _ _ _ _ => rfl

theorem Local.bind {k : (Q → V) → S → PMF S'} (h : Local K rd) (hk : ∀ s, Local (k · s) rd')
    (mono : ∀ E s, ∀ s' ∈ (k E s).support, rd s ⊆ rd' s') : Local (fun E => (K E).bind (k E)) rd' := by
  intro E E' s' h'
  simp only [PMF.bind_apply]
  refine tsum_congr fun s => ?_
  rw [← hk s E E' s' h']
  by_cases e : k E s s' = 0
  · simp [e]
  · rw [h E E' s fun x hx => h' x (mono E s s' e hx)]

theorem Local.map {f : S → S'} (h : Local K rd) (mono : ∀ s, rd s ⊆ rd' (f s)) : Local (fun E => (K E).map f) rd' := by
  refine h.bind (k := fun _ s => .pure (f s)) (fun _ => .const _ _) fun _ s s' hs' => ?_
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hs'
  exact mono s

theorem Local.comp (h : Local K rd) (ψ : Q → Q') : Local (fun E : Q' → V => K (E ∘ ψ)) fun s => ψ '' rd s :=
  fun _ _ s agree => h _ _ s fun x hx => agree _ ⟨x, hx, rfl⟩

theorem Local.foldlM {κ : (Q → V) → S → ι → PMF S} (hκ : ∀ s x, Local (κ · s x) rd)
    (mono : ∀ E s x, ∀ s' ∈ (κ E s x).support, rd s ⊆ rd s') (l : List ι) (s : S) :
    Local (fun E => l.foldlM (κ E) s) rd := by
  induction l using List.reverseRecOn with
  | nil => exact .const _ _
  | append_singleton l x ih =>
    simp only [pmf]
    exact ih.bind (hκ · x) fun E s => mono E s x

theorem Local.eq (h : Local K rd) {E E'} (agree : ∀ s ∈ (K E).support, ∀ x ∈ rd s, E x = E' x) : K E' = K E := by
  have le (s) : K E s ≤ K E' s := by
    by_cases zero : K E s = 0
    exacts [by simp [zero], (h E E' s (agree s zero)).le]
  ext s
  by_contra ne
  simpa using ENNReal.tsum_lt_tsum (by simp) le ((le s).lt_of_ne' ne)

end QL.P02
