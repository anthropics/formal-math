/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Module.Ideals
public import QLStatement.P01.Text.Two.Sis
public import QL.P01.NTRU.Lattice
public import QL.P01.MLWE.Poly
import QL.P01.MLWE.Oracle
public import QL.P01.Zero.Trusted.Self
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.P01.NTRU.RankTwo
import QL.P01.MLWE.Lattice
import QL.NumberField.Cyclo.Canonical
import QL.Lattice.Euclid.Tensor
import QL.Poly.Tactic.Reuse.Keep
import QL.Lattice.Euclid.Flag.Basic

/-! # The algorithm of Theorem D (b) on NTRU lattices, on the trusted machine -/

public section

/-- The value `a` is computed once, before `t`. -/
private theorem QL.Long.Prompt.share {Γ : QL.Ctx} {α β : Γ.ι → Type} [∀ i, QL.Enc (α i)] [∀ i, QL.Enc (β i)]
    {a : ∀ i, α i} {t : ∀ i, QL.Alg QL.runSig (β i)} (ha : QL.Poly Γ a)
    (ht : QL.Poly (Γ.ext α fun i x => x = a i) (fun p => a p.1) → Prompt (Γ.ext α fun i x => x = a i) fun p => t p.1) :
    Prompt Γ t :=
  have given := (Ctx.Le.refl (Γ := Γ)).cut (P := fun i x => x = a i) ha fun _ => rfl
  have rest := (ht (Poly.var.congr fun p => p.2.2)).le given
  rest

namespace QL.NTRU

open Euclid MLWE Machine Module

variable {stop : ∀ x : FiltQuery, Alg runSig (trySig.Answer x)}

private theorem valid {a q : ℕ} (hq : q ≠ 0) (A : Matrix (Fin 1) (Fin 1) (NegacyclicMod (2 ^ a) q)) :
    (FiltQuery.mk (2 ^ a) _ (givenA (basisQ A) 1)).Valid ∧ (FiltQuery.mk (2 ^ a) _ (givenA (basisQ A) 1)).k = 2 :=
  have := NeZero.mk hq
  (realizes_givenA A one_ne_zero (by simp)).valid_two (isModLat_latA hq one_ne_zero A)

private theorem poly_lineRows {Γ : Ctx} {n : Γ.ι → ℕ} [∀ i, NeZero (n i)] {B W} (hn : PolyU Γ n) (hB : Poly Γ B)
    (hW : Poly Γ W) : Poly Γ fun i => lineRows (n := n i) (B i) (W i) :=
  have u {Γ : Ctx} : PolyU Γ fun _ => 1 := .const _
  .list_flatMap hW.hnfOf.ofFn_fun <|
    (Poly.pointOf hn.weaken u u hB.weaken .var).let_
      (f := fun _ y => [(y (.inl 0)).coefficients, (y (.inr 0)).coefficients])
      (by poly)

private theorem prompt_lineText (hf : Stops stop) {Γ : Ctx} {a q : Γ.ι → ℕ} {h : ∀ i, Fin (2 ^ a i) → ℤ}
    (hq : Poly Γ q) (hh : Poly Γ h) (q0 : ∀ i, q i ≠ 0) (hb : PBd Γ fun i => budget (2 ^ a i) 2) :
    Long.Prompt Γ fun i => (lineText (a i) (q i) (h i)).subst stop := by
  have u (k : ℕ) {Γ : Ctx} : PolyU Γ fun _ => k := .const _
  have hn : PolyU Γ fun i => 2 ^ a i := hh.enum_of_fun.un
  simp only [lineText, Alg.bind_eq, Alg.subst, Alg.subst_step]
  have hA := Poly.matOfRows (d := fun _ => 1) (m := fun _ => 1) hq (u 1) (u 1) (.fun_const (.fin (u (1 * 1))) hh)
  keep hB := Poly.basisQ hn hq (u 1) (u 1) hA
  refine .step_share (poly_givenA hn hq (u 1) (u 1) hA hB (.const 1)) fun hM =>
    .bind (fun _ _ => Laws.ans_on.1) (hf.prompt _ _
      (fun p => ⟨(valid (q0 p.1) _).1, one_le_two.trans_eq (valid (q0 p.1) _).2.symm⟩)
      (Poly.filtQuery_mk hn.toPoly.weaken hM) (hb.weaken.of_le fun p => by rw [(valid (q0 p.1) _).2, max_self])) ?_
  refine .step _ (Poly.var.option_map (.ite' ((PolyU.toPoly Poly.var.un_length).eq (.const 3))
    (.some (poly_lineRows ?_ hB.weaken⁺ (Poly.var.list_getD (.const 1) (.zbot (.pi_zero (.fin ?_) (.const 0))))))
    .none))
  all_goals poly

section
variable {a q : ℕ} {h : NegacyclicMod (2 ^ a) q} {f g u v : Negacyclic ℤ (2 ^ a)}

private theorem mem_cyc {y} : y ∈ cyc (zetaVec _ (2 ^ a)) (vec f g) ↔ ∃ c, vec (c * f) (c * g) = y := by
  simp only [vec_mul]
  refine ⟨fun hy => ?_, ?_⟩
  · have closed (x) (hx : x ∈ modLat 1 (.span _ {pair f g})) :
        zetaVec _ (2 ^ a) x ∈ modLat 1 (.span _ {pair f g}) := by
      obtain ⟨z, hz, rfl⟩ := hx
      exact ⟨_, Submodule.smul_mem _ (zeta ℤ _) hz, embedVec_zeta_smul 1 z⟩
    obtain ⟨z, hz, rfl⟩ := cyc_le closed ⟨_, Submodule.mem_span_singleton_self _, rfl⟩ hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact Negacyclic.smul_mem_of_zeta (L := (cyc _ (vec f g)).comap (embedVec 1))
      (fun z hz => by rw [Submodule.mem_comap, embedVec_zeta_smul]; exact apply_mem_cyc hz) c (mem_cyc_self _ (vec f g))

private theorem vec_inj {u' v'} : vec u v = vec u' v' ↔ u = u' ∧ v = v' :=
  ⟨fun e => have := embedVec_injective (fun _ => one_ne_zero) e; ⟨congrFun this (.inl 0), congrFun this (.inr 0)⟩,
    by rintro ⟨rfl, rfl⟩; rfl⟩

/-- The pairs of `B` as points. -/
private noncomputable def pts (B : Matrix (Fin (2 ^ a * 2)) (Fin (2 ^ a)) ℤ) (i : Fin (2 ^ a)) :=
  vec (ofCoefficients (rowPair B i).1) (ofCoefficients (rowPair B i).2)

private theorem nsmul_vec (m : ℕ) :
    m • vec u v = vec ((m : Negacyclic ℤ (2 ^ a)) * u) ((m : Negacyclic ℤ (2 ^ a)) * v) := by
  rw [vec_mul, Nat.cast_smul_eq_nsmul, map_nsmul, vec]

/-- The line that contains `(f, g)` consists of the `(u, v) ∈ M_h` with `u g = v f`. -/
theorem vec_mem_line (hq : q ≠ 0) (hm : pair f g ∈ ntru h) (h0 : pair f g ≠ 0) :
    vec u v ∈ line h f g ↔ pair u v ∈ ntru h ∧ u * g = v * f := by
  have hM := isModLat_lat hq h
  have mem {u v} : vec u v ∈ lat h ↔ pair u v ∈ ntru h := embedVec_mem_modLat fun _ => one_ne_zero
  rw [line, mem_lineOf hM.isLat (hM.isSubmod_cyc (mem.2 hm)).le, mem]
  simp only [mem_cyc, nsmul_vec, vec_inj]
  refine and_congr_right fun _ => ⟨fun ⟨m, pos, c, left, right⟩ => ?_, fun cross => ?_⟩
  · refine mul_left_cancel₀ (Nat.cast_ne_zero.2 pos.ne') ?_
    rw [← mul_assoc, ← mul_assoc, ← left, ← right]
    ring
  have multiple {x : Negacyclic ℤ (2 ^ a)} (hx : x ≠ 0) : ∃ m : ℕ, 0 < m ∧ ∃ c, c * x = m :=
    ⟨_, Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 (by simpa)),
      Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {x}))⟩
  by_cases hf : f = 0
  · have hg : g ≠ 0 := fun hg => h0 (funext (by rintro (i | i) <;> simp [pair, hf, hg]))
    obtain ⟨m, pos, c, divides⟩ := multiple hg
    exact ⟨m, pos, c * v, by linear_combination u * divides - c * cross, by linear_combination v * divides⟩
  · obtain ⟨m, pos, c, divides⟩ := multiple hf
    exact ⟨m, pos, c * u, by linear_combination u * divides, by linear_combination v * divides + c * cross⟩

/-- The element `x = g/f` of `K` and the line of the trapdoors determine each other. -/
theorem IsTrapdoor.line_iff_quotient {K : Type} [Field K] [Algebra (Negacyclic ℤ (2 ^ a)) K]
    [IsFractionRing (Negacyclic ℤ (2 ^ a)) K] (hq : q ≠ 0) {γ : ℝ} (ht : IsTrapdoor γ h f g) (hγ : √2 < γ) {x : K}
    (hx : x = algebraMap _ K g / algebraMap _ K f) :
    (∀ f' g', IsTrapdoor γ h f' g' → algebraMap _ K g' / algebraMap _ K f' = x) ∧
    (∀ u v, vec u v ∈ line h f g ↔ pair u v ∈ ntru h ∧ algebraMap _ K v = x * algebraMap _ K u) ∧
    ∀ u v, vec u v ∈ line h f g → pair u v ≠ 0 → algebraMap _ K v / algebraMap _ K u = x := by
  have inj := IsFractionRing.injective (Negacyclic ℤ (2 ^ a)) K
  have f_ne : algebraMap _ K f ≠ 0 := (map_ne_zero_iff _ inj).2 (ht.left_ne_zero hq hγ)
  have mem_iff (u v) : vec u v ∈ line h f g ↔ pair u v ∈ ntru h ∧ algebraMap _ K v = x * algebraMap _ K u := by
    rw [vec_mem_line hq ht.mem ht.ne_zero, hx, div_mul_eq_mul_div, eq_div_iff f_ne, ← map_mul, ← map_mul, inj.eq_iff,
      eq_comm, mul_comm g]
  have quotient (u v) (mem : vec u v ∈ line h f g) (ne : pair u v ≠ 0) : algebraMap _ K v / algebraMap _ K u = x := by
    have e := ((mem_iff u v).1 mem).2
    refine (div_eq_iff fun zero => ne ?_).2 e
    rw [zero, mul_zero] at e
    rw [(map_eq_zero_iff _ inj).1 zero, (map_eq_zero_iff _ inj).1 e]
    ext (i | i) <;> rfl
  refine ⟨fun f' g' ht' => quotient f' g' ?_ ht'.ne_zero, mem_iff, quotient⟩
  exact ht.line_eq hq ht' hγ ▸ ((eq_line_iff hq ht'.mem ht'.ne_zero).1 rfl).2

end

section
variable {a q : ℕ} {h : NegacyclicMod (2 ^ a) q} {W : Submodule ℤ (Fin ((1 + 1) * 2 ^ a) → ℤ)}

private theorem latPoint_eq (x) :
    latticePoint (vecsA 1 !![h]) x = vec (pointOf (basisQ !![h]) x (.inl 0)) (pointOf (basisQ !![h]) x (.inr 0)) := by
  rw [latPoint_vecsA, realize_intCast, vec]
  congr 1
  · congr 1
    funext i
    rcases i with i | i <;> rfl
  · funext i; rcases i with i | i <;> exact congrArg _ (congrArg _ (Subsingleton.elim ..))

private theorem length_lineRows (hr : finrank ℤ W = 2 ^ a) : (lineRows (basisQ !![h]) W).length = 2 ^ a * 2 := by
  have rows : (List.ofFn (hnfOf W)).length = 2 ^ a := List.length_ofFn.trans hr
  simp [lineRows, List.length_flatMap, rows]

private theorem span_lineRows (hr : finrank ℤ W = 2 ^ a) : Submodule.span ℤ (Set.range
    (pts (.of fun i => (lineRows (basisQ !![h]) W).getD i 0))) = latOf (vecsA 1 !![h]) W := by
  have row (i : Fin (2 ^ a)) (s : Fin 2) : (lineRows (basisQ !![h]) W).getD (finProdFinEquiv (i, s)) 0 =
      (pointOf (basisQ !![h]) (hnfOf W (i.cast hr.symm)) (![.inl 0, .inr 0] s)).coefficients := by
    rw [finProdFinEquiv_apply_val, Nat.add_comm, List.getD_eq_getElem?_getD, lineRows,
      getElem?_flatMap (k := 2) (by simp) s.isLt,
      show (List.ofFn (hnfOf W))[(i, s).1.1]? = some (hnfOf W (i.cast hr.symm)) from
        List.getElem?_ofFn.trans (dite_eq_left (i.isLt.trans_eq hr.symm))]
    fin_cases s <;> rfl
  rw [← latOf_basisOf_top, latOf_top, ← (finCongr hr.symm).surjective.range_comp]
  congr 2 with i : 1
  change vec (ofCoefficients (List.getD _ _ _)) (ofCoefficients (List.getD _ _ _)) = _
  rw [row, row, Negacyclic.ofCoefficients_coefficients, Negacyclic.ofCoefficients_coefficients]
  exact (latPoint_eq _).symm

end

section
variable {a q : ℕ} {h f g : Fin (2 ^ a) → ℤ} {B : Matrix (Fin (2 ^ a * 2)) (Fin (2 ^ a)) ℤ}

/-- PAPER. Definition 13.7: `InNTRU` is membership in `M_h`, in coefficients. -/
theorem inNTRU_iff :
    InNTRU q h f g ↔ pair (ofCoefficients f) (ofCoefficients g) ∈
      ntru (Negacyclic.reduceCoefficients q (ofCoefficients h)) := by
  simp only [InNTRU, Int.cast_natCast, ← Negacyclic.reduce_eq_reduce_iff, map_mul]
  rfl

private theorem pair_ne_zero : pair (ofCoefficients f) (ofCoefficients g) ≠ 0 ↔ (f, g) ≠ 0 :=
  not_congr (by simp [pair, funext_iff (f := Sum.elim _ _)])

private theorem exists_vec {h : NegacyclicMod (2 ^ a) q} {y} (hy : y ∈ lat h) :
    ∃ u v, vec (ofCoefficients u) (ofCoefficients v) = y := by
  obtain ⟨z, -, rfl⟩ := hy
  refine ⟨(z (.inl 0)).coefficients, (z (.inr 0)).coefficients, congrArg (embedVec 1) (funext ?_)⟩
  rintro (i | i) <;> obtain rfl := Subsingleton.elim i 0 <;> exact Negacyclic.ofCoefficients_coefficients _

private theorem inner_vec (f g f' g' : Fin (2 ^ a) → ℤ) :
    inner ℝ (vec (ofCoefficients f) (ofCoefficients g)) (vec (ofCoefficients f') (ofCoefficients g')) =
    ((f ⬝ᵥ f' + g ⬝ᵥ g' : ℤ) : ℝ) := by
  simp [vec, pair, PiLp.inner_apply, Fintype.sum_prod_type, dotProduct, mul_comm]

/-- PAPER. Corollary 13.8: the first case of `IsSecretKey.lt` is the condition of the corollary. -/
theorem prod_lt_iff {a q : ℕ} {f g : Fin (2 ^ a) → ℤ} :
    ∏ j, (‖valueAt f j‖ ^ 2 + ‖valueAt g j‖ ^ 2) < (q : ℝ) ^ 2 ^ a ↔
    ((Algebra.norm ℤ (ofCoefficients f * Negacyclic.conjugate (ofCoefficients f) +
      ofCoefficients g * Negacyclic.conjugate (ofCoefficients g)) : ℤ) : ℝ) ^
      (1 / (2 ^ a : ℕ) : ℝ) < q := by
  have val (f : Fin (2 ^ a) → ℤ) (j) : cycEmb ℤ j (ofCoefficients f) = valueAt f j := by
    simp [Negacyclic.eval_ofCoefficients, valueAt, cycRoot]
  have e : ((Algebra.norm ℤ (ofCoefficients f * Negacyclic.conjugate (ofCoefficients f) +
      ofCoefficients g * Negacyclic.conjugate (ofCoefficients g)) : ℤ) : ℝ) =
      ∏ j, (‖valueAt f j‖ ^ 2 + ‖valueAt g j‖ ^ 2) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast, ← eq_intCast (algebraMap ℤ ℂ), norm_eq_prod_cycEmb]
    simp [cycEmb_conj, val, Complex.mul_conj']
  rw [e, one_div, Real.rpow_inv_lt_iff_of_pos (by positivity) (by positivity) (by positivity), Real.rpow_natCast]

variable (hq : q ≠ 0) (h0 : (f, g) ≠ 0) (hm : InNTRU q h f g)
include hq h0 hm

private theorem isLine_line :
    IsLine (2 ^ a) (zetaVec _ _)
    (line (Negacyclic.reduceCoefficients q (ofCoefficients h)) (ofCoefficients f) (ofCoefficients g))
    (lat (Negacyclic.reduceCoefficients q (ofCoefficients h))) :=
  ((eq_line_iff hq (inNTRU_iff.1 hm) (pair_ne_zero.2 h0)).1 rfl).1

private theorem spansLine_iff : SpansLine q h f g B ↔
    Submodule.span ℤ (Set.range (pts B)) = line (Negacyclic.reduceCoefficients q (ofCoefficients h)) (ofCoefficients f)
    (ofCoefficients g) := by
  let φ : (Fin (2 ^ a) → ℤ) × (Fin (2 ^ a) → ℤ) →ₗ[ℤ] EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) × Fin (2 ^ a)) :=
    { toFun p := vec (ofCoefficients p.1) (ofCoefficients p.2)
      map_add' p p' := by ext ⟨i | i, j⟩ <;> simp [vec, pair]
      map_smul' c p := by ext ⟨i | i, j⟩ <;> simp [vec, pair] }
  have inj : Function.Injective φ := fun p p' e => Prod.ext
    (Negacyclic.ofCoefficients_bijective.1 (vec_inj.1 e).1) (Negacyclic.ofCoefficients_bijective.1 (vec_inj.1 e).2)
  have e : SpansLine q h f g B ↔ ∀ u v, φ (u, v) ∈ Submodule.span ℤ (Set.range (pts B)) ↔
      φ (u, v) ∈ line (Negacyclic.reduceCoefficients q (ofCoefficients h)) (ofCoefficients f) (ofCoefficients g) :=
        forall₂_congr fun u v => iff_congr
    (by rw [← Submodule.apply_mem_span_image_iff_mem_span inj, ← Set.range_comp]; rfl)
    ((and_congr_left' inNTRU_iff).trans (vec_mem_line hq (inNTRU_iff.1 hm) (pair_ne_zero.2 h0)).symm)
  refine e.trans ⟨fun H => le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_, fun e _ _ => by rw [e]⟩
  · rintro _ ⟨i, rfl⟩
    exact (H _ _).1 (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨u, v, rfl⟩ := exists_vec ((isLine_line hq h0 hm).le hy)
    exact (H u v).2 hy

/-- The determinant of the Gram matrix of the pairs is `nd(L)^(2n)`. -/
private theorem det_lt_iff (hB : SpansLine q h f g B) :
    (pairGram B).det < (q : ℤ) ^ 2 ^ a ↔
      normalizedDet (line (Negacyclic.reduceCoefficients q (ofCoefficients h)) (ofCoefficients f) (ofCoefficients g)) <
      √q := by
  have hL := isLine_line hq h0 hm
  have hc := (isModLat_lat hq _).isLat.mono hL.le
  have basis := isBasis_of_spannedLattice_eq hc ((spansLine_iff hq h0 hm).1 hB)
    (hL.rk_eq.trans (Fintype.card_fin _).symm)
  have e : (pairGram B).map (Int.cast : ℤ → ℝ) = Matrix.gram ℝ (pts B) := Matrix.ext fun i j => (inner_vec ..).symm
  rw [← Int.cast_lt (R := ℝ), Int.cast_det, e, ← basis.covol_sq, ← hc.nd_pow, hL.rk_eq, pow_right_comm,
    Real.lt_sqrt hc.nd_pos.le, Int.cast_pow, Int.cast_natCast,
    pow_lt_pow_iff_left₀ (sq_nonneg _) (by positivity) (by positivity)]

omit hq h0 hm in
/-- PAPER. Corollary 13.8: `SpansLine` says that the pairs generate the line `L` of `M_h` that contains `(f, g)`, and
then the second case of `IsSecretKey.lt` is `nd(L) < √q`. -/
theorem spansLine_spec {a q : ℕ} {h f g : Fin (2 ^ a) → ℤ} {B : Matrix (Fin (2 ^ a * 2)) (Fin (2 ^ a)) ℤ} (hq : q ≠ 0)
    (h0 : (f, g) ≠ 0) (hm : InNTRU q h f g) :
    let L := Submodule.span ℤ (Set.range fun i => vec (ofCoefficients (rowPair B i).1) (ofCoefficients (rowPair B i).2))
    (SpansLine q h f g B ↔ IsLine (2 ^ a) (zetaVec _ _) L (lat (Negacyclic.reduceCoefficients q (ofCoefficients h))) ∧
      vec (ofCoefficients f) (ofCoefficients g) ∈ L) ∧
        (SpansLine q h f g B → ((pairGram B).det < (q : ℤ) ^ 2 ^ a ↔ normalizedDet L < √q)) := by
  have spans := spansLine_iff (B := B) hq h0 hm
  refine ⟨spans.trans (eq_line_iff hq (inNTRU_iff.1 hm) (pair_ne_zero.2 h0)), fun hB => ?_⟩
  exact (det_lt_iff hq h0 hm hB).trans (by rw [← spans.1 hB]; rfl)

omit h0 hm in
/-- The line of a secret key is dense (proof of Corollary 13.8). -/
private theorem isDenseLine (hk : IsSecretKey q h f g) : IsDenseLine (2 ^ a) (zetaVec _ _)
    (line (Negacyclic.reduceCoefficients q (ofCoefficients h)) (ofCoefficients f) (ofCoefficients g))
    (lat (Negacyclic.reduceCoefficients q (ofCoefficients h))) := by
  have hm := inNTRU_iff.1 hk.mem
  have h0 := pair_ne_zero.2 hk.ne_zero
  obtain lt | ⟨_, hB, lt⟩ := hk.lt
  · exact isDenseLine_line hq hm h0 (prod_lt_iff.1 (by exact_mod_cast lt))
  · exact isDenseLine_of_nd_lt hq hm h0 ((det_lt_iff hq hk.ne_zero hk.mem hB).1 lt)

omit h0 hm in
/-- A dense line is the line of a secret key. -/
private theorem exists_isSecretKey (hL : IsDenseLine (2 ^ a) (zetaVec _ _) (Submodule.span ℤ (Set.range (pts B)))
    (lat (Negacyclic.reduceCoefficients q (ofCoefficients h)))) : ∃ f g, IsSecretKey q h f g := by
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1
    (((isModLat_lat hq _).isLat.mono hL.le).rk_eq_zero_iff.not.1 (hL.rk_eq.trans_ne (by positivity)))
  obtain ⟨f, g, rfl⟩ := exists_vec (hL.le hy)
  have h0 : pair (ofCoefficients f) (ofCoefficients g) ≠ 0 := fun e => y0 (by rw [vec, e, map_zero])
  have hm := (embedVec_mem_modLat fun _ => one_ne_zero).1 (hL.le hy)
  rw [pair_ne_zero] at h0
  rw [← inNTRU_iff] at hm
  obtain ⟨spans, det_lt⟩ := spansLine_spec (B := B) hq h0 hm
  have hB := spans.2 ⟨hL.toIsLine, hy⟩
  exact ⟨f, g, h0, hm, .inr ⟨B, hB, (det_lt hB).2 (nd_lat hq _ ▸ hL.nd_lt)⟩⟩

end

/-- Text after Corollary 13.8: `0 ≠ (f, g) ∈ M_h` with `‖(f, g)‖² < q` is a secret key. -/
theorem _root_.QL.IsSecretKey.of_normSq_lt {a : ℕ} {q : ℤ} {h f g : Fin (2 ^ a) → ℤ} (h0 : (f, g) ≠ 0)
    (hm : InNTRU q h f g) (lt : normSq f + normSq g < q) : IsSecretKey q h f g := by
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt (lt_of_le_of_lt (by positivity) lt))
  refine ⟨h0, hm, .inl (mod_cast prod_lt_iff.2 (norm_rpow_lt (pair_ne_zero.2 h0) (Real.lt_sqrt_of_sq_lt ?_)))⟩
  rw [← real_inner_self_eq_norm_sq, inner_vec]
  simp only [normSq, sq] at lt
  exact_mod_cast lt

/-- What is returned for the canonical filtration of `M_h`, by Corollary 13.6: the line of the secret keys, or «no
line» if `M_h` is semistable. -/
private theorem returned_spec {a q : ℕ} [NeZero q] {h : Fin (2 ^ a) → ℤ} {Y o}
    (hY : Y = filtrationOf (givenA (basisQ !![Negacyclic.reduceCoefficients q (ofCoefficients h)]) 1).G)
    (ho : o = if Y.length = 3 then
      some (lineRows (basisQ !![Negacyclic.reduceCoefficients q (ofCoefficients h)]) (Y.getD 1 ⊥)) else none) :
    (o ≠ none → ∃ f g, IsSecretKey q h f g) ∧
      ∀ f g, IsSecretKey q h f g → ∃ l ∈ o, l.length = 2 ^ a * 2 ∧ SpansLine q h f g (.of fun i => l.getD i 0) := by
  have hq := NeZero.ne q
  have hb := realizes_givenA (ωsq := 1) !![Negacyclic.reduceCoefficients q (ofCoefficients h)] one_ne_zero (by simp)
  rw [← lat_eq_latA] at hb
  have hM := isModLat_lat hq (Negacyclic.reduceCoefficients q (ofCoefficients h))
  obtain ⟨W, three, dense⟩ | ⟨two, lines⟩ := hb.isRankTwoChain hM
  · obtain rfl := hY.trans three
    have rank : finrank ℤ W = 2 ^ a := (hb.rk_latOf W).symm.trans dense.rk_eq
    refine ⟨fun _ => exists_isSecretKey hq ((span_lineRows rank).symm ▸ dense),
      fun f g key => ⟨_, ho, length_lineRows rank, ?_⟩⟩
    rw [spansLine_iff hq key.ne_zero key.mem]
    exact (span_lineRows rank).trans (hM.denseLine_unique (isDenseLine hq key) dense)
  · obtain rfl := hY.trans two
    exact ⟨absurd ho, fun f g key => absurd (lines _ (isDenseLine hq key).toIsLine) (isDenseLine hq key).nd_lt.not_ge⟩

theorem lineText_asks {a q : ℕ} (hq : 2 ≤ q) (h) : (lineText a q h).Asks tryAns fun y => y.Valid ∧ 1 ≤ y.k :=
  have ⟨query, rank⟩ := valid (a := a) (q := q) (by omega) (matOfRows (m := 1) (D := 1) q (.of fun _ => h))
  .step_bind (.step_bind (.bind (.ask ⟨query, one_le_two.trans_eq rank.symm⟩) fun _ _ => .step))

private theorem noError_lineText (hf : Stops stop) {a q : ℕ} (hq : 2 ≤ q) (h : Fin (2 ^ a) → ℤ) :
    NoError ((lineText a q h).subst stop) fun o => (o ≠ none → ∃ f g, IsSecretKey q h f g) ∧
      ∀ f g, IsSecretKey q h f g → ∃ l ∈ o, l.length = 2 ^ a * 2 ∧ SpansLine q h f g (.of fun i => l.getD i 0) := by
  have := NeZero.mk (n := q) (by omega)
  have matrix :
      matOfRows (m := 1) (D := 1) q (.of fun _ => h) = !![Negacyclic.reduceCoefficients q (ofCoefficients h)] := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  obtain ⟨query, rank⟩ := valid (NeZero.ne q) !![Negacyclic.reduceCoefficients q (ofCoefficients h)]
  have pos := one_le_two.trans_eq rank.symm
  simp only [lineText, Alg.bind_eq, Alg.subst, Alg.subst_step, matrix]
  refine ⟨.step_bind (.step_bind ((hf.sure _ query pos).bind fun o chain => .step ?_)), ?_⟩
  · obtain _ | Y := o
    · nofun
    · rintro _ ⟨⟩
      exact returned_spec (chain Y rfl) rfl
  · refine le_trans (Alg.prob_mono (t := stop _) fun o _ failed => ?_) (hf.fail _ query pos)
    simpa using failed

/-- An input `(n, q, h)` with `n = 2^a` and `q ≥ 2`. -/
structure Input : Type where
  (a q : ℕ)
  h : Fin (2 ^ a) → ℤ
  two_le : 2 ≤ q

/-- Corollary 13.8 and the remark after Theorem D, with the algorithm of Theorem D (b). -/
theorem exists_ntruLine (hf : Stops stop) : ∃ᵈ (s : Long.Source) (C : ℕ), NTRULine s.prog C ∧
    Long.RunsAll (fun x : Input => 2 ^ x.a) (fun _ => 2) (fun x => (2 ^ x.a, x.q, x.h))
      (fun x => (lineText x.a x.q x.h).subst stop) (fun x => enc (2 ^ x.a, 2)) s C := by
  have input : Poly (budgeted (fun x : Input => 2 ^ x.a) (fun _ => 2) fun x => enc (2 ^ x.a, x.q, x.h))
      fun x => (2 ^ x.a, x.q, x.h) := polyT_budgeted
  have degree := (Poly.given (x := fun x : Input => (2 ^ x.a, x.q, x.h))).fst
  obtain ⟨s, C, runs⟩ := (prompt_lineText hf input.snd.fst input.snd.snd
    (fun x : Input => (two_pos.trans_le x.two_le).ne') pbd_budgeted).carries (fun _ => Nat.one_le_two_pow)
    (fun _ => one_le_two) 1 degree (.const 2) (fun _ => le_rfl) (fun _ => (one_mul _).ge)
    (.of_enc (p := fun x : Input => (2 ^ x.a, 2)) id)
  refine ⟨s, C, ⟨?solves, ?dense, ?short⟩, runs C le_rfl⟩
  case solves =>
    exact fun a q κ h hq hκ => (runs C le_rfl).solvesWithin (i := ⟨a, q, h, hq⟩) hκ (noError_lineText hf hq h)
  case dense =>
    intro a q h f g B hq hk hB
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (zero_le_two.trans hq)
    exact (det_lt_iff (by omega) hk.ne_zero hk.mem hB).2
      ((isDenseLine (by omega) hk).nd_lt.trans_eq (nd_lat (by omega) _))
  case short => exact fun _ _ _ _ _ => .of_normSq_lt

end QL.NTRU
