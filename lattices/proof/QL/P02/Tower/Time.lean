/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Tower.Size
import QL.Num.Logs.Basic
import QL.Run.Texts.Search
import QL.Run.Texts.Euclid
import QL.LinAlg.Integer.Content
import QL.P02.CoinsTime.Sis
import QL.P02.Sis.Comb
import QL.Comb.List.Split

/-! # Paper 2, proof of Proposition 11.6: the running time of Algorithm 11.8 -/

public section

namespace QL.P02.Tw

open Matrix Common Alg Real

/-! ## The parameters of Table 11.1 -/

section
variable {n m q : ℕ} (T : Tw n m q)

/-- An integer that is at least `n m / (δ₁ ω)`. -/
@[expose] def upper : ℕ := n * m * (m * q * ⌈1 / T.δ⌉₊ * ⌈1 / T.ω⌉₊)

theorem R_eq (j : ℕ) : T.R j = T.ϑ ^ j * T.ϱ₀ ^ 2 + ∑ i ∈ Finset.range j, T.ϑ ^ i := by
  induction j with
  | zero => simp [R]
  | succ j ih =>
    rw [R, ih, Finset.sum_range_succ', mul_add, Finset.mul_sum]
    simp only [pow_succ']
    ring

private theorem iterate_R (j : ℕ) :
    (fun l => l ++ [1 + T.ϑ * l.getLastD 0])^[j] [(T.ϱ₀ : ℚ) ^ 2] = (List.range (j + 1)).map T.R := by
  induction j with
  | zero => simp [R]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [List.range_succ, R]

variable {T} (h : T.Valid)
include h

theorem Valid.below_upper : T.Below T.upper :=
  ⟨h, by logs [upper, δ₁, h.pos, h.ω_pos, h.two_le_n, h.two_le_m, h.two_le_q]⟩

/-- P02, proof of Proposition 11.6: an integer `i` is at least `C √(n lg n / ω)` if and only if
`2^(i² (q² - β²)) ≥ n^(C² n q²)`. -/
theorem Valid.ϱ₀_le_iff (i : ℕ) : T.ϱ₀ ≤ i ↔ n ^ (cRho ^ 2 * n * q ^ 2) ≤ 2 ^ (i ^ 2 * (q ^ 2 - T.bsq)) := by
  have ω_pos : (0 : ℝ) < T.ω := mod_cast h.ω_pos
  have two_le : (2 : ℝ) ≤ n := mod_cast h.two_le_n
  have sq_pos : (0 : ℝ) < q ^ 2 := by positivity [h.two_le_q]
  have ω_mul : (T.ω : ℝ) * q ^ 2 = (q ^ 2 - T.bsq : ℕ) := by
    rw [ω, Nat.cast_sub h.lt.le]
    push_cast
    rw [sub_mul, div_mul_cancel₀ _ sq_pos.ne', one_mul]
  calc T.ϱ₀ ≤ i ↔ (cRho * √(n * logb 2 n / T.ω)) ^ 2 ≤ (i : ℝ) ^ 2 := by
        rw [h.ϱ₀_eq, Nat.ceil_le, sq_le_sq₀ (by positivity) (by positivity)]
    _ ↔ cRho ^ 2 * (n * logb 2 n) * q ^ 2 ≤ (i : ℝ) ^ 2 * T.ω * q ^ 2 := by
        rw [mul_pow, sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀ ω_pos, mul_le_mul_iff_left₀ sq_pos]
    _ ↔ (cRho ^ 2 * n * q ^ 2 : ℕ) * logb 2 n ≤ (i ^ 2 * (q ^ 2 - T.bsq) : ℕ) := by
        rw [mul_assoc _ (T.ω : ℝ), ω_mul]
        push_cast
        exact iff_of_eq (congrArg₂ (· ≤ ·) (by ring) rfl)
    _ ↔ _ := by
        rw [← logb_pow, logb_le_iff_le_two_pow (by positivity)]
        norm_cast

private theorem Valid.isLeast_test :
    IsLeast {i | 1 ≤ i ∧ decide (n ^ (cRho ^ 2 * n * q ^ 2) ≤ 2 ^ (i ^ 2 * (q ^ 2 - T.bsq)))} T.ϱ₀ :=
  ⟨⟨h.one_le_ϱ₀, decide_eq_true ((h.ϱ₀_le_iff _).1 le_rfl)⟩, fun _ hi => (h.ϱ₀_le_iff _).2 (of_decide_eq_true hi.2)⟩

private theorem Valid.out_find : T.find.Out ⊤ T.ϱ₀ := out_search h.isLeast_test

end

variable {Γ : Ctx} {n m q : Γ.ι → ℕ} {T : ∀ i, Tw (n i) (m i) (q i)} {bd j k β τ : Γ.ι → ℕ}

private theorem course_listUnits (hq : PolyU Γ q) :
    Course Γ (fun _ => ⊤) ⊤ 0 (fun i => listUnits (q i)) (fun i => units (q i)) fun _ => 0 := by
  have test (u q : ℕ) : gcdCoef ![(u : ℤ), q] 0 * u + gcdCoef ![(u : ℤ), q] 1 * q = 1 ↔ u.gcd q = 1 := by
    have bezout := gcdCoef_dotProduct ![(u : ℤ), q]
    simp only [vec2_dotProduct, cons_val_zero, cons_val_one] at bezout
    simp [bezout, content_eq_foldr]
  have numbers : Poly Γ fun i => List.range (q i) := by poly
  refine .resize ?_ (.sublist numbers) fun _ => List.filter_sublist
  refine (Course.mapA₀ (v := fun i u => if u.gcd (q i) = 1 then [u] else []) numbers ?_).first fun lists => ?_
  · refine (course_euclid (by poly)).first fun c => .congr (.pure (by poly)) fun p => ?_
    simp only [test]
  · refine (Course.step lists.list_flatten).congr fun p => ?_
    rw [units]
    induction List.range (q p.1) <;> simp_all [List.filter_cons, apply_ite]

private theorem out_listUnits (q : ℕ) : (listUnits q).Out ⊤ (units q) :=
  ((course_listUnits (Poly.given (x := UnaryNumber.mk))).yields q).out

/-- The computation of the parameters makes no random choice. -/
theorem Valid.prob_prepared {n m q : ℕ} {T : Tw n m q} (h : T.Valid) {S : Interface} {α : Type} {L : Laws S}
    (t : ∀ T : Tw n m q, ℚ → (Fin T.mb → ℚ) → ℚ → ℕ → List ℕ → Alg S α) (P : α → Prop) :
    (T.prepared t).prob L P = (t T T.hsq T.width T.rs T.steps (units q)).prob L P :=
  (h.out_find.computed.prob_bind ..).trans ((out_listUnits q).computed.prob_bind (t T T.hsq T.width T.rs T.steps) P)

/-- The numbers are given, and `n`, `1/δ₁` and `1/ω` are polynomially bounded. -/
structure Given (Γ : Ctx) {n m q : Γ.ι → ℕ} (T : ∀ i, Tw (n i) (m i) (q i)) : Prop where
  valid : ∀ i, (T i).Valid
  n : PolyU Γ n
  m : PolyU Γ m
  q : PolyU Γ q
  bsq : Poly Γ fun i => (T i).bsq
  δ : Poly Γ fun i => (T i).δ
  inv_δ : PBd Γ fun i => ⌈1 / (T i).δ⌉₊
  inv_ω : PBd Γ fun i => ⌈1 / (T i).ω⌉₊

namespace Given

/-- The least number with a decidable property, if it is polynomially bounded. -/
private theorem polyU_of_isLeast {f : Γ.ι → ℕ} {P : Γ.ι → ℕ → Prop} (least : ∀ i, IsLeast {j | P i j} (f i))
    (bd : PBd Γ f) (test : Poly (Γ.all fun _ => UnaryNumber) fun p => P p.1 p.2.1.n) : PolyU Γ f :=
  (Poly.un_sInf (T := P) (fun i => ⟨_, (least i).1⟩) (bd.of_le fun i => (least i).csInf_eq.le) (by poly)).congr
    fun i => congrArg UnaryNumber.mk (least i).csInf_eq

variable (h : Given Γ T)
include h

local_rules [le] Given

/-- A number that is at most a power of `upper` is polynomially bounded. -/
theorem bd_of_below {f : Γ.ι → ℕ} (k : ℕ) (le : ∀ i {x : ℝ}, (T i).Below x → f i ≤ x ^ k) : PBd Γ f :=
  have upper : PBd Γ fun i => (T i).upper := by poly [Tw.upper]
  (upper.pow k).of_le fun i => mod_cast le i (h.valid i).below_upper

derive_poly ω δ₁

theorem ϑ : Poly Γ fun i => (T i).ϑ := by poly [Tw.ϑ]

theorem g : Poly Γ fun i => (T i).g := by poly [Tw.g]

private theorem bd_ϱ₀ : PBd Γ fun i => (T i).ϱ₀ := h.bd_of_below 2 fun _ _ => Below.ϱ₀_le

private theorem course_find : Course Γ (fun _ => ⊤) ⊤ 0 (fun i => (T i).find) (fun i => (T i).ϱ₀) fun _ => 0 :=
  course_search (.const 1) h.bd_ϱ₀ (fun i => (h.valid i).isLeast_test) fun _ => by poly

theorem ϱ₀ : PolyU Γ fun i => (T i).ϱ₀ := .of_bd h.course_find.toPoly h.bd_ϱ₀

/-! Each row of the table is computed from the rows that its definition names. -/

section
variable (ϱ₀ : PolyU Γ fun i => (T i).ϱ₀) (ϑ : Poly Γ fun i => (T i).ϑ) (g : Poly Γ fun i => (T i).g)
  (d : PolyU Γ fun i => (T i).d) (js : PolyU Γ fun i => (T i).js) (a₀ : PolyU Γ fun i => (T i).a₀)
  (a : PolyU Γ fun i => (T i).a) (μ : PolyU Γ fun i => (T i).μ) (p : PolyU Γ fun i => (T i).p)
  (p' : PolyU Γ fun i => (T i).p') (p'' : PolyU Γ fun i => (T i).p'')

include ϑ in
private theorem row_hsq : Poly Γ fun i => (T i).hsq := by poly [Tw.hsq]

include ϱ₀ in
private theorem row_d : PolyU Γ fun i => (T i).d := by poly [Tw.d]

include ϱ₀ ϑ in
private theorem row_js : PolyU Γ fun i => (T i).js :=
  polyU_of_isLeast (fun i => (h.valid i).isLeast_js) (h.bd_of_below 4 fun _ _ => Below.js_le) (by poly)

include d in
private theorem row_a₀ : PolyU Γ fun i => (T i).a₀ :=
  .of_bd (by poly [Tw.a₀]) (h.bd_of_below 4 fun _ _ => Below.a₀_le)

omit h in
include d a₀ in
private theorem row_a : PolyU Γ fun i => (T i).a := by poly [Tw.a]

include g js in
private theorem row_μ : PolyU Γ fun i => (T i).μ := .of_bd (by poly [Tw.μ]) (h.bd_of_below 8 fun _ _ => Below.μ_le)

include a μ in
private theorem row_p : PolyU Γ fun i => (T i).p := by poly [Tw.p]

include g p in
private theorem row_p' : PolyU Γ fun i => (T i).p' := .of_bd (by poly [Tw.p']) (h.bd_of_below 18 fun _ _ => Below.p'_le)

include g in
private theorem row_p'' : PolyU Γ fun i => (T i).p'' :=
  .of_bd (by poly [Tw.p'']) (h.bd_of_below 3 fun _ _ => Below.p''_le)

omit h in
include js p p' p'' in
private theorem row_mb : PolyU Γ fun i => (T i).mb := by poly [Tw.mb]

omit h in
include ϱ₀ ϑ js in
/-- The list is formed by the recursion; the closed form bounds its size. -/
private theorem row_R : Poly Γ fun i => (List.range ((T i).js + 1)).map (T i).R := by
  have size : Poly Γ fun i => (List.range ((T i).js + 1)).map (T i).R := by
    refine Poly.list_map (by poly) ?_
    have index : PolyU (Γ.ext _ fun i j => j ∈ List.range ((T i).js + 1)) (·.2.1) :=
      .of_le .var js.un_succ.weaken fun x => (List.mem_range.1 x.2.2).le
    poly [R_eq]
  refine (Poly.iterate (f := fun i l => l ++ [1 + (T i).ϑ * l.getLastD 0]) (s := fun i => [((T i).ϱ₀ : ℚ) ^ 2]) js
    (by poly) (by poly) ((Small.sublist size).mono ?_)).congr fun i => iterate_R ..
  rintro i _ ⟨j, le, rfl⟩
  rw [iterate_R]
  exact (List.range_sublist.2 (Nat.succ_le_succ le)).map _

omit h in
include d js in
private theorem row_E : Poly Γ fun i => (List.range ((T i).js + 2)).map (T i).E := by poly [Tw.E]

end

/-- Each row is computed once. -/
theorem table (ϱ₀ : PolyU Γ fun i => (T i).ϱ₀) : Poly Γ fun i => (T i).table := by
  refine h.ϑ.share ?_
  keep ϑ
  refine h.g.share ?_
  keep g
  refine (h.row_d ϱ₀).share ?_
  keep d
  refine (h.row_js ϱ₀ ϑ).share ?_
  keep js
  refine (h.row_a₀ d).share ?_
  keep a₀
  refine (row_a d a₀).share ?_
  keep a
  refine (h.row_μ g js).share ?_
  keep μ
  refine (h.row_p a μ).share ?_
  keep p
  refine (h.row_p' g p).share ?_
  keep p'
  refine (h.row_p'' g).share ?_
  keep p''
  poly [Tw.table, h.row_hsq ϑ, row_R ϱ₀ ϑ js, row_E d js, row_mb js p p' p'']

end Given

/-- The numbers of Table 11.1 are at hand. -/
structure Table (Γ : Ctx) {n m q : Γ.ι → ℕ} (T : ∀ i, Tw (n i) (m i) (q i)) : Prop where
  valid : ∀ i, (T i).Valid
  n : PolyU Γ n
  m : PolyU Γ m
  q : PolyU Γ q
  bsq : Poly Γ fun i => (T i).bsq
  ϑ : Poly Γ fun i => (T i).ϑ
  hsq : Poly Γ fun i => (T i).hsq
  ϱ₀ : PolyU Γ fun i => (T i).ϱ₀
  d : PolyU Γ fun i => (T i).d
  js : PolyU Γ fun i => (T i).js
  a₀ : PolyU Γ fun i => (T i).a₀
  a : PolyU Γ fun i => (T i).a
  μ : PolyU Γ fun i => (T i).μ
  p : PolyU Γ fun i => (T i).p
  p' : PolyU Γ fun i => (T i).p'
  mb : PolyU Γ fun i => (T i).mb
  listR : Poly Γ fun i => (List.range ((T i).js + 1)).map (T i).R
  listE : Poly Γ fun i => (List.range ((T i).js + 2)).map (T i).E

/-- The numbers are read from the record, each with its own bound. -/
theorem Given.read (h : Given Γ T) (table : Poly Γ fun i => (T i).table) : Table Γ T := by
  have d := h.row_d h.ϱ₀
  have js := h.row_js h.ϱ₀ h.ϑ
  have a₀ := h.row_a₀ d
  have μ := h.row_μ h.g js
  have p := h.row_p (row_a d a₀) μ
  have p' := h.row_p' h.g p
  exact {
    valid := h.valid, n := h.n, m := h.m, q := h.q, bsq := h.bsq
    ϑ := table.fst.fst.resize h.ϑ.leafCount
    hsq := table.fst.snd.fst.resize (h.row_hsq h.ϑ).leafCount
    ϱ₀ := table.snd.fst.fst.resize (Poly.leafCount h.ϱ₀)
    d := table.snd.fst.snd.fst.resize (Poly.leafCount d)
    js := table.snd.fst.snd.snd.resize (Poly.leafCount js)
    a₀ := table.snd.snd.fst.fst.resize (Poly.leafCount a₀)
    a := table.snd.snd.fst.snd.fst.resize (Poly.leafCount (row_a d a₀))
    μ := table.snd.snd.fst.snd.snd.resize (Poly.leafCount μ)
    listR := table.snd.snd.snd.fst.fst.resize (row_R h.ϱ₀ h.ϑ js).leafCount
    listE := table.snd.snd.snd.fst.snd.resize (row_E d js).leafCount
    p := table.snd.snd.snd.snd.fst.resize (Poly.leafCount p)
    p' := table.snd.snd.snd.snd.snd.fst.resize (Poly.leafCount p')
    mb := table.snd.snd.snd.snd.snd.snd.snd.resize (Poly.leafCount (row_mb js p p' (h.row_p'' h.g))) }

namespace Table

variable (h : Table Γ T)
include h

local_rules [le] Table

theorem R (hj : Poly Γ j) (le : ∀ i, j i ≤ (T i).js) : Poly Γ fun i => (T i).R (j i) :=
  (h.listR.list_getD hj (.const 0)).congr fun i => by simp [Nat.lt_succ_of_le (le i)]

@[poly] theorem E (hj : Poly Γ j) : PolyU Γ fun i => (T i).E (j i) := by
  have read : Poly Γ fun i => (T i).E (j i) := (h.listE.list_getD hj (.const 0)).congr fun i => by
    obtain lt | ge := lt_or_ge (j i) ((T i).js + 2)
    · simp [lt]
    · simp [ge, Tw.E, show (T i).js + 1 - j i = 0 by omega]
  exact .of_bd read ((h.d.bd.mul h.js.un_succ.bd).of_le fun _ => Nat.mul_le_mul_left _ (Nat.sub_le ..))

@[poly] theorem level {l : Γ.ι → ℕ} (hl : Poly Γ l) : PolyU Γ fun i => (T i).level (l i) :=
  .of_le (by poly [Tw.level]) h.js.un_succ fun _ => level_le _

derive_poly indices

@[poly] theorem target (hj : Poly Γ j) : PolyU Γ fun i => (T i).target (j i) :=
  .of_le (by poly [Tw.target]) h.p.un_succ fun _ => by
    unfold Tw.target
    split_ifs <;> omega

theorem poly_modulus : Poly Γ fun i => (T i).modulus := by poly [modulus]

theorem poly_width : Poly Γ fun i => (T i).width := .lam (.fin h.mb) (by poly [Tw.width])

theorem poly_rs : Poly Γ fun i => (T i).rs := by poly [Tw.rs]

theorem poly_steps : Poly Γ fun i => (T i).steps := by poly [Tw.steps]

end Table

/-- The numbers of Table 11.1, the pairs `(q_l, r_l)` and the list of the units are at hand. -/
structure Kept (Γ : Ctx) {n₀ m₀ q₀ : Γ.ι → ℕ} (T : ∀ i, Tw (n₀ i) (m₀ i) (q₀ i)) : Prop extends Table Γ T where
  modulus : Poly Γ fun i => (T i).modulus
  width : Poly Γ fun i => (T i).width
  rs : Poly Γ fun i => (T i).rs
  steps : Poly Γ fun i => (T i).steps
  units : Poly Γ fun i => units (q₀ i)

/-- The step «Computation of the parameters»: what follows reads them from their records. -/
theorem Given.prepared (h : Given Γ T) {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {γ : Γ.ι → Type} [∀ i, Enc (γ i)]
    {t : ∀ i (T : Tw (n i) (m i) (q i)), ℚ → (Fin T.mb → ℚ) → ℚ → ℕ → List ℕ → Alg (S i) (γ i)}
    (ht : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι}, Δ.Le Γ φ → Kept Δ (T <| φ ·) → Brisk Δ (ans <| φ ·) fun j =>
      t (φ j) (T (φ j)) (T (φ j)).hsq (T (φ j)).width (T (φ j)).rs (T (φ j)).steps (units (q (φ j)))) :
    Brisk Γ ans fun i => (T i).prepared (t i) := by
  refine h.course_find.brisk.compute.bind_share (fun i => (h.valid i).out_find.computed.sure _) fun found => ?_
  have h' := h.le (Ctx.Le.refl.ext (P := fun i x => x = (T i).ϱ₀))
  refine .step_share (h'.table (.of_bd found h'.bd_ϱ₀)) fun table => ?_
  have numbers := (h'.le Ctx.Le.refl.ext).read table
  refine .step_share (numbers.poly_modulus.mk (numbers.poly_width.mk (numbers.poly_rs.mk numbers.poly_steps)))
    fun pairs => (course_listUnits h.q.weaken⁺).brisk.compute.bind_share (fun _ => (out_listUnits _).computed.sure _)
      fun list => ht Ctx.Le.refl.ext⁺ ?_
  exact ⟨numbers.le Ctx.Le.refl.ext⁺, (pairs.fst.resize numbers.poly_modulus.leafCount.weaken).weaken,
    (pairs.snd.fst.resize numbers.poly_width.leafCount.weaken).weaken,
    (pairs.snd.snd.fst.resize numbers.poly_rs.leafCount.weaken).weaken,
    (pairs.snd.snd.snd.resize numbers.poly_steps.leafCount.weaken).weaken, list⟩

namespace Kept

variable (h : Kept Γ T)
include h

local_rules [le] Kept

/-! ## The states have polynomial size -/

theorem small_fits : Small Γ (fun i => (T i).ZV) fun i => (T i).Fits :=
  .pi (.fin h.mb) (.int_abs_le (by poly [cap]))

theorem small_listOk : Small Γ (fun i => List (T i).ZV) fun i => (T i).ListOk :=
  (h.small_fits.list h.p.bd).mono fun _ _ ok => ⟨ok.length, ok.fits⟩

/-! ## The functions on vectors -/

variable {x : ∀ i, Fin (m i) × (Fin (m i) → ZMod (q i))} {y : ∀ i, Fin (m i) → (T i).ZV} {v w : ∀ i, (T i).ZV}
  {Q : ∀ i, List (T i).ZV} {l : ∀ i, Fin (T i).mb}

derive_poly coef

@[poly] theorem d_sub (hτ : Poly Γ τ) : PolyU Γ fun i => (T i).d - τ i := .of_le (by poly) h.d fun _ => Nat.sub_le ..

@[poly] theorem shrink (hk : PolyU Γ k) (hv : Poly Γ v) : Poly Γ fun i => (T i).shrink (k i) (v i) := by
  poly [Tw.shrink]

derive_poly gain normHat start kept

@[poly] theorem tupleAt (hQ : Poly Γ Q) (hβ : Poly Γ β) (hk : Poly Γ k) :
    Poly Γ fun i => (T i).tupleAt (Q i) (β i) (k i) := by poly [Tw.tupleAt]

@[poly] theorem positions (hτ : Poly Γ τ) : Poly Γ fun i => (T i).positions (τ i) := by
  have count : PolyU Γ fun i => if τ i < (T i).d then (T i).a₀ else 1 :=
    .of_le (by poly) h.a₀.un_succ fun _ => by split_ifs <;> omega
  poly [Tw.positions]

variable [∀ i, NeZero (q i)] {a : ∀ i, Input (n i) (T i).modulus}

omit [∀ i, NeZero (q i)] in
@[poly] theorem read (ha : Poly Γ a) (hv : Poly Γ v) : Poly Γ fun i => (a i).read (q i) (v i) := by
  refine hv.share ?_
  keep hv
  poly [Input.read, readRat, Input.eval, h.modulus]

omit [∀ i, NeZero (q i)] in
/-- Each element of the instance is formed once. -/
private theorem query {ς : ∀ i, Fin (m i) → Bool} (ha : Poly Γ a) (hτ : Poly Γ τ) (hw : Poly Γ w) (hy : Poly Γ y)
    (hς : Poly Γ ς) (hx : Poly Γ x) : Poly Γ fun i => (T i).queryOf (a i) (τ i) (w i) (y i) (ς i) (x i) := by
  have elements : Poly Γ fun i => of fun t => (a i).read (q i) ((T i).coef (τ i) (ς i) (x i).1 t • y i t +
      (((x i).2 t).val * q i ^ ((T i).d - τ i) : ℤ) • w i) := by poly
  exact elements.let_ (f := fun _ M => Mᵀ) (.transpose (.fin h.n.weaken) .var)

variable [∀ i, NeZero (m i)]

derive_poly Hits [poly_sisSol h.q.toPoly h.bsq hA hz] given (bsq := T.bsq)

/-! ## The steps of the algorithm -/

omit [∀ i, NeZero (q i)] [∀ i, NeZero (m i)] in
theorem signText : Brisk Γ (fun i => idealAns (n i) fun _ => bd i) fun i => Tw.signText (n i) (m i) (q i) :=
  .bind (.tab (.fin h.m) (timed_pick (.const _) fun _ => one_le_two)) (.step _ (by poly))

theorem pairText :
    Brisk Γ (fun i => idealAns (n i) fun _ => bd i) fun i => Tw.pairText (n i) (m i) (q i) (Tw.units (q i)) := by
  refine .bind (by poly) ?_
  poly [entryText, one_le_range]

variable (hbd : PBd Γ bd) (ha : Poly Γ a)
include hbd ha

theorem iteration (hτ : Poly Γ τ) (hw : Poly Γ w) (hy : Poly Γ y) :
    Brisk Γ (fun i => idealAns (n i) fun _ => bd i) fun i =>
      (T i).iteration (Tw.units (q i)) (a i) (τ i) (w i) (y i) := by
  classical
  refine .bind h.signText (.bind (h.le Ctx.Le.refl.ext).pairText (.bind (.step _ ?_)
    (.bind (timed_consult .var (by poly)) (.step _ (.option_map (.option_filter .var ?_) ?_)))))
  all_goals poly [query]

theorem stageText (hQ : Poly Γ Q) (hβ : Poly Γ β) (hτ : Poly Γ τ) (hw : Poly Γ w) :
    Brisk Γ (fun i => idealAns (n i) fun _ => bd i) fun i =>
      (T i).stageText (Tw.units (q i)) (a i) (Q i) (β i) (τ i) (w i) := by
  refine .bind (.forEachUntil (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
    .unit (by poly) (by poly) (.bind (.bind (.step _ (by poly)) ?_) (.pure (by poly)))) (.pure (by poly))
  poly [iteration]

section
variable {P : ∀ i, List (T i).Led} (hP : Poly Γ fun i => (T i).vectors (P i)) (ready : ∀ i, (T i).Ready (j i) (P i))
  (hj : PolyU Γ j)
include hP ready hj

theorem attempt (hl : Poly Γ l) (level : ∀ i, (T i).level (l i) = j i + 1) :
    Brisk Γ (fun i => idealAns (n i) fun _ => bd i) fun i =>
      (T i).attempt (Tw.units (q i)) (a i) ((T i).vectors (P i)) (j i + 1) (l i) := by
  have bound : Poly Γ fun i => (T i).R (j i + 1 - 1) := h.R hj.toPoly fun i => (ready i).le
  have first : Poly Γ fun i => (T i).start (j i + 1) (l i) := by poly
  refine Feas.share first ?_
  keep first
  refine .bind (timed_pick h.μ.toPoly fun i => (h.valid i).μ_pos) (.step_bind .var (.bind (.forEachUntil
    (fun p u => (T p.1).Holds (a p.1) (P p.1) p.2.1 (j p.1 + 1) (l p.1) u.length) (fun _ => holds_zero) ?_
    (h.small_fits.weaken.mono ?_) (by poly) (by poly) (.step_bind (by poly) (.bind ?_ (.pure (by poly)))))
    (.step _ (.option_filter (by poly) (by poly)))))
  · rintro p u τ v w w' e holds ⟨-, -, _ | _, o, ⟨⟩⟩
    exact sure_stageText (h.valid _) e holds _ o _ rfl
  · exact fun p w ⟨_, _, _, holds⟩ => holds.fits (ready _) (p.2.2 (h.valid _).μ_pos) (level _)
  · poly [stageText]

private theorem lists : Brisk Γ (fun i => idealAns (n i) fun _ => bd i) fun i =>
    (T i).levelText (Tw.units (q i)) (a i) ((T i).vectors (P i)) (j i + 1) := by
  refine .bind (.forEachUntil
    (fun i L Q => (T i).Lists (a i) (P i) (j i + 1) [] L Q ∧ Q.length < (T i).target (j i + 1))
    (fun i => ⟨⟨_, .nil, rfl⟩, (h.valid i).target_pos⟩) ?_ (h.small_listOk.mono ?_) (by poly) (by poly)
    (.step_bind (by poly) (.bind ?_ (.pure (by poly))))) (.pure (by poly))
  · rintro i u l v Q Q' - ⟨lists, needed⟩ ⟨-, -, o, ho, e⟩
    have next := lists.of_out (h.valid i) needed ho
    change Sum.inl Q' = ite .. at e
    split_ifs at e with full
    cases e
    exact ⟨next, next.lt_target full⟩
  · exact fun i Q ⟨u, v, split, lists, _⟩ => lists.listOk (ready i) fun _ hl => mem_indices.1 (by simp [split, hl])
  · refine (h.le Ctx.Le.refl.ext).attempt (by poly) (by poly) hP.weaken (fun _ => ready _) hj.weaken (by poly) ?_
    exact fun ⟨_, _, _, _, split, _⟩ => mem_indices.1 (by simp [split])

end

theorem levelText (hk : Poly Γ k) (hQ : Poly Γ Q)
    (ok : ∀ i, ∃ j ≤ (T i).js, k i = 1 + j ∧ (T i).Completes (a i) j (Q i)) :
    Brisk Γ (fun i => idealAns (n i) fun _ => bd i) fun i => (T i).levelText (Tw.units (q i)) (a i) (Q i) (k i) := by
  choose j le level S run complete list using ok
  have previous : PolyU Γ j := .of_le ((hk.nat_sub (.const 1)).congr fun i => by simp [level i]) h.js le
  obtain rfl : Q = _ := funext list
  simp only [level, add_comm 1]
  exact h.lists hbd ha hQ (fun i => (run i).ready (h.valid i) (complete i) (le i)) previous

omit ha in
theorem text : Brisk (Γ.all fun i => Input (n i) (T i).modulus) (fun x => idealAns (n x.1) fun _ => bd x.1)
    fun x => (T x.1).text (Tw.units (q x.1)) x.2.1 := by
  refine .step_share (by poly) fun first => (.bind (.forEachUntil (fun x u => (T x.1.1).Completes x.1.2.1 u.length)
    (fun _ => completes_zero) ?_ (h.small_listOk.weaken.weaken.mono ?_) (by poly) first
    (.step_bind (by poly) (.bind ?_ (.pure (by poly))))) (.step _ (by poly)))
  · rintro x u j v Q Q' e completes ⟨-, -, _ | _, o, ⟨⟩⟩
    exact sure_levelText (h.valid _) e completes _ o _ rfl
  · exact fun x Q ⟨u, v, split, completes⟩ => completes.listOk (h.valid _)
      ((split ▸ List.prefix_append u v).length_le.trans_eq List.length_range')
  · refine (h.le Ctx.Le.refl.ext⁺).levelText (by poly) (by poly) (by poly) (by poly) ?_
    rintro ⟨x, y, u, v, split, completes⟩
    obtain ⟨level, lt⟩ := List.range'_eq_append_cons split
    exact ⟨_, Nat.le_of_lt_succ lt, level, completes⟩

end Kept

end QL.P02.Tw
