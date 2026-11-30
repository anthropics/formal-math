/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Sis.Comb
import QL.Num.Logs.Basic
import QL.P02.Trial.Swap
import QL.Lattice.Smoothing.Bounds
import QL.Prob.Uniform.Set

/-! # Paper 2, Sections 7 and 8: the trials for SIS (Algorithms 7.1 and 8.4, Proposition 7.2, Lemma 8.5) -/

public section

namespace QL.P02

open Euclid InnerProductSpace Real Submodule MeasureTheory Matrix
open Common hiding latticeOf HasIndependentColumns

/-! ## Tools -/

/-- If `f ξ = g x` has `c ≠ 0` solutions in each unknown, a uniform solution `ξ` for a uniform `x` is uniform. -/
theorem uniformLaw_bind_fibre {G : Type} [Fintype G] [DecidableEq G] [Inhabited G] (f g : G → G) {c : ℕ} (pos : c ≠ 0)
    (card_left : ∀ x, (Finset.univ.filter fun ξ => f ξ = g x).card = c)
    (card_right : ∀ y, (Finset.univ.filter fun x => f y = g x).card = c) :
    ((uniformLaw G).bind fun x => PMF.uniformOnSet (Finset.univ.filter fun ξ => f ξ = g x)) = uniformLaw G := by
  have ne (x) : (Finset.univ.filter fun ξ => f ξ = g x).Nonempty := Finset.card_ne_zero.1 (card_left x ▸ pos)
  ext y
  simp only [PMF.bind_apply, PMF.uniformOnSet_apply (ne _), card_left, PMF.uniformOfFintype_apply, tsum_fintype,
    ← Finset.mul_sum, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← Finset.sum_filter, Finset.sum_const, card_right, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 pos) (ENNReal.natCast_ne_top _), mul_one]

/-- The fibers of multiplication by `j` on `𝕋_q^n` have `gcd(j, q)^n` elements. -/
theorem card_fibre_smul {n q : ℕ} [NeZero q] (j : ℤ) (x : Fin n → ZMod q) :
    (Finset.univ.filter fun ξ => j • ξ = j • x).card = Int.gcd j q ^ n := by
  have kernel : (Finset.univ.filter fun ξ : ZMod q => j • ξ = 0).card = Int.gcd j q := by
    have cyclic := IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod q) j.natAbs
    rw [Nat.card_zmod, Nat.gcd_comm, Nat.card_eq_fintype_card, Fintype.card_subtype] at cyclic
    refine .trans (congrArg _ (Finset.filter_congr fun ξ _ => ?_)) cyclic
    rcases Int.natAbs_eq j with e | e <;> rw [e] <;> simp
  refine (AddMonoidHom.card_fiber_eq_of_mem_range (zsmulAddGroupHom j) ⟨x, rfl⟩ ⟨0, map_zero _⟩).trans ?_
  rw [← kernel, ← Fintype.card_piFinset_const]
  congr 1
  ext
  simp [funext_iff]

/-- One entry is replaced by a sample that is uniform if the entry is. -/
theorem uniformLaw_bind_update {G ι : Type} [Fintype G] [Nonempty G] [Fintype ι] [DecidableEq ι] {κ : G → PMF G}
    (h : (uniformLaw G).bind κ = uniformLaw G) (p : ι) :
    ((uniformLaw (ι → G)).bind fun a => (κ (a p)).map (Function.update a p)) = uniformLaw (ι → G) := by
  have split : uniformLaw (ι → G) = (uniformLaw G).bind fun x => (uniformLaw (ι → G)).map (Function.update · p x) :=
    PMF.uniform_eq_bind_update p
  conv_rhs => rw [split, ← h, PMF.bind_bind]
  conv_lhs => rw [split, PMF.bind_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [PMF.bind_map]
  simp only [Function.comp_def, Function.update_self, ← PMF.bind_pure_comp, Function.update_idem]
  exact PMF.bind_comm ..

variable {n m q : ℕ}

/-- Orthogonal families `d_(σ i) e_(σ i)`. -/
@[expose] noncomputable def diagBasis (σ : Equiv.Perm (Fin m)) (d : Fin m → ℝ) (i : Fin m) : Vec (Fin m) :=
  EuclideanSpace.single (σ i) (d (σ i))

theorem exists_of_mem_lat_diagBasis {σ : Equiv.Perm (Fin m)} {d : Fin m → ℝ} {x}
    (hx : x ∈ spannedLattice (diagBasis σ d)) (l) :
    ∃ k : ℤ, x l = k * d l := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hx
  obtain ⟨i, rfl⟩ := σ.surjective l
  exact ⟨c i, by simp [diagBasis, Pi.single_apply]⟩

theorem diagBasis_spec (σ : Equiv.Perm (Fin m)) {d : Fin m → ℝ} (pos : ∀ l, 0 < d l) (le_one : ∀ l, d l ≤ 1) :
    LinearIndependent ℝ (diagBasis σ d) ∧ maxGramSchmidtNorm (diagBasis σ d) ≤ 1 := by
  have orth : Pairwise fun i j => ⟪diagBasis σ d i, diagBasis σ d j⟫_ℝ = 0 := fun i j ne => by
    simp [diagBasis, EuclideanSpace.inner_single_left, σ.injective.ne ne]
  refine ⟨linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => ?_) orth,
    maxGramSchmidtNorm_le one_pos.le fun i => ?_⟩
  · simp [diagBasis, (pos _).ne']
  · rw [gramSchmidt_of_orthogonal ℝ orth]
    simp [diagBasis, abs_of_pos (pos _), le_one]

theorem hat_one_apply (c : Fin m → ℤ) (l) : hat 1 c l = c l := by simp [hat]

theorem norm_hat_one (c : Fin m → ℤ) : ‖hat 1 c‖ = √(∑ j, c j ^ 2 : ℤ) := by
  simp [EuclideanSpace.norm_eq, hat_one_apply]

theorem norm_hat_one_pos {c : Fin m → ℤ} (h : c ≠ 0) : 0 < ‖hat 1 c‖ :=
  norm_pos_iff.2 fun e => h (funext fun l => by simpa [hat_one_apply] using congrArg (· l) e)

theorem eval_int [NeZero q] {a : Input n fun _ : Fin m => q} {c : Fin m → ℤ} {i} (h : ∑ l, a l i * c l = 0) :
    ∃ z : ℤ, a.eval c i = z := by
  obtain ⟨z, hz⟩ : (q : ℤ) ∣ ∑ l, c l * (a l i).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← h]
    simp [mul_comm]
  have sum_eq : (∑ l, c l * (a l i).val : ℚ) = q * z := mod_cast hz
  refine ⟨z, ?_⟩
  simp only [Input.eval, ← mul_div_assoc, ← Finset.sum_div, sum_eq]
  field_simp

private theorem cast_eq_zero {k t : ℤ} (h : (k : ℝ) = q * t) : (k : ZMod q) = 0 := by
  obtain rfl : k = q * t := mod_cast h
  simp

/-- The standard basis of `Π = ℤ^m`. -/
theorem periods_single : LinearIndependent ℝ (fun i : Fin m => EuclideanSpace.single i (1 : ℝ)) ∧
    maxGramSchmidtNorm (fun i : Fin m => EuclideanSpace.single i (1 : ℝ)) ≤ 1 ∧
      ∀ x ∈ spannedLattice fun i : Fin m => EuclideanSpace.single i (1 : ℝ),
        ∀ l, ∃ k : ℤ, (k : ℝ) = q * (1 : ℚ) * x l := by
  obtain ⟨indep, gs_le⟩ := diagBasis_spec (m := m) 1 (d := 1) (fun _ => one_pos) fun _ => le_rfl
  refine ⟨indep, gs_le, fun x hx l => ?_⟩
  obtain ⟨k, e⟩ := exists_of_mem_lat_diagBasis (σ := 1) (d := 1) hx l
  exact ⟨q * k, by simp [e]⟩

/-- Translation by `v ⊗ x` with `x ∈ ℤ^m` does not change the input. -/
theorem Translate.eq_of_mem_lat_single {v x} {a a' : Input n fun _ : Fin m => q} (tr : Translate 1 v x a a')
    (hx : x ∈ spannedLattice fun i : Fin m => EuclideanSpace.single i (1 : ℝ)) : a' = a := by
  funext l i
  obtain ⟨k, multiple, shift⟩ := tr l
  obtain ⟨t, integral⟩ := exists_of_mem_lat_diagBasis (σ := 1) (d := 1) hx l
  have zero : (k : ZMod q) = 0 := cast_eq_zero (t := t) (by simpa [integral] using multiple)
  simp [shift i, zero]

/-! ## Step 3 of Algorithm 7.1 -/

private theorem sisMat_bijective : Function.Bijective (sisMat : (Input n fun _ : Fin m => q) → _) :=
  Function.bijective_iff_has_inverse.2 ⟨fun A l i => A i l, fun _ => rfl, fun _ => rfl⟩

private theorem sum_eq_zero {β : ℝ} {a : Input n fun _ : Fin m => q} {z}
    (h : (SIS n m q β).IsSolution (sisMat a) z) (i) :
    ∑ l, a l i * z l = 0 := congrFun h.2.2 i

variable [NeZero q] {β δ ε C : ℝ} {𝒪 : SisOrc n m q} {b P η s : ℚ} {B : List (QVec n)}

/-- The input and the answer of the oracle, for a uniform input. -/
private noncomputable def joint (𝒪 : SisOrc n m q) : PMF ((Input n fun _ : Fin m => q) × Option (Fin m → ℤ)) :=
  (uniformLaw _).bind fun a => (𝒪 (sisMat a)).map (a, ·)

private theorem success_eq : 𝒪.success (SIS n m q β) (uniformLaw _) =
    (joint 𝒪).prob {x | ∃ z ∈ x.2, (SIS n m q β).IsSolution (sisMat x.1) z} := by
  same_draws [RandomFunction.success, ← PMF.map_uniform_of_bijective sisMat_bijective, joint, PMF.pr_bind,
    PMF.pr_map]

/-- The instance depends on `y_i` only modulo `M`: the lattice `Π` is `ℤ^m`. -/
theorem combines_sisStep (h𝒪 : δ ≤ 𝒪.success (SIS n m q β) (uniformLaw _)) :
    Combines 1 β δ (sisStep β 𝒪) id fun _ i => EuclideanSpace.single i 1 := by
  refine ⟨fun a τ hτ c e => ?_, fun _ _ _ _ => periods_single,
    fun _ τ _ _ a a' v x hx tr => by rw [tr.eq_of_mem_lat_single hx], ?_⟩
  · obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hτ
    have sol : (SIS n m q β).IsSolution (sisMat a) c := by simpa using (Option.filter_eq_some_iff.1 e).2
    exact ⟨norm_hat_one_pos sol.2.1, norm_hat_one c ▸ sol.1, fun i => eval_int (sum_eq_zero sol i)⟩
  · rw [success_eq, joint, PMF.pr_bind] at h𝒪
    rw [PMF.map_id, PMF.pr_bind]
    refine h𝒪.trans_eq (congrArg _ (funext fun a => ?_))
    rw [sisStep, PMF.pr_map, PMF.pr_map]
    congr 1
    ext (_ | z) <;> simp

theorem Params.numbers {h : ℝ} (hp : Params n m h ε δ b P η) (pair : TrialPair b B s) :
    (combScheme n (fun _ : Fin m => q) 1).Numbers B h ε δ b P η 1 s :=
  ⟨hp, one_pos, fun _ => le_rfl, fun _ => le_rfl, fun _ => NeZero.pos q, pair⟩

omit [NeZero q] in
/-- PAPER. P02 Algorithm 7.1: `Υ ≤ ln (2 b η̂)`. -/
theorem Params.ups_le (hp : Params n m β ε δ b P η) (pair : TrialPair b B s) : ups η 1 B s ≤ log (2 * b * η) := by
  simpa using (hp.numbers (q := 1) pair).ups_le

/-! ## The change of step 3 in Algorithm 8.4 -/

theorem gcd_pos (j : ℤ) : 0 < Int.gcd j q :=
  Int.gcd_pos_of_ne_zero_right j (Int.natCast_ne_zero.2 (NeZero.ne q))

/-- The solutions of `j 𝛏 = h 𝐚`. -/
private noncomputable def fiber (j : ℤ) (x : Fin n → ZMod q) : Finset (Fin n → ZMod q) :=
  Finset.univ.filter fun ξ => j • ξ = (Int.gcd j q : ℤ) • x

/-- With `j = h j'`, the number `j'` is prime to `q / h`: multiplication by `j` maps `𝕋_q^n` onto `h 𝕋_q^n`. -/
private theorem exists_smul_smul_eq (j : ℤ) : ∃ u : ℤ, ∀ x : Fin n → ZMod q, j • u • x = (Int.gcd j q : ℤ) • x := by
  obtain ⟨j', q', coprime, j_eq, q_eq⟩ := Int.exists_gcd_one (gcd_pos (q := q) j)
  obtain ⟨u, t, bezout⟩ := Int.isCoprime_iff_gcd_eq_one.2 coprime
  have mul_eq : j * u = Int.gcd j q - t * q := by
    linear_combination u * j_eq + (Int.gcd j q : ℤ) * bezout + t * q_eq
  refine ⟨u, fun x => ?_⟩
  rw [← mul_smul, mul_eq]
  ext
  simp

/-- PAPER. P02, proof of Lemma 8.5: multiplication by `j` maps `𝕋_q^n` onto `h 𝕋_q^n = 𝕋_(q/h)^n`, the set of the
elements that `q / h` annihilates. -/
theorem range_smul_eq {n q : ℕ} [NeZero q] (j : ℤ) :
    Set.range (j • · : (Fin n → ZMod q) → _) = Set.range ((Int.gcd j q : ℤ) • ·) ∧
      Set.range ((Int.gcd j q : ℤ) • ·) = {x : Fin n → ZMod q | (q / Int.gcd j q) • x = 0} := by
  obtain ⟨u, onto⟩ := exists_smul_smul_eq (n := n) (q := q) j
  obtain ⟨j', j_eq⟩ := Int.gcd_dvd_left j q
  have pos : 0 < Int.gcd j q := gcd_pos j
  obtain ⟨t, q_eq⟩ : Int.gcd j q ∣ q := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right j q)
  have into (y : Fin n → ZMod q) : (Int.gcd j q : ℤ) • j' • y = j • y := by rw [← mul_smul, ← j_eq]
  refine ⟨Set.ext fun _ => ⟨fun ⟨y, e⟩ => ⟨_, (into y).trans e⟩, fun ⟨y, e⟩ => ⟨_, (onto y).trans e⟩⟩,
    Set.ext fun x => ?_⟩
  clear onto into j_eq
  generalize Int.gcd j q = h at pos q_eq
  have quotient : q / h = t := Nat.div_eq_of_eq_mul_right pos q_eq
  have t_pos : 0 < t := Nat.pos_of_mul_pos_left (q_eq ▸ NeZero.pos q)
  rw [quotient, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, rfl⟩
    ext i
    simp [← mul_assoc, ← Nat.cast_mul, mul_comm t, ← q_eq]
  · intro zero
    have dvd (i) : h ∣ (x i).val := by
      refine Nat.dvd_of_mul_dvd_mul_right t_pos (q_eq ▸ (ZMod.natCast_eq_zero_iff ..).1 ?_)
      simpa [mul_comm] using congrFun zero i
    choose y hy using dvd
    exact ⟨fun i => y i, funext fun i => by simpa using congrArg (Nat.cast : ℕ → ZMod q) (hy i).symm⟩

private theorem fibre_nonempty (j : ℤ) (x : Fin n → ZMod q) : (fiber j x).Nonempty :=
  ((range_smul_eq j).1.ge ⟨x, rfl⟩).imp fun _ e => Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩

/-- The fibers have `h^n` elements, so that `𝛏` is uniform if `𝐚` is. -/
private theorem uniformLaw_bind_uniformOnSet_fibre (j : ℤ) :
    ((uniformLaw (Fin n → ZMod q)).bind fun x => PMF.uniformOnSet (fiber j x)) = uniformLaw _ := by
  obtain ⟨same_range, -⟩ := range_smul_eq (n := n) (q := q) j
  have gcd_gcd : Int.gcd (Int.gcd j q) q = Int.gcd j q :=
    Nat.gcd_eq_left (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right j q))
  have left (x : Fin n → ZMod q) :
      (Finset.univ.filter fun ξ => j • ξ = (Int.gcd j q : ℤ) • x).card = Int.gcd j q ^ n := by
    obtain ⟨y, onto : j • y = _⟩ := same_range.ge ⟨x, rfl⟩
    simpa only [onto] using card_fibre_smul j y
  have right (y : Fin n → ZMod q) :
      (Finset.univ.filter fun x => j • y = (Int.gcd j q : ℤ) • x).card = Int.gcd j q ^ n := by
    obtain ⟨x, into : _ • x = j • y⟩ := same_range.le ⟨y, rfl⟩
    simpa only [← into, eq_comm, gcd_gcd] using card_fibre_smul (Int.gcd j q) x
  convert uniformLaw_bind_fibre (G := Fin n → ZMod q) (j • ·) ((Int.gcd j q : ℤ) • ·)
    (pow_ne_zero n (gcd_pos (q := q) j).ne')
    left right
  rfl

/-- The nonzero integers `j` with `|j| ≤ β`. -/
private noncomputable abbrev entries (β : ℝ) : Finset ℤ := (Finset.Icc (-⌊β⌋) ⌊β⌋).erase 0

private theorem mem_entries {j : ℤ} : j ∈ entries β ↔ j ≠ 0 ∧ |j| ≤ ⌊β⌋ := by simp [abs_le]

private theorem entries_nonempty (hβ : 1 ≤ β) : (entries β).Nonempty :=
  ⟨1, mem_entries.2 ⟨one_ne_zero, Int.le_floor.2 (by simpa using hβ)⟩⟩

private theorem card_entries (hβ : 1 ≤ β) : ((entries β).card : ℝ) = 2 * ⌊β⌋ := by
  have one_le : 1 ≤ ⌊β⌋ := Int.le_floor.2 (by simpa using hβ)
  have card : ((entries β).card : ℤ) = 2 * ⌊β⌋ := by
    rw [Finset.card_erase_of_mem (Finset.mem_Icc.2 (by omega)), Int.card_Icc]
    omega
  exact_mod_cast card

/-- The new answer comes from a solution `z` of the new instance with `z_p = j`. -/
private structure FromSolution (β : ℝ) (a : Input n fun _ : Fin m => q) (p : Fin m) (j : ℤ) (ξ : Fin n → ZMod q)
    (z : Fin m → ℤ) : Prop where
  ne_zero : j ≠ 0
  root : j • ξ = (Int.gcd j q : ℤ) • a p
  sol : (SIS n m q β).IsSolution (sisMat (Function.update a p ξ)) z
  entry : z p = j

omit [NeZero q] in
/-- PAPER. P02, before Algorithm 8.4: if `j ξ = h 𝐚_p`, a solution `z` of the query with `ξ` in place of `𝐚_p` and
`z_p = j` gives the relation `h 𝐚_p + ∑_(i ≠ p) z_i 𝐚_i = 0`. -/
theorem relation_of_solution {n m q : ℕ} {β : ℝ} {a : Fin m → Fin n → ZMod q} {p : Fin m} {j h : ℤ} {ξ : Fin n → ZMod q}
    {z : Fin m → ℤ} (root : j • ξ = h • a p) (sol : (SIS n m q β).IsSolution (sisMat (Function.update a p ξ)) z)
    (entry : z p = j) : h • a p + ∑ i ∈ Finset.univ.erase p, z i • a i = 0 := by
  funext r
  have query := sum_eq_zero sol r
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), Function.update_self, entry] at query
  refine Eq.trans ?_ query
  rw [← root]
  simp only [Pi.add_apply, Finset.sum_apply]
  congr 1
  · simp [mul_comm]
  · exact Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi, mul_comm]

omit [NeZero q] in
/-- The same for the new answer, the solution with `h` in place of `z_p`. -/
theorem sum_update_eq_zero {a : Fin m → Fin n → ZMod q} {p : Fin m} {j h : ℤ} {ξ : Fin n → ZMod q} {z : Fin m → ℤ}
    (root : j • ξ = h • a p) (sol : (SIS n m q β).IsSolution (sisMat (Function.update a p ξ)) z) (entry : z p = j) (i) :
    ∑ l, a l i * Function.update z p h l = 0 := by
  refine Eq.trans ?_ (congrFun (relation_of_solution root sol entry) i)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  simp only [Pi.add_apply, Finset.sum_apply]
  congr 1
  · simp [mul_comm]
  · exact Finset.sum_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl, mul_comm]

/-- (Correctness) of the new answer. -/
private theorem FromSolution.sound {a : Input n fun _ : Fin m => q} {p j ξ z} (h : FromSolution β a p j ξ z) :
    0 < ‖hat 1 (Function.update z p (Int.gcd j q))‖ ∧ ‖hat 1 (Function.update z p (Int.gcd j q))‖ ≤ β ∧
      ∀ i, ∃ k : ℤ, a.eval (Function.update z p (Int.gcd j q)) i = k := by
  refine ⟨norm_hat_one_pos fun e => ?_, le_trans ?_ h.sol.1, fun i => eval_int ?_⟩
  · simpa [(gcd_pos j).ne'] using congrFun e p
  · rw [norm_hat_one]
    refine Real.sqrt_le_sqrt (Int.cast_le.2 (Finset.sum_le_sum fun l _ => ?_))
    obtain rfl | hl := eq_or_ne l p
    · rw [Function.update_self, h.entry, sq_le_sq, abs_of_nonneg (Int.natCast_nonneg _)]
      exact Int.le_of_dvd (abs_pos.2 h.ne_zero) ((dvd_abs ..).2 (Int.gcd_dvd_left ..))
    · rw [Function.update_of_ne hl]
  · exact sum_update_eq_zero h.root h.sol h.entry i

section
variable [NeZero m]

open Classical in
/-- The query and the new answer, for the new input `a`. -/
private noncomputable def unitAsk (β : ℝ) (𝒪 : SisOrc n m q) (p : Fin m) (j : ℤ) (a : Input n fun _ : Fin m => q) :
    PMF (Option (Fin m → ℤ)) := (𝒪 (sisMat a)).map fun o =>
  (o.filter fun z => (SIS n m q β).IsSolution (sisMat a) z ∧ z p = j).map fun z => Function.update z p (Int.gcd j q)

private theorem unitKernel_eq (a : Input n fun _ : Fin m => q) : unitKernel β 𝒪 a = (uniformLaw (Fin m)).bind fun p =>
    ((PMF.uniformOnSet (entries β)).bind fun j => ((PMF.uniformOnSet (fiber j (a p))).bind fun ξ =>
      unitAsk β 𝒪 p j (Function.update a p ξ)).map (j, ·)).map (p, ·) := by
  same_draws [unitAsk]

private theorem exists_fromSolution {a : Input n fun _ : Fin m => q} {p j c} (hβ : 1 ≤ β)
    (h : (p, j, some c) ∈ (unitKernel β 𝒪 a).support) :
    ∃ ξ z, FromSolution β a p j ξ z ∧ c = Function.update z p (Int.gcd j q) := by
  rw [unitKernel_eq, PMF.mem_support_iff, PMF.bind_map_prod_apply, PMF.bind_map_prod_apply] at h
  obtain ⟨hj, h⟩ := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 h).2
  obtain ⟨ξ, hξ, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨o, -, e⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨sol, entry⟩ := @of_decide_eq_true _ (_) (Option.filter_eq_some_iff.1 hz).2
  refine ⟨ξ, z, ⟨?_, ?_, sol, entry⟩, rfl⟩
  · exact (mem_entries.1 ((PMF.mem_support_uniformOnSet (entries_nonempty hβ)).1 hj)).1
  · simpa [fiber] using (PMF.mem_support_uniformOnSet (fibre_nonempty ..)).1 hξ

/-- For fixed `(p, j)` the new instance is uniform. -/
private theorem map_bind_unitKernel : ((uniformLaw _).bind (unitKernel β 𝒪)).map (·.2.2) =
    (uniformLaw (Fin m)).bind fun p =>
      (PMF.uniformOnSet (entries β)).bind fun j => (uniformLaw _).bind (unitAsk β 𝒪 p j) := by
  symm
  same_draws [funext unitKernel_eq] with p j
  symm
  conv_rhs => rw [← uniformLaw_bind_update (uniformLaw_bind_uniformOnSet_fibre j) p]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-- Given a solution `z`, we have `z_p ≠ 0` with probability at least `1 / m`, and then `z_p = j` with probability
`1 / (2 ⌊β⌋)`. -/
private theorem unit_complete (hβ : 1 ≤ β) (h𝒪 : δ ≤ 𝒪.success (SIS n m q β) (uniformLaw _)) :
    δ / (2 * m * ⌊β⌋) ≤ (((uniformLaw _).bind (unitKernel β 𝒪)).map (·.2.2)).prob {o | o ≠ none} := by
  let hit (x : Fin m × ℤ) : Set ((Input n fun _ : Fin m => q) × Option (Fin m → ℤ)) :=
    {y | ∃ z ∈ y.2, (SIS n m q β).IsSolution (sisMat y.1) z ∧ z x.1 = x.2}
  have pr_ask (p j) : ((uniformLaw _).bind (unitAsk β 𝒪 p j)).prob {o | o ≠ none} = (joint 𝒪).prob (hit (p, j)) := by
    rw [joint, PMF.pr_bind, PMF.pr_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [unitAsk, PMF.pr_map, PMF.pr_map]
    congr 1
    ext (_ | z) <;> simp [hit]
  let nonzero (p : Fin m) : Set ((Input n fun _ : Fin m => q) × Option (Fin m → ℤ)) :=
    {y | ∃ z ∈ y.2, (SIS n m q β).IsSolution (sisMat y.1) z ∧ z p ≠ 0}
  have position : {y | ∃ z ∈ y.2, (SIS n m q β).IsSolution (sisMat y.1) z} ⊆ ⋃ p ∈ Finset.univ, nonzero p := by
    rintro y ⟨z, hz, sol⟩
    obtain ⟨p, hp⟩ := Function.ne_iff.1 sol.2.1
    exact Set.mem_biUnion (Finset.mem_univ p) ⟨z, hz, sol, hp⟩
  have entry (p) : nonzero p ⊆ ⋃ j ∈ entries β, hit (p, j) := by
    rintro y ⟨z, hz, sol, hp⟩
    have sq_le : |z p| ^ 2 ≤ ∑ l, z l ^ 2 :=
      (sq_abs _).trans_le (Finset.single_le_sum (fun l _ => sq_nonneg (z l)) (Finset.mem_univ p))
    have abs_le : |z p| ≤ ⌊β⌋ := Int.le_floor.2 ((Real.le_sqrt_of_sq_le (mod_cast sq_le)).trans sol.1)
    exact Set.mem_biUnion (mem_entries.2 ⟨hp, abs_le⟩) ⟨z, hz, sol, rfl⟩
  have floor_pos : (0 : ℝ) < ⌊β⌋ := mod_cast Int.floor_pos.2 hβ
  rw [map_bind_unitKernel, PMF.pr_bind, PMF.ex_uniform_eq_div, Fintype.card_fin]
  simp only [PMF.pr_bind (PMF.uniformOnSet _), PMF.ex_uniformOnSet (entries_nonempty hβ), pr_ask, card_entries hβ]
  calc _ = δ / m / (2 * ⌊β⌋) := by rw [div_div, mul_left_comm, mul_assoc]
    _ ≤ (∑ p, (joint 𝒪).prob (nonzero p)) / m / (2 * ⌊β⌋) := by
        grw [h𝒪, success_eq, (joint 𝒪).pr_mono position, (joint 𝒪).pr_biUnion_le _ nonzero]
    _ = (∑ p, (joint 𝒪).prob (nonzero p) / (2 * ⌊β⌋)) / m := by rw [← Finset.sum_div, div_right_comm]
    _ ≤ _ := by
        gcongr with p
        grw [(joint 𝒪).pr_mono (entry p), (joint 𝒪).pr_biUnion_le _ fun j => hit (p, j)]

/-- The orthogonal basis of `Π = ℤ^m + ℤ h⁻¹ e_p`, beginning with `h⁻¹ e_p`. -/
@[expose] noncomputable def unitPer (q : ℕ) (τ : Fin m × ℤ × Option (Fin m → ℤ)) : Fin m → Vec (Fin m) :=
  diagBasis (Equiv.swap 0 τ.1) fun l => if l = τ.1 then (Int.gcd τ.2.1 q : ℝ)⁻¹ else 1

/-- `Π = ℤ^m + ℤ h⁻¹ e_p` -/
theorem lat_unitPer (p : Fin m) (j : ℤ) (o) : spannedLattice (unitPer q (p, j, o)) =
    spannedLattice (fun i : Fin m => EuclideanSpace.single i (1 : ℝ))
    ⊔ span ℤ {EuclideanSpace.single p (Int.gcd j q : ℝ)⁻¹} := by
  have basis (l) : EuclideanSpace.single l (if l = p then (Int.gcd j q : ℝ)⁻¹ else 1) ∈
      spannedLattice (unitPer q (p, j, o)) :=
    subset_span ⟨Equiv.swap 0 p l, by simp [unitPer, diagBasis]⟩
  have fraction : EuclideanSpace.single p (Int.gcd j q : ℝ)⁻¹ ∈ spannedLattice (unitPer q (p, j, o)) := by
    simpa using basis p
  refine le_antisymm (span_le.2 ?_) (sup_le (span_le.2 ?_) ((span_singleton_le_iff_mem ..).2 fraction))
  · rintro _ ⟨i, rfl⟩
    by_cases e : Equiv.swap 0 p i = p
    · exact mem_sup_right (subset_span (by simp [unitPer, diagBasis, e]))
    · exact mem_sup_left (subset_span ⟨Equiv.swap 0 p i, by simp [unitPer, diagBasis, e]⟩)
  · rintro _ ⟨l, rfl⟩
    by_cases e : l = p
    · have multiple : EuclideanSpace.single l (1 : ℝ) = Int.gcd j q • EuclideanSpace.single p (Int.gcd j q : ℝ)⁻¹ := by
        ext i
        simp [e, (gcd_pos j).ne']
      simpa only [multiple, SetLike.mem_coe] using nsmul_mem fraction _
    · simpa [e] using basis l

@[sign] private theorem one_le_gcd (j : ℤ) : (1 : ℝ) ≤ Int.gcd j q := mod_cast gcd_pos j

private theorem exists_of_mem_lat_unitPer {p j o x} (hx : x ∈ spannedLattice (unitPer (m := m) q (p, j, o))) :
    (∃ k : ℤ, Int.gcd j q * x p = k) ∧ ∀ l ≠ p, ∃ k : ℤ, x l = k := by
  rw [lat_unitPer] at hx
  obtain ⟨y, hy, _, multiple, rfl⟩ := mem_sup.1 hx
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 multiple
  have integral (l) : ∃ k : ℤ, y l = k := by simpa using exists_of_mem_lat_diagBasis (σ := 1) (d := 1) hy l
  obtain ⟨k, at_p⟩ := integral p
  refine ⟨⟨Int.gcd j q * k + c, ?_⟩, fun l hl => by simpa [hl] using integral l⟩
  simp [at_p, mul_add, mul_left_comm, (gcd_pos j).ne']

private theorem periods_unitPer (τ : Fin m × ℤ × Option (Fin m → ℤ)) : LinearIndependent ℝ (unitPer q τ) ∧
    maxGramSchmidtNorm (unitPer q τ) ≤ 1 ∧ ∀ x ∈ spannedLattice (unitPer q τ),
      ∀ l, ∃ k : ℤ, (k : ℝ) = q * (1 : ℚ) * x l := by
  obtain ⟨p, j, o⟩ := τ
  have one_le : (1 : ℝ) ≤ Int.gcd j q := one_le_gcd j
  obtain ⟨indep, gs_le⟩ := diagBasis_spec (Equiv.swap 0 p) (d := fun l => if l = p then (Int.gcd j q : ℝ)⁻¹ else 1)
    (fun l => by split_ifs <;> positivity) fun l => ite_le_one (inv_le_one_of_one_le₀ one_le) le_rfl
  refine ⟨indep, gs_le, fun x hx l => ?_⟩
  obtain ⟨⟨k, on⟩, off⟩ := exists_of_mem_lat_unitPer hx
  obtain rfl | hl := eq_or_ne l p
  · obtain ⟨t, q_eq⟩ := Int.gcd_dvd_right j q
    have q_eq : (q : ℝ) = Int.gcd j q * t := mod_cast q_eq
    refine ⟨t * k, ?_⟩
    push_cast
    linear_combination -t * on - x l * q_eq
  · obtain ⟨k, e⟩ := off l hl
    exact ⟨q * k, by simp [e]⟩

/-- (Periodicity): the new instance depends only on `h 𝐚_p` and on the `𝐚_l` with `l ≠ p`. -/
private theorem unitKernel_translate {τ v x} {a a' : Input n fun _ : Fin m => q} (hx : x ∈ spannedLattice (unitPer q τ))
    (tr : Translate 1 v x a a') : unitKernel β 𝒪 a' τ = unitKernel β 𝒪 a τ := by
  obtain ⟨p, j, o⟩ := τ
  obtain ⟨⟨t, on⟩, off⟩ := exists_of_mem_lat_unitPer hx
  have root_eq : (Int.gcd j q : ℤ) • a' p = (Int.gcd j q : ℤ) • a p := by
    funext i
    obtain ⟨k, multiple, shift⟩ := tr p
    have zero : ((Int.gcd j q * k : ℤ) : ZMod q) = 0 := cast_eq_zero (t := t) (by simp [multiple, ← on, mul_left_comm])
    simp only [Pi.smul_apply, shift i, zsmul_eq_mul, mul_add, Int.cast_mul, ← mul_assoc]
    rw [← Int.cast_mul, zero, zero_mul, add_zero]
  have update_eq (ξ) : Function.update a' p ξ = Function.update a p ξ := by
    funext l i
    obtain rfl | hl := eq_or_ne l p
    · simp
    · obtain ⟨k, multiple, shift⟩ := tr l
      obtain ⟨t, integral⟩ := off l hl
      have zero : (k : ZMod q) = 0 := cast_eq_zero (t := t) (by simpa [integral] using multiple)
      simp [hl, shift i, zero]
  simp only [unitKernel_eq, PMF.bind_map_prod_apply, fiber, root_eq, update_eq]

/-- The first two paragraphs of the proof of Lemma 8.5. -/
theorem combines_unitKernel (hβ : 1 ≤ β) (h𝒪 : δ ≤ 𝒪.success (SIS n m q β) (uniformLaw _)) :
    Combines 1 β (δ / (2 * m * ⌊β⌋)) (unitKernel β 𝒪) (·.2.2) (unitPer q) where
  sound := by
    rintro a ⟨p, j, _⟩ hτ c rfl
    obtain ⟨ξ, z, h, rfl⟩ := exists_fromSolution hβ hτ
    exact h.sound
  basis _ τ _ _ := periods_unitPer τ
  inv _ _ _ _ _ _ _ _ := unitKernel_translate
  complete := unit_complete hβ h𝒪

/-- `⟨z, h⁻¹ e_p⟩ = 1` -/
private theorem inner_unitPer (hβ : 1 ≤ β) {a τ c} (hτ : τ ∈ (unitKernel β 𝒪 a).support) (e : τ.2.2 = some c) :
    ⟪unitPer q τ 0, hat 1 c⟫_ℝ = 1 := by
  obtain ⟨p, j, _⟩ := τ
  obtain rfl := e
  obtain ⟨ξ, z, -, rfl⟩ := exists_fromSolution hβ hτ
  simp [unitPer, diagBasis, EuclideanSpace.inner_single_left, hat_one_apply, (gcd_pos j).ne']

private theorem norm_unitPer_le (τ : Fin m × ℤ × Option (Fin m → ℤ)) : ‖unitPer q τ 0‖ ≤ 1 := by
  simpa [unitPer, diagBasis] using inv_le_one_of_one_le₀ (one_le_gcd τ.2.1)

/-- The step of Algorithm 8.4, with the transcript `(p, j, z)`. -/
theorem isCombining_unitKernel (hβ : 1 ≤ β) (hδ : 0 < δ) (h𝒪 : δ ≤ 𝒪.success (SIS n m q β) (uniformLaw _)) :
    IsCombining 1 β q 1 (δ / (2 * m * ⌊β⌋)) (unitKernel β 𝒪) (·.2.2) (unitPer q) where
  toCombines := combines_unitKernel hβ h𝒪
  one_le_h := hβ
  one_le := mod_cast NeZero.one_le
  rs_pos := one_pos
  rs_le_one := le_rfl
  delta_mem := ⟨by positivity [Int.floor_pos.2 hβ], (unit_complete hβ h𝒪).trans (PMF.pr_le_one ..)⟩
  le_mul := by simp
  rs_le _ := le_rfl
  r_le _ := le_rfl
  unit a τ hτ c e i _ first := by
    have inner_eq : ⟪unitPer q τ 0, hat 1 c⟫_ℝ = 1 := inner_unitPer hβ hτ e
    obtain rfl : i = 0 := by_contra fun ne => one_ne_zero (inner_eq ▸ first 0 (Fin.pos_iff_ne_zero.2 ne))
    rw [inner_eq, abs_one]

/-- PAPER. P02, after Definition 11.3: the part of step 3 of Algorithm 8.4 that is given the elements `𝐚_i` is a
combining procedure with `q_l = q`, `r_l = 1` and `h = β`. -/
theorem combiningLaw_unitStep {m q : ℕ} [NeZero m] [NeZero q] {𝒪 : SisOrc n m q} (hβ : 1 ≤ β) (hδ : 0 < δ)
    (h𝒪 : δ ≤ 𝒪.success (SIS n m q β) (uniformLaw _)) :
    CombiningLaw 1 β q 1 (δ / (2 * m * ⌊β⌋)) (unitStep β 𝒪) :=
  ⟨_, inferInstance, _, _, _, isCombining_unitKernel hβ hδ h𝒪, rfl⟩

/-- Lemma 8.1 with `𝒩₀ = {0}`, `ζ = z` and `Z = σ⁻¹ v ⊗ h⁻¹ e_p`, summed over the transcripts; any oracle. -/
theorem hit_unitStep_le_div {h δ₀ σ t : ℝ}
    (hn : (combScheme n (fun _ : Fin m => q) 1).Numbers B h ε δ₀ b P η 1 s) (hβ : 1 ≤ β) (hσ : 0 < σ)
    {v : Vec (Fin n)} (hv : v ∈ latL B) (ne : v ≠ 0) (short : (‖v‖ / σ) ^ 2 ≤ t) {X : Set (Vec (Fin n))}
    (free : ∀ x ∈ X, x + v ∉ X) :
    (combScheme n (fun _ => q) 1).hit B (combRun B (unitStep β 𝒪)) σ X ≤
      (combScheme n (fun _ => q) 1).succ B (combRun B (unitStep β 𝒪)) σ / (1 + exp (-π * t)) := by
  have hides := hides_of_inv hn (K := unitKernel β 𝒪) (res := (·.2.2)) (fun _ τ _ _ => periods_unitPer τ)
    fun _ _ _ _ _ _ _ _ => unitKernel_translate
  rw [div_eq_inv_mul]
  refine hn.hit_le_of_part hides (by positivity) hσ fun y τ c hτ e => ?_
  let X' : Set (Vec (Fin n)) := {x | σ • x ∈ X ∩ Set.range toSpace}
  have meas : MeasurableSet X' :=
    measurable_const_smul σ ((Set.countable_range toSpace).mono Set.inter_subset_right).measurableSet
  refine ⟨{Y | evalAt Y (hat 1 c) ∈ X'}, (evalAt.flip (hat 1 c)).continuous_of_finiteDimensional.measurable meas,
    fun y' _ mem => ?_, ?_⟩
  · simpa only [X', Set.mem_ofPred_eq, Scheme.pt, LinearMap.map_smul₂, smul_inv_smul₀ hσ.ne', ← vecR_comb hn] using
      ⟨mem, Set.mem_range_self _⟩
  let Z := σ⁻¹ • tmul v (unitPer q τ.2 0)
  have app_eq : evalAt Z (hat 1 c) = σ⁻¹ • v := by
    rw [LinearMap.map_smul₂, evalAt_tmul, inner_unitPer hβ (mem_of_mem_combKernel hτ.mem) e, one_smul]
  have margin : gaussianMass 1 ((Euclid.dual (⊥ : Submodule ℤ (Pts n m)) : Set (Pts n m)) \ {0}) = 0 := by
    rw [Set.sdiff_eq_empty.2 fun x hx => by simpa [linearSpan] using hx.1, gaussianMass, tsum_empty]
  have gauss : CondGauss (⊥ ⊔ span ℤ {Z})
      ((combScheme n (fun _ => q) 1).part B (combKernel B (unitKernel β 𝒪)) σ τ) := by
    refine (hn.condGauss hides hτ (by simp [e]) hσ).mono ?_
    rw [bot_sup_eq, span_singleton_le_iff_mem]
    exact ⟨_, subset_span ⟨v, hv, _, subset_span ⟨0, rfl⟩, rfl⟩, rfl⟩
  have kills : ∀ Y ∈ (⊥ : Submodule ℤ (Pts n m)), evalAt Y (hat 1 c) = 0 := fun Y hY => by
    rw [(mem_bot ℤ).1 hY, LinearMap.map_zero₂]
  have free' : ∀ x ∈ X', x + evalAt Z (hat 1 c) ∉ X' := fun x hx h =>
    free _ hx.1 (by simpa [app_eq, smul_smul, hσ.ne'] using h.1)
  have swap := CondGauss.swap inferInstance margin one_pos kills (app_eq ▸ smul_ne_zero (inv_ne_zero hσ.ne') ne) gauss
    meas free'
  have proj_le : ‖(linearSpan (⊥ : Submodule ℤ _))ᗮ.starProjection Z‖ ^ 2 ≤ t := by
    grw [norm_starProjection_apply_le, norm_smul, norm_tmul, norm_unitPer_le, mul_one, norm_inv, norm_of_nonneg hσ.le,
      ← div_eq_inv_mul, short]
  have exp_le : exp (-π * t) ≤ exp (-π * ‖(linearSpan (⊥ : Submodule ℤ _))ᗮ.starProjection Z‖ ^ 2) :=
    exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left proj_le pi_pos.le])
  rw [sub_zero, add_zero, div_one, one_mul] at swap
  grw [swap, ← div_eq_inv_mul, exp_le]

/-- P02, the display in the proof of Lemma 8.5: `Pr[χ = 1, u ∈ 𝒳] ≤ F(s) / (1 + e^(-π/6)) ≤ 0.72 F(s)`. -/
theorem hit_unitStep_le {δ₀ : ℝ} (hp : Params n m β ε δ₀ b P η) (pair : TrialPair b B s) {v : Vec (Fin n)}
    (hv : v ∈ latL B) (ne : v ≠ 0) (short : P * integerSmoothing ε * ‖v‖ ≤ s) {X : Set (Vec (Fin n))}
    (free : ∀ x ∈ X, x + v ∉ X) :
    let S := combScheme n (fun _ : Fin m => q) 1
    let run := combRun B (unitStep β 𝒪)
    S.hit B run s X ≤ S.succ B run s / (1 + exp (-π / 6)) ∧
      S.succ B run s / (1 + exp (-π / 6)) ≤ 0.72 * S.succ B run s := by
  intro S run
  have hn := hp.numbers (q := q) pair
  have short' : √2 * integerSmoothing ε * ‖v‖ ≤ s := by
    grw [hn.le_P, short]
  have numeric : 1 ≤ 0.72 * (1 + exp (-π / 6)) := by linarith [add_one_le_exp (-π / 6), pi_lt_d2]
  constructor
  · simpa only [mul_one_div] using hit_unitStep_le_div hn hp.one_le_h hn.s_pos hv ne
      (div_sq_le_sixth hp.eps_pos hp.three_lt_etaZ_sq.le hn.s_pos short') free
  · rw [div_le_iff₀ (by positivity), mul_right_comm]
    exact le_mul_of_one_le_left Scheme.succ_mem.1 numeric

/-- Lemma 8.5, (Differences): the proof of (Subspace avoidance) applies, with the same constants. -/
private theorem spread_unitStep {T} {δ₀ : ℝ} (e₀ : δ₀ = δ / (2 * m * ⌊β⌋)) (hp : Params n m β ε δ₀ b P η)
    (h𝒪 : δ ≤ 𝒪.success (SIS n m q β) (uniformLaw _)) (pair : TrialPair b B s)
    (hT : NearCutoff C n m δ₀ (ups η 1 B s) T) :
    Spread ε P (1.1 * (0.4 * δ₀)) B s (ctrialWith 1 (unitStep β 𝒪) b η 1 B s T) := by
  intro v hv ne short X _ free
  have hn := hp.numbers (q := q) pair
  have hK := e₀ ▸ combines_unitKernel hp.one_le_h h𝒪
  obtain ⟨first, second⟩ := hit_unitStep_le (𝒪 := 𝒪) hp pair hv ne short free
  exact hp.strong_le.trans (hn.le_trace_add (hK.scheme_sound hn) hT (hK.le_succ hn) (first.trans second))

end

/-! ## Proposition 7.2 and Lemma 8.5 -/

/-- PAPER. P02 Proposition 7.2 for the changed bound `T` in the proof of Proposition A.4. -/
theorem isStrong_strialWith {q : ℕ} [NeZero q] {𝒪 : SisOrc n m q} {T} (h𝒪 : δ ≤ 𝒪.success (SIS n m q β) (uniformLaw _))
    (hp : Params n m β ε δ b P η) (pair : TrialPair b B s) (hT : NearCutoff C n m δ (ups η 1 B s) T) :
    IsStrong ε b P (0.4 * δ) (trialBound C n m δ (ups η 1 B s)) B s (ctrialWith 1 (sisStep β 𝒪) b η 1 B s T) := by
  simpa only [PMF.map_id] using (combines_sisStep h𝒪).isStrong (hp.numbers pair) hT

/-- PAPER. P02 Proposition 7.2, for every `C ≥ cT` in the definition of `T`. -/
theorem isStrong_strial {q : ℕ} [NeZero q] {𝒪 : SisOrc n m q} (h𝒪 : δ ≤ 𝒪.success (SIS n m q β) (uniformLaw _))
    (hp : Params n m β ε δ b P η) (hq : Drawable n b q) (hC : cT ≤ C) (pair : TrialPair b B s) :
    (combScheme n (fun _ : Fin m => q) 1).CanDraw B s ∧
    TrialParams n ε b P (0.4 * δ) (trialBound C n m δ (ups η 1 B s)) ∧
    IsStrong ε b P (0.4 * δ) (trialBound C n m δ (ups η 1 B s)) B s (strial C β 𝒪 δ b η B s) :=
  have hn := hp.numbers (q := q) pair
  ⟨hn.klein fun _ => by simpa [combScheme] using hq, hp.trialParams (hp.one_le_trialBound hn.ups_nonneg hC),
    isStrong_strialWith h𝒪 hp pair (hp.nearCutoff hn.ups_nonneg hC)⟩

/-- PAPER. P02 Lemma 8.5 for the changed bound `T` in the proof of Proposition A.4. -/
theorem isStrong_utrialWith {q : ℕ} [NeZero q] {𝒪 : SisOrc n m q} [NeZero m] {T} {δ₀ : ℝ}
    (h𝒪 : δ ≤ 𝒪.success (SIS n m q β) (uniformLaw _)) (e : δ₀ = δ / (2 * m * ⌊β⌋)) (hp : Params n m β ε δ₀ b P η)
    (pair : TrialPair b B s) (hT : NearCutoff C n m δ₀ (ups η 1 B s) T) :
    IsStrong ε b P (0.4 * δ₀) (trialBound C n m δ₀ (ups η 1 B s)) B s (ctrialWith 1 (unitStep β 𝒪) b η 1 B s T) ∧
    Spread ε P (1.1 * (0.4 * δ₀)) B s (ctrialWith 1 (unitStep β 𝒪) b η 1 B s T) :=
  ⟨(e ▸ combines_unitKernel hp.one_le_h h𝒪).isStrong (hp.numbers pair) hT, spread_unitStep e hp h𝒪 pair hT⟩

/-- PAPER. P02 Lemma 8.5, for every `C ≥ cT` in the definition of `T`. -/
theorem isStrong_utrial {q : ℕ} [NeZero q] {𝒪 : SisOrc n m q} [NeZero m] {δ₀ : ℝ}
    (h𝒪 : δ ≤ 𝒪.success (SIS n m q β) (uniformLaw _)) (e : δ₀ = δ / (2 * m * ⌊β⌋)) (hp : Params n m β ε δ₀ b P η)
    (hq : Drawable n b q) (hC : cT ≤ C) (pair : TrialPair b B s) :
    (combScheme n (fun _ : Fin m => q) 1).CanDraw B s ∧
    TrialParams n ε b P (0.4 * δ₀) (trialBound C n m δ₀ (ups η 1 B s)) ∧
    IsStrong ε b P (0.4 * δ₀) (trialBound C n m δ₀ (ups η 1 B s)) B s (utrial C β 𝒪 δ₀ b η B s) ∧
    Spread ε P (1.1 * (0.4 * δ₀)) B s (utrial C β 𝒪 δ₀ b η B s) :=
  have hn := hp.numbers (q := q) pair
  ⟨hn.klein fun _ => by simpa [combScheme] using hq, hp.trialParams (hp.one_le_trialBound hn.ups_nonneg hC),
    isStrong_utrialWith h𝒪 e hp pair (hp.nearCutoff hn.ups_nonneg hC)⟩

/-! ## The algorithms, step by step -/

private theorem ctrial_eq {query : (Input n fun _ : Fin m => q) → PMF (Option (Fin m → ℤ))}
    (hp : Params n m β ε δ b P η) (pair : TrialPair b B s) :
    ctrial C 1 query δ b η 1 B s = sisAlg query C δ b η B s := by
  classical
  set S := combScheme n (fun _ : Fin m => q) 1
  have hn : S.Numbers B β ε δ b P η 1 s := hp.numbers pair
  have pt (σ y) : S.pt σ y = WithLp.toLp 2 fun i => σ⁻¹ • toSpace (y i) := by
    ext i j
    simp [S, Scheme.pt, Scheme.tens, combScheme]
  have draw (σ) : S.draw B σ = PMF.pi fun _ : Fin m => Draw.exact (B.map fun v => (q : ℚ)⁻¹ • v) σ 0 := by
    simp [S, Scheme.draw, Scheme.fine, combScheme]
  have short (u : QVec n) : normSq u ≤ (b * s) ^ 2 ↔ ‖toSpace u‖ ≤ b * s := by
    rw [← Rat.cast_le (K := ℝ), ← norm_vecR_sq, Rat.cast_pow, Rat.cast_mul]
    exact pow_le_pow_iff_left₀ (norm_nonneg _) hn.mul_s_nonneg two_ne_zero
  have steps (Υ T bit σ) :
      (S.raw B (combRun B query) σ).map (S.out B b s Υ T σ bit) = sisSteps query b s Υ T B bit σ := by
    same_draws [sisSteps, Scheme.raw_eq_bind, combRun, ← draw, ← pt] with y y' w
    refine congrArg (PMF.map · _) (funext fun o => Prod.ext ?_ ?_)
    · have sig (z) : projL B * S.sig z = projL B := mul_one _
      refine if_congr Iff.rfl rfl ?_
      have columns (z) : evalAt (S.pt σ y) z = ∑ i, z i • σ⁻¹ • toSpace (y i) := by rw [pt, evalAt_apply]
      cases o <;> simp only [Scheme.matrix, Option.elim, uhat_comb hn, map_smul, sig, ← columns, S]
      rfl
    · refine Option.ext fun u => Scheme.vector_eq_some.trans ?_
      cases o <;> simp [-map_sum, short, S, combScheme]
      grind
  simp only [ctrial, ctrialWith, Scheme.trial, sisAlg, ← steps, ups, sPlus, cutoff, Rat.cast_one, div_one]
  rfl

/-- PAPER. P02 Algorithm 7.1: the trial for SIS is the algorithm, step by step. -/
theorem strial_eq {q : ℕ} [NeZero q] {𝒪 : SisOrc n m q} (hp : Params n m β ε δ b P η) (pair : TrialPair b B s) :
    strial C β 𝒪 δ b η B s = sisAlg (sisStep β 𝒪) C δ b η B s := ctrial_eq hp pair

/-- PAPER. P02 Algorithm 8.4: Algorithm 7.1, step by step, with the changed step 3. -/
theorem utrial_eq {q : ℕ} [NeZero q] {𝒪 : SisOrc n m q} [NeZero m] (hp : Params n m β ε δ b P η)
    (pair : TrialPair b B s) :
    utrial C β 𝒪 δ b η B s = sisAlg (unitStep β 𝒪) C δ b η B s := ctrial_eq hp pair

end QL.P02
