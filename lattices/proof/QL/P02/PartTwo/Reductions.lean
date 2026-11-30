/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.PartTwo.Rdx
import QL.Cited.DH11.Main
import QL.Cited.Mic08.Minima
import QL.Close.Format.Until
public import QL.Cited.Mic08.Adapt
import QL.Num.Logs.Basic
import QL.Data.ZModule.Vectors
import QL.Lattice.Euclid.Short.Orthogonal

/-! # Paper 2, Corollary 17.5: the reductions among SVP, SIVP, SMP, SAP and CVP -/

public section

namespace QL.P02.Five

open Common Rand Submodule
open Euclid (successiveMinimum)

/-! ## Paper 2, Corollary 17.5: CVP in dimension `n` from SVP in dimension `n + 1` -/

section CvpFromSvp

variable {d k n : ℕ} {γ : ℝ} {c : ℚ}

/-! ### Lattices of smaller rank -/

section
variable {B : RatMatrix d k} (hB : Common.HasIndependentColumns B)
include hB

/-- The columns of `pad c B` are those of `B` and further long vectors that are orthogonal to all others. -/
private theorem exists_cols_pad (hc : 1 ≤ c) : Indep (cols (pad c B)) ∧ ∃ C, cols (pad c B) = cols B ++ C ∧
    (∀ u ∈ C, toSpace u ∈ (spanL (cols B))ᗮ) ∧ (C.Pairwise fun u w => u ⬝ᵥ w = 0) ∧
      ∀ u ∈ C, c ^ 2 * (∑ j, B.col j ⬝ᵥ B.col j + 1) < u ⬝ᵥ u := by
  have pos : 0 < 4 * (c ^ 2 * (∑ j, B.col j ⬝ᵥ B.col j + 1)) := by
    have : 0 ≤ ∑ j, B.col j ⬝ᵥ B.col j := Finset.sum_nonneg fun j _ => dotProduct_self_nonneg (B.col j)
    positivity
  obtain ⟨C, eq, length, hC⟩ := exists_extends (indep_cols.2 hB) pos
  rw [pad, cols_ofCols (eq ▸ length), eq]
  exact ⟨hC.indep, C, rfl, hC.orth, hC.pairwise, fun u hu => lt_of_eq_of_lt (by ring) (hC.normSq_mem u hu).1⟩

theorem isBasis_pad (hc : 1 ≤ c) : Common.HasIndependentColumns (pad c B) := indep_cols.1 (exists_cols_pad hB hc).1

/-- Proof of Corollary 17.5: every solution of `SVP_γ` for the orthogonal sum with pairwise orthogonal vectors of norm
greater than `γ ‖b‖`, where `b` is a vector of the given basis, is a solution for the given lattice. -/
theorem sol_of_orth (hγ : 0 ≤ γ) {A : RatMatrix d d} {C : List (QVec d)} (eq : cols A = cols B ++ C)
    (orth : ∀ u ∈ C, toSpace u ∈ (spanL (cols B))ᗮ) (pair : C.Pairwise fun u w => u ⬝ᵥ w = 0) {j : Fin k}
    (long : ∀ u ∈ C, γ * ‖toSpace (B.col j)‖ < ‖toSpace u‖) {v} (h : (SVP d γ).IsSolution A v) :
    (SVPIn k γ d).IsSolution B v := by
  obtain ⟨mem, ne, short⟩ := h
  have sum : Common.latticeOf A = Common.latticeOf B ⊔ span ℤ (toSpace '' {u | u ∈ C}) := by
    rw [lat_eq_latL, eq, latL_append, lat_eq_latL, ← range_fam]
  have pair' : (toSpace '' {u | u ∈ C}).Pairwise (inner ℝ · · = 0) := Set.Pairwise.image fun _ hu _ hw ne => by
    have : Std.Symm fun u w : QVec d => u ⬝ᵥ w = 0 := ⟨fun _ _ => (dotProduct_comm ..).trans⟩
    simp [Function.onFun, inner_toSpace, pair.forall hu hw ne]
  have orth' u (hu : u ∈ C) y (hy : y ∈ Common.latticeOf B) : inner ℝ (toSpace u) y = 0 :=
    inner_left_of_mem_orthogonal ((sp_latL _).le (subset_span (lat_eq_latL B ▸ hy))) (orth u hu)
  obtain ⟨mem, short⟩ := Euclid.mem_of_norm_le_mul_lam pair' (Set.forall_mem_image.2 orth') (sum ▸ isLat_latP A) hγ
    (col_mem_latP B j) (toSpace_eq_zero.not.2 (hB.ne_zero j)) (Set.forall_mem_image.2 long) (sum ▸ mem) (sum ▸ short)
  exact ⟨mem, ne, short⟩

theorem sol_of_pad (hk : 1 ≤ k) (hγ : 1 ≤ γ) (hc : γ ≤ c) {v} (h : (SVP d γ).IsSolution (pad c B) v) :
    (SVPIn k γ d).IsSolution B v := by
  obtain ⟨-, C, eq, orth, pair, long⟩ := exists_cols_pad hB (c := c) (mod_cast hγ.trans hc)
  refine sol_of_orth hB (zero_le_one.trans hγ) eq orth pair (j := ⟨0, hk⟩) (fun u hu => ?_) h
  have squares : c ^ 2 * B.col ⟨0, hk⟩ ⬝ᵥ B.col ⟨0, hk⟩ < u ⬝ᵥ u := lt_of_le_of_lt (by
    gcongr
    exact (Finset.single_le_sum (fun j _ => dotProduct_self_nonneg (B.col j)) (Finset.mem_univ _)).trans
      (le_add_of_nonneg_right zero_le_one)) (long u hu)
  refine (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_lt (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_)
  rw [mul_pow, norm_pt_two_sq, norm_pt_two_sq]
  exact_mod_cast squares

end

/-! ### The reduction -/

/-- The calls of [DH11, Theorem 2] are answered on the orthogonal sums. -/
theorem answers_pad (hγ : 1 ≤ γ) (hc : γ ≤ c) :
    Answers (DH11.SVPle d n γ) (SVP d γ) (pad c ·.2) (svpTest ·.2) (svpCost ·.2) where
  inst _ hq := isBasis_pad hq.2 (mod_cast hγ.trans hc)
  sol _ _ hq := sol_of_pad hq.2 hq.1.1 hγ hc
  ranked q y hq := ranked_SVP q.2 y hq.2

/-- A nonzero lattice vector of at most `N` bits solves `SVP` within `2^(3 N)`. -/
private theorem ans_of_within {N : ℕ} {q : Common.Bases d}
    {o} (h : Within N (fun q : Common.Bases d => svpTest q.2) q o) :
    (DH11.SVPle d n (2 ^ (3 * N))).ans q o := by
  classical
  intro hq
  obtain ⟨short, y, hy, small, passes⟩ := h
  obtain ⟨mem, ne⟩ := of_decide_eq_true passes
  have basis : leafCount q.2 ≤ N := le_trans (Nat.le_add_left ..) short
  refine ⟨y, hy, mem_latP_iff_qlat.2 mem, ne, ?_⟩
  calc ‖toSpace y‖ ≤ 2 ^ (2 * leafCount y) := norm_pt_le_leafCount ..
    _ ≤ 2 ^ (2 * N) := by gcongr; exact one_le_two
    _ = 2 ^ (3 * N) * (2 ^ N)⁻¹ := by field_simp; ring
    _ ≤ 2 ^ (3 * N) * (2 ^ leafCount q.2)⁻¹ := by gcongr; exact one_le_two
    _ ≤ 2 ^ (3 * N) * successiveMinimum (Common.latticeOf q.2) 1 := by gcongr; exact hq.2.inv_le_lam le_rfl hq.1.1

/-- On short answers that pass the test, the queries are bases. -/
theorem asks_cvpSvp {N : ℕ} (hn : 1 ≤ n) {x : RatMatrix n n × QVec n} (hx : Common.HasIndependentColumns x.1) :
    (DH11.cvpSvp x).Asks (Within N (svpTest ·.2)) (DH11.SVPle (n + 1) (n + 1) γ).IsInstance := fun q asked =>
  (DH11.sound_cvpSvp (one_le_pow₀ one_le_two) hn hx).asks q (asked.mono fun _ _ => ans_of_within)

/-! ### Time -/

variable {Γ : Ctx} {d k N : Γ.ι → ℕ} {c : Γ.ι → ℚ} {B : ∀ i, RatMatrix (d i) (k i)}

@[poly] theorem poly_pad (hd : PolyU Γ d) (hk : PolyU Γ k) (hc : Poly Γ c) (hB : Poly Γ B) :
    Poly Γ fun i => pad (c i) (B i) := by
  poly [pad, ofCols]

/-- The rank is read off the first row. -/
@[expose, instance_reducible] def decBases (d : ℕ) : Dec (Common.Bases (d + 1)) :=
  decRanked (·.hd.tl.items.length) fun k B => by
    have first : (enc B).hd.tl = enc (B 0) := by
      change (enc (Enumeration.list.map fun i => (⟨i, B i⟩ : Σ _ : Fin (d + 1), Fin k → ℚ))).hd.tl = _
      simp only [Enumeration.list, List.finRange_succ, List.map_cons]
      rfl
    exact first ▸ length_items_enc (B 0)

theorem polyDec_bases (hd : PolyU Γ d) : @PolyDec Γ (fun i => Common.Bases (d i + 1)) _ fun i => decBases (d i) :=
  have rank := (Poly.var (Γ := Γ) (α := fun _ => BinaryTree) (P := fun _ _ => True)).val_tl.val_hd.val_tl.val_items
  .sigma_mk (τ := fun (p : (Γ.all fun _ => BinaryTree).ι) k => RatMatrix (d p.1 + 1) k) rank.list_length
    ((PolyDec.matrix (.fin hd.un_succ.weaken) (.fin rank.un_length) .rat).app Poly.var.val_tl)

/-- On short answers that pass the test, the time is polynomial in `N`. -/
theorem brisk_cvpSvp (hN : PolyU Γ N) {x : ∀ i, RatMatrix (d i) (d i) × QVec (d i)} (hx : Poly Γ x) (pos : ∀ i, 1 ≤ d i)
    (hB : ∀ i, Common.HasIndependentColumns (x i).1) :
    Brisk Γ (fun i => Within (N i) (svpTest ·.2)) fun i => DH11.cvpSvp (x i) :=
  DH11.brisk_cvpSvp (g := fun i => 3 * N i) (short_within hN.bd) (fun _ _ _ => ans_of_within) (by poly) hx pos
    (fun _ => one_le_pow₀ one_le_two) (fun _ => le_rfl) hB

end CvpFromSvp

open End Real

/-! ## The factors -/

section
variable {n N : ℕ} {γ : ℚ}

/-- Proof of Corollary 17.5: `γ̂ ≥ C N^(3/2) √(lg N) γ²`, for `C = 2^32`. -/
theorem le_hatG (N : ℕ) (γ : ℚ) : 2 ^ 32 * √N ^ 3 * √(logb 2 N) * γ ^ 2 ≤ hatG N γ := by
  have root_le : √N ^ 3 * √(logb 2 N) ≤ (N ^ 3 * Nat.clog 2 N).sqrt + 1 := by
    grw [show logb 2 N ≤ Nat.clog 2 N from (clog_bounds 2 N).1, ← real_sqrt_le_nat_sqrt_succ,
      ← sqrt_pow_eq N.cast_nonneg, ← sqrt_mul (by positivity)]
    norm_cast
  grw [hatG, mul_assoc (2 ^ 32 : ℝ), root_le]
  simp

theorem self_le_hatG (hγ : 1 ≤ γ) : γ ≤ hatG N γ := by logs [hatG]

theorem one_le_hatG (hγ : 1 ≤ γ) : 1 ≤ hatG N γ := hγ.trans (self_le_hatG hγ)

/-- Proof of Corollary 17.5: `γ̂ ≤ 2 C N^(3/2) √(lg N) γ²`. -/
theorem hatG_le_two (hN : 2 ≤ N) : hatG N γ ≤ 2 * (2 ^ 32 * √N ^ 3 * √(logb 2 N) * γ ^ 2) := by
  have lg_ge := one_le_logb_natCast hN
  have root_le : ((N ^ 3 * Nat.clog 2 N).sqrt : ℝ) ≤ 1.5 * (√N ^ 3 * √(logb 2 N)) :=
    nat_sqrt_le_real_sqrt.trans (by logs [(Nat.clog 2 N : ℝ) ≤ 2 * logb 2 N])
  have one_le : 1 ≤ 0.5 * (√N ^ 3 * √(logb 2 N)) := by logs
  calc (hatG N γ : ℝ) = 2 ^ 32 * ((N ^ 3 * Nat.clog 2 N).sqrt + 1) * γ ^ 2 := by simp [hatG]
    _ ≤ 2 ^ 32 * (2 * (√N ^ 3 * √(logb 2 N))) * γ ^ 2 := by gcongr; linarith
    _ = _ := by ring

theorem hatG_sq_le (hN : 2 ≤ N) : (hatG N γ : ℝ) ^ 2 ≤ 2 ^ 66 * N ^ 3 * logb 2 N * γ ^ 4 := by
  have nonneg : (0 : ℝ) ≤ hatG N γ := by unfold hatG; positivity
  have lg_nonneg : 0 ≤ logb 2 N := zero_le_one.trans (one_le_logb_natCast hN)
  calc (hatG N γ : ℝ) ^ 2 ≤ (2 * (2 ^ 32 * √N ^ 3 * √(logb 2 N) * γ ^ 2)) ^ 2 := by grw [hatG_le_two hN]
    _ = 2 ^ 66 * (√N ^ 2) ^ 3 * √(logb 2 N) ^ 2 * γ ^ 4 := by ring
    _ = _ := by rw [sq_sqrt N.cast_nonneg, sq_sqrt lg_nonneg]

/-! ## Relations between solutions -/

/-- Vectors that approximate the filtration by minima give a solution of `SAP`. -/
theorem sap_of_minima {γ : ℝ} {x : RatMatrix n n × List (QVec n)} (hx : (SAP n γ).IsInstance x) {v}
    (h : (MinimaFiltration n γ).IsSolution x.1 v) :
    ∃ u ∈ avoiding x.2 v, (SAP n γ).IsSolution x u := by
  classical
  obtain ⟨⟨j, outside⟩, solves⟩ := sap_of_shortest hx h
  have listed {i} (hi : toSpace (v i) ∉ span ℝ (toSpace '' {u | u ∈ x.2})) :
      v i ∈ (List.ofFn v).filter (· ∉ listSpan ℚ x.2) := by simpa using mt pt_mem_span.2 hi
  obtain ⟨u, hu, mem, -⟩ := exists_shortest_list (listed outside)
  obtain ⟨mem, notMem⟩ := List.mem_filter.1 mem
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 mem
  exact ⟨_, hu, solves i (fun e => of_decide_eq_true notMem (pt_mem_span.1 e)) fun _ hj =>
    norm_shortest_le hu (listed hj)⟩

/-- `SVP_γ` is a special case of `SAP_γ`: the instances. -/
theorem inst_SAP_nil {γ : ℝ} (hn : 1 ≤ n) {B : RatMatrix n n} (hB : Common.HasIndependentColumns B) :
    (SAP n γ).IsInstance (B, []) := by
  obtain ⟨y, hy, ne, -⟩ := hB.exists_shortest hn
  exact ⟨hB, fun sub => ne (by simpa using sub hy)⟩

/-- `SVP_γ` is a special case of `SAP_γ`: the solutions. -/
theorem svp_of_sap {γ : ℝ} (hn : 1 ≤ n) {B : RatMatrix n n} (hB : Common.HasIndependentColumns B) {v}
    (h : (SAP n γ).IsSolution (B, []) v) :
    (SVP n γ).IsSolution B v := by
  obtain ⟨y, hy, ne, shortest⟩ := hB.exists_shortest hn
  exact ⟨h.1.1, fun zero => h.1.2 (by simp [zero]), shortest ▸ h.2 _ ⟨hy, by simpa using ne⟩⟩

/-- A solution of `SMP_γ` solves `SVP_γ`. -/
theorem svp_of_smp {γ : ℝ} (hn : 1 ≤ n) {B : RatMatrix n n} {v} (h : (SMP n γ).IsSolution B v) :
    (SVP n γ).IsSolution B (first v) :=
  first_eq hn v ▸ ⟨h.1.1 _, h.1.2.ne_zero _, by simpa using h.2 ⟨0, hn⟩⟩

/-! ## The texts -/

/-- The data of the programs of the three cited reductions. -/
structure MadeBounds : Type where
  (cvp svp smp : MadeTimed)

/-- The programs. -/
abbrev MadeBounds.bounds (κ : MadeBounds) : Bounds := ⟨κ.cvp.timed, κ.svp.timed, κ.smp.timed⟩

/-- The programs carry out the reductions of [DH11, LM09], [GMSS99], [Mic08]. -/
structure MadeBounds.Good (κ : MadeBounds) : Prop where
  cvpSvp : ∀ (n : ℕ) (γ : ℝ) (c : ℚ) (x : RatMatrix n n × QVec n), 1 ≤ n → 1 ≤ γ → γ ≤ c →
    Common.HasIndependentColumns x.1 →
    Stops (svpTest ·.2) (DH11.SVPle (n + 1) (n + 1) γ) κ.cvp.timed (c, x) (DH11.cvpSvp x)
  svpCvp : ∀ (n : ℕ) (c : ℚ) (B : RatMatrix n n), 1 ≤ n → 1 ≤ c → Common.HasIndependentColumns B →
    Stops cvpTest (CVP n c) κ.svp.timed (c, B) (GMSS99.svp B)
  smpCvp : ∀ (n : ℕ) (c : ℚ) (B : RatMatrix n n), 1 ≤ n → 1 ≤ c → Common.HasIndependentColumns B →
    Stops cvpTest (CVP n c) κ.smp.timed (c, B) (Mic08.smpCvp B)

/-- The text of a reduction. -/
@[expose] noncomputable def Red.alg (κ : MadeBounds) : {J W V : Type} → Red J W V → Alg (Ask J fun _ => W) (Option V)
  | _, _, _, text t => t
  | _, _, _, post r f => (r.alg κ).bind fun o => .pure (o.bind f)
  | _, _, _, via r c s => (r.alg κ).via (solBd (ceilLog c)) fun x => (s x).alg κ
  | _, _, _, cvpBySvp (n := n) c x =>
    stopped (I := Common.Bases (n + 1)) _ κ.cvp.timed (c, x) (pad c ·.2) (svpTest ·.2) (svpCost ·.2)
  | _, _, _, svpByCvp c B => stopped _ κ.svp.timed (c, B) id cvpTest cvpCost
  | _, _, _, smpByCvp c B => stopped _ κ.smp.timed (c, B) id cvpTest cvpCost

theorem Red.executedBy {α J W V : Type} [Enc α] [Enc J] [Enc W] [Enc V] {r : Red J W V} {κ : MadeBounds}
    {P : PolyOracleProgram} {u : ℕ} {x : α} {bd : J → ℕ} {ok} (carries : Carries P u x bd (r.alg κ))
    (plays : Plays ok (r.alg κ) (r.shown κ.bounds)) : r.ExecutedBy κ.bounds P u x bd := by
  intro k input given
  refine (carries.executes k input given).mono fun l o _ run out => ⟨o, Behavior.to_loose ?_, out⟩
  exact plays _ _ (closed_askDisplay ..) rfl (fun _ _ _ _ => id) l o run

theorem MadeBounds.Good.plays_cvpBySvp {κ : MadeBounds} (hκ : κ.Good) {c : ℚ} {x : RatMatrix n n × QVec n} (hn : 1 ≤ n)
    (hc : 1 ≤ c) (hx : Common.HasIndependentColumns x.1) :
    Plays Common.HasIndependentColumns ((Red.cvpBySvp c x).alg κ) ((Red.cvpBySvp c x).shown κ.bounds) :=
  plays_stopped (hκ.cvpSvp _ _ _ x hn (mod_cast hc) le_rfl hx)
    ((asks_cvpSvp hn hx).mono (answers_pad (γ := c) (mod_cast hc) le_rfl).inst)

/-- Calls to `CVP` are passed on as they are. -/
private theorem answers_cvp {c : ℝ} : Answers (CVP n c) (CVP n c) id cvpTest cvpCost :=
  ⟨fun _ => id, fun _ _ _ => id, ranked_CVP⟩

end

/-! ## Compositions -/

section
variable (κ : MadeBounds) (Γ : Ctx) {I I' J K V V' W X : Γ.ι → Type} [∀ i, Enc (I i)] [∀ i, Enc (I' i)] [∀ i, Enc (J i)]
  [∀ i, Enc (K i)] [∀ i, Enc (V i)] [∀ i, Enc (V' i)] [∀ i, Enc (W i)] [∀ i, Enc (X i)]

/-- The text of `r` reduces `A` to `B`, and its runs are executions of `r`. -/
structure Composed (A : ∀ i, Search (I i) fun _ => V i) (B : ∀ i, Search (J i) fun _ => W i) (g : Γ.ι → ℕ)
    (r : ∀ i, I i → Red (J i) (W i) (V i)) : Prop extends Rdx Γ A B g fun i x => (r i x).alg κ where
  plays : ∀ i x, (A i).IsInstance x → Plays (B i).IsInstance ((r i x).alg κ) ((r i x).shown κ.bounds)

variable {κ Γ} {A : ∀ i, Search (I i) fun _ => V i} {A' : ∀ i, Search (I' i) fun _ => V' i}
  {B : ∀ i, Search (J i) fun _ => W i} {C : ∀ i, Search (K i) fun _ => X i} {g : Γ.ι → ℕ}
  {r : ∀ i, I i → Red (J i) (W i) (V i)}

theorem Rdx.text {t} (h : Rdx Γ A B g t) : Composed κ Γ A B g fun i x => .text (t i x) :=
  ⟨h, fun i x hx => Plays.text (h.asks i x hx ⊤)⟩

/-- The instance is mapped by `f`, the solution by `c`. -/
theorem Composed.map (hr : Composed κ Γ A B g r) {f : ∀ i, I' i → I i} {c : ∀ i, V i → V' i}
    (hf : Poly (Γ.ext I' fun i => (A' i).IsInstance) fun p => f p.1 p.2.1) (hc : Poly (Γ.all V) fun p => c p.1 p.2.1)
    (inst : ∀ i x, (A' i).IsInstance x → (A i).IsInstance (f i x))
    (sol : ∀ i x y, (A' i).IsInstance x → (A i).IsSolution (f i x) y → (A' i).IsSolution x (c i y)) :
    Composed κ Γ A' B g fun i x => .map (c i) (r i (f i x)) where
  toReduction := hr.post (h := fun i _ y => some (c i y)) hf (hc.le Ctx.Le.refl.ext.all).some
    inst fun i x y hx hy => ⟨_, rfl, sol i x y hx hy⟩
  plays i x hx := Plays.map (hr.plays i _ (inst i x hx)) _

theorem Composed.of_sub {A' : ∀ i, Search (I i) fun _ => V i} (hr : Composed κ Γ A B g r) (hA : ∀ i, (A' i).Sub (A i)) :
    Composed κ Γ A' B g r := ⟨hr.toReduction.of_sub hA, fun i x hx => hr.plays i x (hA i x hx).1⟩

/-- The factor `c` is computed once. -/
theorem Composed.share {c : Γ.ι → ℚ} (hc : Poly Γ c)
    (h : Poly (Γ.ext (fun _ => ℚ) fun i x => x = c i) (fun p => c p.1) →
      Composed κ (Γ.ext (fun _ => ℚ) fun i x => x = c i) (fun p => A p.1) (fun p => B p.1) (fun p => g p.1)
        fun p => r p.1) : Composed κ Γ A B g r :=
  have h := h (Poly.var.congr fun p => p.2.2)
  { brisk := h.call (Ctx.Le.refl.ext.cut hc.weaken fun _ => rfl) .var fun p => p.2.2
    asks i := h.asks ⟨i, c i, rfl⟩
    wins i := h.wins ⟨i, c i, rfl⟩
    plays i := h.plays ⟨i, c i, rfl⟩ }

theorem Composed.comp {c : Γ.ι → ℚ} {s : ∀ i, J i → Red (K i) (X i) (W i)}
    (hr : Composed κ Γ A B (fun i => ceilLog (c i)) r) (hs : Composed κ Γ B C g s)
    (hc : PolyU Γ fun i => ceilLog (c i)) :
    Composed κ Γ A C g fun i x => (r i x).via (c i) (s i) :=
  ⟨hr.toReduction.comp hs.toReduction (polyU_solBd hc.weaken .var),
    fun i x hx => Plays.via (hr.plays i x hx) (hs.plays i)⟩

end

/-! ## The reductions -/

variable {Γ : Ctx} {n : Γ.ι → ℕ} {γ : Γ.ι → ℚ}

derive_poly hatG given unary N

/-- A factor `c ≥ 1` and an instance whose matrix `b x` is a basis of rank `n ≥ 1`. -/
private structure Posed (I : ℕ → Type) (b : ∀ n, I n → RatMatrix n n) : Type where
  n : ℕ
  c : ℚ
  x : I n
  pos : 1 ≤ n
  one_le : 1 ≤ c
  basis : Common.HasIndependentColumns (b n x)

private theorem sound_svp {n : ℕ} {c : ℚ} {B : RatMatrix n n} (pos : 1 ≤ n) (one : 1 ≤ c)
    (hB : Common.HasIndependentColumns B) :
    (GMSS99.svp B).Abides (CVP n c).ans (CVP n c).IsInstance fun o => ∃ y ∈ o, (SVP n c).IsSolution B y :=
  ⟨(GMSS99.det_svp (mod_cast one) pos hB).sure, (GMSS99.asks_isBasis hB).of_top⟩

private theorem sound_smp {n : ℕ} {c : ℚ} {B : RatMatrix n n} (one : 1 ≤ c) (hB : Common.HasIndependentColumns B) :
    (Mic08.smpCvp B).Abides (CVP n c).ans (CVP n c).IsInstance fun o => ∃ y ∈ o, (SMP n c).IsSolution B y :=
  ⟨Mic08.sure_smpCvp (mod_cast one) hB, (Mic08.asks_smpCvp hB).mono fun _ h => h.1⟩

/-- The three reductions have programs. -/
theorem exists_bounds : ∃ᵈ κ : MadeBounds, κ.Good := by
  let Target := Σ i : Posed (fun n => RatMatrix n n × QVec n) fun _ x => x.1, {γ : ℝ // 1 ≤ γ ∧ γ ≤ i.c}
  let Basis := Posed (fun n => RatMatrix n n) fun _ B => B
  have target : Poly (.given fun i : Target => (i.1.c, i.1.x)) fun i => (i.1.c, i.1.x) := .given
  have basis : Poly (.given fun i : Basis => (i.c, i.x)) fun i => (i.c, i.x) := .given
  have rank : PolyU (.given fun i : Basis => (i.c, i.x)) (·.n) := basis.snd.enum_of_matrix.un
  have target' := (poly_told (u := fun _ => 0) (x := fun i : Target => (i.1.c, i.1.x))).2.snd
  have basis' := (poly_told (u := fun _ => 0) (x := fun i : Basis => (i.c, i.x))).2.snd
  have rank' := basis'.enum_of_matrix
  obtain ⟨e₁, cvpSizes⟩ := exists_sizes (t := fun i : Target => DH11.cvpSvp i.1.x)
    (A := fun i => DH11.SVPle _ (i.1.n + 1) i.2) (polyU_ceilLog target.fst)
    (fun i => .all fun _ _ => fits_SVP (i.2.2.2.trans ratCast_le_two_pow_ceilLog))
    (fun i => (DH11.sound_cvpSvp i.2.2.1 i.1.pos i.1.basis).asks)
    fun _ short solves => DH11.brisk_cvpSvp (short.mono fun _ _ _ => trivial) solves target.fst.leafCount target.snd
      (·.1.pos) (·.2.2.1) (fun i => i.2.2.2.trans (le_two_pow_leafCount _)) (·.1.basis)
  obtain ⟨s₁, cvpSvp⟩ := exists_carriesOn e₁ (fun _ hN => brisk_cvpSvp hN target' (·.1.pos) (·.1.basis))
    (polyDec_vec (.fin target'.fst.un_dim.un_succ))
  obtain ⟨e₂, svpSizes⟩ := exists_sizes (t := fun i : Basis => GMSS99.svp i.x) (A := fun i => CVP i.n i.c)
    (polyU_ceilLog basis.fst) (fun _ => fits_CVP ratCast_le_two_pow_ceilLog)
    (fun i => (sound_svp i.pos i.one_le i.basis).asks)
    fun _ short _ => GMSS99.brisk_svp (short.mono fun _ _ _ => trivial) rank basis.snd (·.basis)
  obtain ⟨s₂, svpCvp⟩ := exists_carriesOn (test := fun _ => cvpTest) e₂
    (fun _ hN => GMSS99.brisk_svp (short_within hN.bd) rank'.un basis' (·.basis)) (polyDec_vec rank')
  obtain ⟨e₃, smpSizes⟩ := exists_sizes (t := fun i : Basis => Mic08.smpCvp i.x) (A := fun i => CVP i.n i.c)
    (polyU_ceilLog basis.fst) (fun _ => fits_CVP ratCast_le_two_pow_ceilLog)
      (fun i => (sound_smp i.one_le i.basis).asks)
    fun _ short => Mic08.brisk_smpCvp (short.mono fun _ _ _ => trivial) rank basis.fst.leafCount
      (fun i => mod_cast i.one_le) (fun _ => le_two_pow_leafCount _) basis.snd (·.basis)
  obtain ⟨s₃, smpCvp⟩ := exists_carriesOn (test := fun _ => cvpTest) e₃ (fun _ hN =>
    Mic08.brisk_smpCvp_of_small (short_within hN.bd) rank'.un basis' (·.basis) (small_within hN.bd)) (polyDec_vec rank')
  refine ⟨⟨⟨s₁, e₁⟩, ⟨s₂, e₂⟩, ⟨s₃, e₃⟩⟩, fun n γ c x hn hγ hc hx => ?_, fun n c B hn hc hB => ?_,
    fun n c B hn hc hB => ?_⟩
  · let i : Target := ⟨⟨n, c, x, hn, mod_cast hγ.trans hc, hx⟩, γ, hγ, hc⟩
    exact .of_ranked (cvpSvp i) (cvpSizes i) (answers_pad hγ hc).ranked
  · exact .of_ranked (svpCvp ⟨n, c, B, hn, hc, hB⟩) (svpSizes ⟨n, c, B, hn, hc, hB⟩) ranked_CVP
  · exact .of_ranked (smpCvp ⟨n, c, B, hn, hc, hB⟩) (smpSizes ⟨n, c, B, hn, hc, hB⟩) ranked_CVP

private theorem polyDec_target (hn : PolyU Γ n) : PolyDec Γ fun i => RatMatrix (n i) (n i) × QVec (n i) :=
  .prod (.matrix (.fin hn) (.fin hn) .rat) (polyDec_vec (.fin hn))

theorem poly_avoiding (hn : PolyU Γ n) {G : ∀ i, List (QVec (n i))} {v : ∀ i, Fin (n i) → QVec (n i)}
    (hG : Poly Γ G) (hv : Poly Γ v) : Poly Γ fun i => avoiding (G i) (v i) := by
  classical
  exact (poly_spanQ hn hG).let_ (f := fun i W => shortest ((List.ofFn (v i)).filter (· ∉ W))) (by poly)

variable (hn : PolyU Γ n) (hγ : Poly Γ γ) (one : ∀ i, 1 ≤ γ i)
include hn hγ one

section
variable (large : ∀ i, nZero ≤ n i)
include large

private theorem brisk_same {B : ∀ i, RatMatrix (n i) (n i)} (hB : Poly Γ B)
    (basis : ∀ i, Common.HasIndependentColumns (B i)) :
    Brisk Γ (fun i => askAns (solBd (ceilLog (γ i)))) fun i => sameText (γ i) (B i) :=
  same_claims.time hn hB large basis (ans := fun i => Common.shortAns (solBd (ceilLog (γ i)))) hγ one
    (small_askAns (Γ := Γ.ext (fun i => QMat (n i)) fun _ => Common.HasIndependentColumns)
      (O := fun i _ => Fin (n i.1) → QVec (n i.1))
      (bd := fun i => solBd (ceilLog (γ i.1))) (x := fun i => i.2.1) (polyU_solBd (polyU_ceilLog hγ).weaken .var).bd)

/-- Theorem B (b) as a reduction. -/
theorem rdx_same : Rdx Γ (fun i => MinimaSvp (n i) (hatG (n i) (γ i))) (fun i => SIVP (n i) (γ i))
    (fun i => ceilLog (γ i)) fun i => sameText (γ i) where
  brisk := brisk_same hn.weaken hγ.weaken (fun _ => one _) (fun _ => large _) .var fun p => p.2.2
  asks i _ hB _ := same_claims.calls (large i) hB (one i)
  wins i B hB := by
    have two_le : 2 ≤ n i := le_trans (by decide) (large i)
    have factor : 2 ^ 26 * √(n i) ^ 3 * √(logb 2 (n i)) * γ i ^ 2 ≤
        2 ^ 32 * √(n i) ^ 3 * √(logb 2 (n i)) * γ i ^ 2 := by gcongr <;> norm_num
    refine (same_claims.wins (large i) hB (one i)).mono ?_ (fun _ => mt ?_) ?_
    · rintro _ ⟨𝒪, h, rfl⟩
      exact (fits_SIVP ratCast_le_two_pow_ceilLog).solves_clip.2 h
    · exact fun ⟨v, hv, sol⟩ => ⟨v, hv, minimaSvp_of_minima hB sol.1 (factor.trans (le_hatG _ _))⟩
    · exact (half_pow_le two_le).trans (by norm_num)

theorem rdx_sapSivp : Rdx Γ (fun i => SAP (n i) (hatG (n i) (γ i))) (fun i => SIVP (n i) (γ i)) (fun i => ceilLog (γ i))
    fun i => sapSivp (γ i) :=
  (rdx_same hn hγ one large).select (A' := fun i => SAP (n i) (hatG (n i) (γ i))) (h := fun _ x => avoiding x.2)
    Poly.var.fst (by poly [poly_avoiding]) (fun _ _ h => h.1)
    fun _ _ _ hx sol => sap_of_minima hx sol.1

/-- P02 Theorem B (b), last sentence; P03 Theorem 4.7, last sentence; as a reduction that is composed with others. -/
theorem rdx_svpSivp : Rdx Γ (fun i => SVP (n i) (hatG (n i) (γ i))) (fun i => SIVP (n i) (γ i)) (fun i => ceilLog (γ i))
    fun i => svpSivp (γ i) :=
  (rdx_same hn hγ one large).select (A' := fun i => SVP (n i) (hatG (n i) (γ i)))
    (h := fun _ _ v => shortest (List.ofFn v)) .var (by poly) (fun _ _ => id)
    fun i _ _ _ => shortest_of_minimaSvp (one_le_of_large (large i))

end

variable {κ : MadeBounds} (hκ : κ.Good) (pos : ∀ i, 1 ≤ n i)
include hκ pos

theorem rdx_cvpSvp : Composed κ Γ (fun i => CVP (n i) (γ i ^ 2 * √(n i))) (fun i => SVP (n i + 1) (γ i))
    (fun i => ceilLog (γ i)) fun i => .cvpBySvp (γ i) := by
  let Δ := Γ.ext (fun i => Common.Bases (n i + 1)) fun i => (DH11.SVPle (n i + 1) (n i + 1) (γ i)).IsInstance
  have query : Poly Δ fun p => p.2.1.2 := Poly.sigma_snd (τ := fun (p : Δ.ι) k => RatMatrix (n p.1 + 1) k) .var
  have rank : PolyU Δ fun p => p.2.1.1 := (PolyEnum.of_isBasis query fun p => p.2.2.2).un
  let _ i := decBases (n i)
  refine ⟨?_, fun i _ => hκ.plays_cvpBySvp (pos i) (one i)⟩
  exact Rdx.ofBound (a := fun i x => (γ i, x)) (hγ.weaken.mk .var) (polyDec_bases hn) (polyDec_vec (.fin hn))
    (fun i x => hκ.cvpSvp _ _ _ x (pos i) (mod_cast one i) le_rfl)
    (fun i _ => DH11.sound_cvpSvp (mod_cast one i) (pos i))
    (fun i _ _ => asks_cvpSvp (pos i))
    (fun i => answers_pad (mod_cast one i) le_rfl) (polyU_ceilLog hγ)
      (fun _ => fits_SVP ratCast_le_two_pow_ceilLog)
    (poly_pad hn.un_succ.weaken rank hγ.weaken query)
    ⟨poly_filter_svpTest (.fin rank.weaken) query.weaken .var, by poly [svpCost]⟩

theorem rdx_svpCvp : Composed κ Γ (fun i => SVP (n i) (γ i)) (fun i => CVP (n i) (γ i)) (fun i => ceilLog (γ i))
    fun i => .svpByCvp (γ i) := by
  have stops i B := hκ.svpCvp (n i) (γ i) B (pos i) (one i)
  have asks i (B : RatMatrix (n i) (n i)) N (hB : Common.HasIndependentColumns B) :
      (GMSS99.svp B).Asks (Within N cvpTest) (CVP (n i) (γ i)).IsInstance := (GMSS99.asks_isBasis hB).of_top
  refine ⟨?_, fun i B hB => plays_stopped (stops i B hB) (asks i B _ hB)⟩
  exact Rdx.ofBound (a := fun i B => (γ i, B)) (hγ.weaken.mk .var) (polyDec_target hn) (polyDec_vec (.fin hn)) stops
    (fun i _ => sound_svp (pos i) (one i)) asks (fun _ => answers_cvp)
    (polyU_ceilLog hγ) (fun _ => fits_CVP ratCast_le_two_pow_ceilLog) .var ranks_cvp

theorem rdx_smpCvp : Composed κ Γ (fun i => SMP (n i) (γ i)) (fun i => CVP (n i) (γ i)) (fun i => ceilLog (γ i))
    fun i => .smpByCvp (γ i) := by
  have stops i B := hκ.smpCvp (n i) (γ i) B (pos i) (one i)
  have asks i (B : RatMatrix (n i) (n i)) N (hB : Common.HasIndependentColumns B) :
      (Mic08.smpCvp B).Asks (Within N cvpTest) (CVP (n i) (γ i)).IsInstance :=
        (Mic08.asks_smpCvp hB).mono fun _ h => h.1
  refine ⟨?_, fun i B hB => plays_stopped (stops i B hB) (asks i B _ hB)⟩
  exact Rdx.ofBound (a := fun i B => (γ i, B)) (hγ.weaken.mk .var) (polyDec_target hn)
    (polyDec_vecs (.fin hn) (.fin hn)) stops (fun i _ => sound_smp (one i))
    asks (fun _ => answers_cvp) (polyU_ceilLog hγ) (fun _ => fits_CVP ratCast_le_two_pow_ceilLog) .var
      ranks_cvp

omit pos in
theorem rdx_cvpSivp (large : ∀ i, nZero ≤ n i) :
    Composed κ Γ (fun i => CVP (n i) (hatG (n i + 1) (γ i) ^ 2 * √(n i))) (fun i => SIVP (n i + 1) (γ i))
      (fun i => ceilLog (γ i)) fun i => cvpSivp (γ i) := by
  refine .share (c := fun i => hatG (n i + 1) (γ i)) (by poly) fun factor => ?_
  have cvp := rdx_cvpSvp hn.weaken factor (fun p => one_le_hatG (one p.1)) hκ fun p => one_le_of_large (large p.1)
  refine cvp.comp (Rdx.text ?_) (polyU_ceilLog factor)
  exact rdx_svpSivp hn.un_succ.weaken hγ.weaken (fun p => one p.1) fun p => (large p.1).trans (Nat.le_succ _)

end QL.P02.Five
