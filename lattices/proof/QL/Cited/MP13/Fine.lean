/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.MP13.Combine
public import QL.Algo.Lattice.Routines

/-! # [MP13] Theorem 3.8: outputs, draws and number of events of the procedures, for every oracle -/

public section

namespace QL.MP13

open P02 Alg Draw

variable {P : Par} {B : QMat P.n} {e : ℚ}

/-! ## The counts are powers of `u` -/

namespace Par

variable (P)

private theorem sum_le_u : P.n + P.m + P.T + 2 ≤ P.u := Nat.le_self_pow (by omega) _

theorem two_le_u : 2 ≤ P.u := le_trans (by omega) P.sum_le_u

instance : P.u.AtLeastTwo := ⟨P.two_le_u⟩

theorem n_le_u : P.n + 2 ≤ P.u := le_trans (by omega) P.sum_le_u

theorem m_le_u : P.m ≤ P.u := le_trans (by omega) P.sum_le_u

theorem T_le_u : P.T ≤ P.u := le_trans (by omega) P.sum_le_u

theorem c_le_u : P.c ≤ P.u := (Nat.le_succ _).trans (Nat.lt_pow_self (by omega)).le

private theorem M_le_sq : P.M ≤ (P.n + P.m + P.T + 2) ^ 2 := by
  rw [M, sq]
  gcongr <;> omega

theorem M_le : P.M ≤ P.u ^ 3 :=
  P.M_le_sq.trans ((Nat.pow_le_pow_left P.sum_le_u 2).trans (Nat.pow_le_pow_right (NeZero.pos _) (by omega)))

theorem M_pow_le : P.M ^ P.c ≤ P.u ^ 3 := by
  refine (Nat.pow_le_pow_left P.M_le_sq _).trans ?_
  rw [u, ← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem start_le_sq : P.n ^ 2 * P.M ^ P.c ≤ P.u ^ 2 :=
  calc _ ≤ (P.n + P.m + P.T + 2) ^ 2 * ((P.n + P.m + P.T + 2) ^ 2) ^ P.c := by
        gcongr
        exacts [by omega, P.M_le_sq]
    _ = _ := by rw [u, ← pow_succ', ← pow_mul, ← pow_mul, mul_comm]

theorem start_le : P.n ^ 2 * P.M ^ P.c ≤ P.u ^ 5 := P.start_le_sq.trans (Nat.pow_le_pow_right (NeZero.pos _) (by omega))

theorem three_sq_le : 3 * P.n ^ 2 ≤ P.u ^ 3 :=
  le_trans (by nlinarith [Nat.zero_le (P.n ^ 3)]) (Nat.pow_le_pow_left P.n_le_u 3)

theorem rounds_le : 3 * P.n + 3 ≤ P.u ^ 2 := le_trans (by nlinarith) (Nat.pow_le_pow_left P.n_le_u 2)

end Par

theorem two_sq_le : 2 * P.n ^ 2 ≤ P.u ^ 3 := le_trans (by omega) P.three_sq_le

/-! ## Lists and bases -/

section
variable {α : Type} {n : ℕ} {B : QMat n}

theorem allSome_eq_some {l : List (Option α)} {r} (h : allSome l = some r) :
    r.length ≤ l.length ∧ ∀ x ∈ r, some x ∈ l := by
  unfold allSome at h
  split at h <;> cases h
  exact ⟨List.length_filterMap_le .., by simp⟩

theorem subsetSum_mem {X : Submodule ℤ (QVec n)} (R : ℚ) {l : List (Sample n)} (h : ∀ x ∈ l, x.1 ∈ X) :
    (subsetSum R l).1 ∈ X := by
  unfold subsetSum
  rcases found : l.find? _ with _ | x
  · refine List.foldlRecOn (motive := fun a : Sample n => a.1 ∈ X) l _ X.zero_mem fun a ha x hx => ?_
    split
    exacts [X.add_mem ha (h x hx), ha]
  · exact h x (List.mem_of_find?_eq_some found)

/-- The LLL-reduced basis. -/
@[expose] noncomputable def reduced (B : QMat n) : QMat n := ofCols (lll (cols B))

theorem cols_reduced (hB : Indep (cols B)) : cols (reduced B) = lll (cols B) := by
  have len := hB.lll.2.2.1.trans (length_cols B)
  refine List.ext_getElem ((length_cols _).trans len.symm) fun i _ _ => (List.getElem_ofFn ..).trans ?_
  ext j
  exact congrFun (List.getD_eq_getElem ..) j

theorem basis_reduced (hB : Indep (cols B)) : Basis B (cols (reduced B)) :=
  ⟨cols_reduced hB ▸ hB.lll.1, length_cols _, cols_reduced hB ▸ hB.lll.2.1⟩

theorem meets_reduce {S : Interface} {ans : AllowedAnswers S} {ok} (hB : Indep (cols B)) :
    Meets ans ok (reduce B) 0 (lllRounds (gramL (cols B))) (· = reduced B) :=
  (meets_lllText hB.posDef).bind (c' := 0) (e' := 0) fun _ e => .step (e ▸ rfl)

@[sign] theorem omegaSq_pos (hn : 1 ≤ n) : 0 < omegaSq n := by unfold omegaSq; positivity

/-- The bases `B_i` of the phases. -/
structure Stage (B : QMat n) (S : List (QVec n)) : Prop extends Basis B S where
  le : gsMaxSq S ≤ gsMaxSq (cols B)
  short : ∀ b ∈ S, P02.normSq b ≤ ((cols B).map P02.normSq).sum + n * gsMaxSq (cols B)

theorem stage_cols (hn : 1 ≤ n) (hB : Indep (cols B)) : Stage B (cols B) where
  toBasis := ⟨hB, length_cols B, rfl⟩
  le := le_rfl
  short _ hb := (normSq_le_sum hb).trans <| le_add_of_nonneg_right <|
    mul_nonneg n.cast_nonneg (gsMaxSq_pos hB (hn.trans_eq (length_cols B).symm)).le

end

theorem Stage.next {S S' : List (QVec P.n)} {l : List (Sample P.n)} (h : Stage B S) (hn : 1 ≤ P.n)
    (hB : Indep (cols B)) (hl : ∀ x ∈ l, x.1 ∈ listSpan ℤ (cols B))
    (e : P.next B S (independent (l.map (·.1))) = .inl S') : Stage B S' ∧ gsMaxSq S' ≤ gsMaxSq S / 4 := by
  rcases chosen : independent (l.map (·.1)) with _ | U <;> rw [chosen, Par.next] at e
  · cases e
  have full : Full B U := .of_independent chosen (List.forall_mem_map.2 hl)
  split_ifs at e with halved
  obtain rfl := Sum.inl.inj e
  have before_pos : 0 < gsMaxSq S := gsMaxSq_pos h.indep (hn.trans_eq h.len.symm)
  have le : gsMaxSq (basisFrom (cols B) U) ≤ gsMaxSq (cols B) := by linarith [h.le]
  refine ⟨⟨full.basis hB, le, fun b hb => (full.normSq_basisFrom_le hB hb).trans ?_⟩, halved⟩
  exact le_add_of_nonneg_of_le (sum_normSq_nonneg _) (by gcongr)

theorem Par.next_eq_inr {S found x} (e : P.next B S found = .inr x) : x = none := by
  cases found <;> rw [Par.next] at e
  · exact (Sum.inr.inj e).symm
  · split_ifs at e
    exact (Sum.inr.inj e).symm

/-- A bound for the number of phases that remain. -/
@[expose] def Par.left (P : Par) (e : ℚ) (S : List (QVec P.n)) : ℕ := Nat.clog 2 ⌈gsMaxSq S * omegaSq P.n / P.hi e⌉₊

theorem Par.left_lt {S S' : List (QVec P.n)} (hi : 0 < P.hi e) (hn : 1 ≤ P.n) (lt : P.hi e < gsMaxSq S * omegaSq P.n)
    (halved : gsMaxSq S' ≤ gsMaxSq S / 4) : P.left e S' < P.left e S := by
  have one_lt : 1 < gsMaxSq S * omegaSq P.n / P.hi e := (one_lt_div hi).2 lt
  have quarter : gsMaxSq S' * omegaSq P.n / P.hi e ≤ gsMaxSq S * omegaSq P.n / P.hi e / 4 :=
    calc _ ≤ gsMaxSq S / 4 * omegaSq P.n / P.hi e := by gcongr
      _ = _ := by ring
  unfold left
  generalize gsMaxSq S * omegaSq P.n / P.hi e = x at *
  rw [Nat.clog_of_two_le one_lt_two (Nat.lt_ceil.2 (mod_cast one_lt : ((1 : ℕ) : ℚ) < x))]
  have half : ((⌈x⌉₊ : ℕ) : ℚ) ≤ (2 * ((⌈x⌉₊ + 2 - 1) / 2) : ℕ) := mod_cast by omega
  rw [Nat.cast_mul, Nat.cast_ofNat] at half
  exact Nat.lt_succ_of_le (Nat.clog_mono_right _ (Nat.ceil_le.2 (by linarith [Nat.le_ceil x])))

/-- The number of phases is polynomial in `n`, by the hypothesis on `B`. -/
theorem Par.Valid.left_le (h : P.Valid) (he : 0 < e) (hG : gsMaxSq (cols B) ≤ 4 ^ P.n * e) :
    P.left e (cols B) ≤ 3 * P.n := by
  have one_le_q : (1 : ℚ) ≤ P.q := mod_cast Nat.pos_of_ne_zero h.q_ne
  have one_le_bi : (1 : ℚ) ≤ P.bi := mod_cast h.bi_pos
  have n_le : (P.n : ℚ) ≤ 2 ^ P.n := mod_cast Nat.lt_two_pow_self.le
  refine Nat.clog_le_of_le_pow (Nat.ceil_le.2 ?_)
  rw [div_le_iff₀ (h.hi_pos he), Par.hi, omegaSq]
  calc gsMaxSq (cols B) * (P.n / 4) ≤ 4 ^ P.n * e * (2 ^ P.n / 1) := by gcongr; norm_num
    _ = (2 ^ (3 * P.n) : ℕ) * (1 * 1 ^ 2 * 1 ^ 2 * e) := by
        push_cast
        rw [pow_mul, show (2 : ℚ) ^ 3 = 4 * 2 by norm_num, mul_pow]
        ring
    _ ≤ _ := by gcongr; norm_num

/-! ## Samples -/

/-- `x` comes from members of `l` by a valid collision. -/
@[expose] def Combined (P : Par) (B : QMat P.n) (l : List (Sample P.n)) (x : Sample P.n) : Prop :=
  ∃ l' r z, (∀ y ∈ l', y ∈ l) ∧ P.Collides (P.lift B l' r) z ∧ x = P.result l' z

/-- What bounds the size of a sample after `j` sub-phases. -/
structure Inv (P : Par) (B : QMat P.n) (r s : ℚ) (j : ℕ) (x : Sample P.n) : Prop where
  mem : x.1 ∈ listSpan ℤ (cols B)
  norm : P02.normSq x.1 ≤ r * (P.b2 * P.M + 1 : ℕ) ^ j
  width : ∃ k ≤ (P.b2 + 1) ^ j, x.2 = s * k / P.q ^ (2 * j)

theorem inv_start {ys : List (QVec P.n)} (hy : ∀ y ∈ ys, y ∈ listSpan ℤ (cols B)) (s : ℚ) :
    ∀ x ∈ ys.map (·, s), Inv P B (ys.map P02.normSq).sum s 0 x := by
  simp only [List.forall_mem_map]
  exact fun y h => ⟨hy y h, by simpa using normSq_le_sum h, 1, by simp, by simp⟩

section
variable [NeZero P.q] {l : List (Sample P.n)} {x : Sample P.n} {r s : ℚ} {j : ℕ}

private theorem normSq_result_le {z : Fin P.M → ℤ} (hz : ∑ i, z i ^ 2 ≤ P.b2) (hr : 0 ≤ r)
    (hl : ∀ y ∈ l, P02.normSq y.1 ≤ r) : P02.normSq (P.result l z).1 ≤ P.b2 * P.M * r := by
  let y (i : Fin P.M) := toSpace (l.getD i (0, 0)).1
  have short (i) : ‖y i‖ ^ 2 ≤ r := (norm_vecR_sq _).trans_le <| Rat.cast_le.2 <|
    List.getD_of_forall (p := fun y : Sample P.n => P02.normSq y.1 ≤ r) hl (by simpa [P02.normSq] using hr) i
  have result : toSpace (P.result l z).1 = (P.q : ℝ)⁻¹ • ∑ i, (z i : ℝ) • y i := by
    ext i
    simp [Par.result, y, Finset.sum_apply]
  have triangle : ‖toSpace (P.result l z).1‖ ≤ ∑ i, |(z i : ℝ)| * ‖y i‖ :=
    calc _ = (P.q : ℝ)⁻¹ * ‖∑ i, (z i : ℝ) • y i‖ := by rw [result, norm_smul, norm_inv, Real.norm_natCast]
      _ ≤ ‖∑ i, (z i : ℝ) • y i‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (mod_cast NeZero.pos P.q))
      _ ≤ _ := (norm_sum_le ..).trans_eq (by simp [norm_smul])
  rw [← Rat.cast_le (K := ℝ), ← norm_vecR_sq]
  calc _ ≤ (∑ i, |(z i : ℝ)| * ‖y i‖) ^ 2 := by gcongr
    _ ≤ (∑ i, |(z i : ℝ)| ^ 2) * ∑ i, ‖y i‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq ..
    _ ≤ P.b2 * ∑ _ : Fin P.M, (r : ℝ) := by
        gcongr with i
        exacts [by simp only [sq_abs]; exact_mod_cast hz, short i]
    _ = _ := by simp [mul_assoc]

theorem Combined.mem (hB : Indep (cols B)) (hd : P.d ∣ P.q) (h : Combined P B l x)
    (hl : ∀ y ∈ l, y.1 ∈ listSpan ℤ (cols B)) : x.1 ∈ listSpan ℤ (cols B) := by
  obtain ⟨_, _, _, sub, collides, rfl⟩ := h
  exact collides.mem hB hd fun y hy => hl y (sub y hy)

theorem Combined.inv (hB : Indep (cols B)) (hd : P.d ∣ P.q) (hr : 0 ≤ r) (h : Combined P B l x)
    (hl : ∀ y ∈ l, Inv P B r s j y) : Inv P B r s (j + 1) x := by
  refine ⟨h.mem hB hd fun y hy => (hl y hy).mem, ?_, ?_⟩
  all_goals obtain ⟨l', _, z, sub, ⟨⟨hz, -⟩, -⟩, rfl⟩ := h
  · calc _ ≤ P.b2 * P.M * (r * (P.b2 * P.M + 1 : ℕ) ^ j) :=
          normSq_result_le hz (by positivity) fun y hy => (hl y (sub y hy)).norm
      _ ≤ (P.b2 * P.M + 1 : ℕ) * (r * (P.b2 * P.M + 1 : ℕ) ^ j) := by gcongr; simp
      _ = _ := by ring
  · have widths (i : Fin P.M) : ∃ k ≤ (P.b2 + 1) ^ j, (l'.getD i (0, 0)).2 = s * k / P.q ^ (2 * j) :=
      List.getD_of_forall (p := fun y : Sample P.n => ∃ k ≤ (P.b2 + 1) ^ j, y.2 = s * k / P.q ^ (2 * j))
        (fun y hy => (hl y (sub y hy)).width) ⟨0, Nat.zero_le _, by simp⟩ i
    choose k hk width using widths
    refine ⟨∑ i, (z i).natAbs ^ 2 * k i, ?_, ?_⟩
    · calc _ ≤ ∑ i, (z i).natAbs ^ 2 * (P.b2 + 1) ^ j := by gcongr with i; exact hk i
        _ ≤ (P.b2 + 1) * (P.b2 + 1) ^ j := by
            rw [← Finset.sum_mul]
            gcongr
            zify
            simpa using hz.trans (le_add_of_nonneg_right zero_le_one)
        _ = _ := (pow_succ' ..).symm
    · simp only [Par.result, width, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs,
        Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring

end

/-! ## The procedures -/

/-- The draws that the samplers carry out in polynomial time; a basis may be too long for the parameter. -/
@[expose] def Drawable {n : ℕ} : (drawSig n).Query → Prop
  | .inl a => 1 ≤ a
  | .inr x => Indep x.1 ∧ 0 < x.2.1

/-- `Fine` for the texts of this folder: every draw is `Drawable`. -/
abbrev Fin' {α : Type} (ans : AllowedAnswers P.Sg) (t : Alg P.Sg α) (k : ℕ) (R : α → Prop) : Prop :=
  Fine ans (Sum.elim Drawable ⊤) P.u t k R

/-- The vector of the output lies in the lattice. -/
abbrev InL (B : QMat P.n) (o : Option (Sample P.n)) : Prop := ∀ x ∈ o, x.1 ∈ listSpan ℤ (cols B)

variable {ans : AllowedAnswers P.Sg} {l : List (Sample P.n)}

private theorem fine_collide (A : P.Mat P.m) (k : ℕ) : Fin' ans (collide P A) k ⊤ :=
  .last (R := ⊤) (.ask trivial fun _ _ => trivial) fun _ _ => trivial

theorem fine_amplify (A : P.Mat P.M) : Fin' ans (amplify P A) 3 fun o => ∀ z ∈ o, P.Collides A z := by
  have count : Fin' ans (amplify P A) 3 ⊤ := by
    refine .map (.upto (a := 1) (b := 0) (R := ⊤) (fun _ _ => True) (by simpa using P.T_le_u) trivial
      fun _ _ _ _ _ => .last (fine_collide _ 0) fun o _ => ?_) fun _ _ => trivial
    cases o.filter _ <;> trivial
  exact (count.and (sure_amplify A)).imp fun _ => And.right

theorem fine_divisors [NeZero P.q] : Fin' ans (divisors P) 8 ⊤ := by
  have entries : (List.range (P.n * P.m)).length ≤ P.u ^ 2 := by
    rw [List.length_range, sq]
    exact Nat.mul_le_mul (le_of_add_le_left P.n_le_u) P.m_le_u
  refine .last (.mapA (a := 1) (b := 5) (R := ⊤) (by simpa using P.T_le_u) fun _ _ => ?_) fun _ _ => trivial
  exact .bind (Fine.mapA (b := 0) (R := ⊤) entries fun _ _ => .ask (NeZero.pos P.q) fun _ _ => trivial) fun _ _ =>
    Meets.step_bind (Fine.last (fine_collide _ 4) fun _ _ => trivial)

theorem fine_gauss (ha : Sound ans) {S s} (hS : Basis B S) (hs : 0 < s) (k : ℕ) :
    Fin' ans (gauss P S s) k (· ∈ listSpan ℤ (cols B)) :=
  .ask ⟨hS.indep, hs⟩ fun y hy => by simpa [hS.spanZ_eq] using ha _ y hy hS.indep

theorem fine_via {α : Type} {t k a b f} {R : Option α → Prop} (ht : Fin' ans t a (InL B)) (hk : k ≤ P.u ^ 3)
    (hb : b ≤ a + 5) (hf : ∀ l, (∀ y ∈ l, y.1 ∈ listSpan ℤ (cols B)) → Fin' ans (f l) b R) (h0 : R none) :
    Fin' ans (via P t k f) (a + 6) R := by
  refine .bind (Fine.mapA (a := 3) (by simpa using hk) fun _ _ => ht).le_exp fun r hr => ?_
  rcases all : allSome r with _ | l
  · exact .pure h0
  · refine (hf _ fun y hy => ?_).le_exp hb
    obtain ⟨_, _, made⟩ := hr.2 _ ((allSome_eq_some all).2 y hy)
    exact made y rfl

theorem fine_narrow (hB : Indep (cols B)) (ha : Sound ans) {R : ℚ} (hR : 0 < R)
    (hl : ∀ y ∈ l, y.1 ∈ listSpan ℤ (cols B)) : Fin' ans (narrow P B R l) 0 (InL B) := by
  refine Meets.step_bind (Fine.ite (fun _ => Meets.step_bind ?_) fun _ => Meets.step ?_)
  · rcases chosen : independent _ with _ | U
    · exact .pure nofun
    have full : Full B U := .of_independent chosen (List.forall_mem_map.2 fun x hx => hl x (List.mem_of_mem_filter hx))
    exact Meets.step_bind (Fine.last (fine_gauss ha (full.basis hB) hR 0) fun y hy => by rintro _ ⟨⟩; exact hy)
  · rintro _ ⟨⟩
    exact subsetSum_mem _ fun x hx => hl x (List.mem_of_mem_filter hx)

variable (h : P.Valid) (hB : Indep (cols B)) (ha : Sound ans)
include h

theorem fine_combine {l₀ : List (Sample P.n)} (hl : ∀ y ∈ l, y ∈ l₀) :
    Fin' ans (combine P B l) 9 fun o => ∀ x ∈ o, Combined P B l₀ x := by
  have entries : (List.range (P.n * P.M)).length ≤ P.u ^ 4 := by
    rw [List.length_range, pow_succ']
    exact Nat.mul_le_mul (le_of_add_le_left P.n_le_u) P.M_le
  refine .bind (Fine.mapA (b := 0) (R := ⊤) entries fun _ _ => .ask h.d_pos fun _ _ => trivial).le_exp fun r _ =>
    Meets.step_bind (Fine.last (fine_amplify _).le_exp fun o ho x hx => ?_)
  obtain ⟨z, hz, rfl⟩ := Option.mem_map.1 hx
  exact ⟨l, r, z, hl, ho z hz, rfl⟩

include hB

theorem fine_subphase {r s j L} (hr : 0 ≤ r) (hL : L ≤ P.u ^ 5) (len : l.length ≤ L) (hl : ∀ y ∈ l, Inv P B r s j y) :
    Fin' ans (subphase P B e l) 16
      (Sum.elim (fun l' => l'.length ≤ L ∧ ∀ y ∈ l', Inv P B r s (j + 1) y) (InL B)) := by
  have : NeZero P.q := ⟨h.q_ne⟩
  have chunks_le : l.length / P.M ≤ L := (Nat.div_le_self ..).trans len
  refine .last (.mapA (a := 5) (b := 9) (by simpa using chunks_le.trans hL) fun c hc =>
    fine_combine h (l₀ := l) fun _ hy => List.subset_of_mem_chunks hc hy) fun ρ hρ => ?_
  rcases all : allSome ρ with _ | l'
  · nofun
  have inv (y) (hy : y ∈ l') : Inv P B r s (j + 1) y :=
    have ⟨_, _, made⟩ := hρ.2 _ ((allSome_eq_some all).2 y hy)
    (made y rfl).inv hB h.dvd hr hl
  rcases found : l'.find? (·.2 ≤ P.hi e) with _ | x <;> simp only [Option.elim, found]
  · exact ⟨(allSome_eq_some all).1.trans (by simpa [hρ.1] using chunks_le), inv⟩
  · rintro _ ⟨⟩
    exact (inv _ (List.mem_of_find?_eq_some found)).mem

theorem fine_subphases {ys : List (QVec P.n)} (len : ys.length ≤ P.n ^ 2 * P.M ^ P.c)
    (mem : ∀ y ∈ ys, y ∈ listSpan ℤ (cols B)) (s : ℚ) :
    Fin' ans (forEachUntil (List.range P.c) (ys.map (·, s)) fun _ => subphase P B e) 19
      (Sum.elim (fun l => ∀ y ∈ l, y.1 ∈ listSpan ℤ (cols B)) (InL B)) := by
  let I (j) (l : List (Sample P.n)) :=
    l.length ≤ P.n ^ 2 * P.M ^ P.c ∧ ∀ y ∈ l, Inv P B (ys.map P02.normSq).sum s j y
  refine (Fine.upto (a := 1) (b := 16) (R := InL B) I (by simpa using P.c_le_u) ⟨by simpa, inv_start mem s⟩
    fun j _ l _ hl => fine_subphase h hB (sum_normSq_nonneg ys) P.start_le hl.1 hl.2).imp ?_
  rintro (l | x) hl
  exacts [fun y hy => (hl.2 y hy).mem, hl]

theorem unitSq_pos : 0 < unitSq B := by
  have := gsMaxSq_pos hB (h.n_pos.trans_eq (length_cols _).symm)
  unfold unitSq
  positivity

theorem gsMaxSq_le_unitSq (i : ℕ) : gsMaxSq (cols B) ≤ 4 ^ P.n * (4 ^ i * unitSq B) := by
  have G_pos : 0 < gsMaxSq (cols B) := gsMaxSq_pos hB (h.n_pos.trans_eq (length_cols _).symm)
  have n_pos : (1 : ℚ) ≤ P.n := mod_cast h.n_pos
  calc _ = 1 * 1 * gsMaxSq (cols B) := by ring
    _ ≤ 4 ^ i * P.n * gsMaxSq (cols B) := by gcongr; exact one_le_pow₀ (by norm_num)
    _ = _ := by rw [unitSq]; field_simp

include ha

theorem fine_phase (he : 0 < e) {S} (hS : Stage B S) :
    Fin' ans (phase P B e S) 20 (Sum.elim (fun S' => Stage B S' ∧ P.left e S' < P.left e S) (InL B)) := by
  have draw (k) : Fin' ans (gauss P S (P.width e S)) k (· ∈ listSpan ℤ (cols B)) :=
    fine_gauss ha hS.toBasis (h.width_pos he S) k
  refine Meets.step_bind (Fine.ite (fun _ => .last (draw _) fun y hy => by rintro _ ⟨⟩; exact hy) fun wide => ?_)
  refine .bind (Fine.mapA (a := 5) (by simpa using P.start_le) fun _ _ => draw 0).le_exp fun ys ⟨len, mem⟩ => ?_
  refine Meets.bind (c' := 0) (e' := 0)
    (fine_subphases h hB (by simp [len]) (fun y hy => (mem y hy).choose_spec.2) _) ?_
  rintro (l | x) hl
  · refine .step_bind (.step ?_)
    rcases next : P.next B S (independent (l.map (·.1))) with S' | x <;> rw [next]
    · obtain ⟨stage, halved⟩ := hS.next h.n_pos hB hl next
      exact ⟨stage, Par.left_lt (h.hi_pos he) h.n_pos (not_le.1 wide) halved⟩
    · rw [Par.next_eq_inr next]
      nofun
  · exact .pure hl

/-- The phases from the basis `S` on. -/
theorem fine_loop (he : 0 < e) {S} (hS : Stage B S) (few : P.left e S ≤ 3 * P.n) :
    Fin' ans (.loop (phase P B e) S) 24 (InL B) :=
  .loop (a := 2) (b := 20) (Stage B) (P.left e) (le_trans (by omega) P.rounds_le) hS fun _ => fine_phase h hB ha he

theorem fine_narrowCombine {t a R} (ht : Fin' ans t a (InL B)) (hR : 0 < R) :
    Fin' ans (narrowCombine P B t R) (a + 12) (InL B) :=
  have : NeZero P.q := ⟨h.q_ne⟩
  fine_via (fine_via ht two_sq_le (by omega) (fun _ => fine_narrow hB ha hR) nofun) P.M_le (by omega)
    (fun _ hl => (fine_combine h fun _ => id).imp fun _ made x hx => (made x hx).mem hB h.dvd hl) nofun

theorem fine_short (he : 0 < e) (hG : gsMaxSq (cols B) ≤ 4 ^ P.n * e) : Fin' ans (short P B e) 36 (InL B) :=
  fine_narrowCombine h hB ha (fine_loop h hB ha he (stage_cols h.n_pos hB) (h.left_le he hG)) (h.hi_pos he)

theorem fine_find (he : 0 < e) (hG : gsMaxSq (cols B) ≤ 4 ^ P.n * e) :
    Fin' ans (find P B e) 53 fun o => ∀ U ∈ o, Full B U ∧ ∀ u ∈ U, P02.normSq u ≤ P.len e := by
  refine .last (.mapA (a := 3) (b := 48) (by simpa using P.three_sq_le) fun _ _ =>
    fine_narrowCombine h hB ha (fine_short h hB ha he hG) (h.top_pos he)) fun r hr U hU =>
      ⟨.of_independent hU fun x hx => ?_,
        fun u hu => by simpa using (List.mem_filter.1 ((independent_spec hU).2.2 u hu)).2⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hx)
  obtain ⟨_, _, h⟩ := hr.2 (some y) (by simpa using hy)
  exact h y rfl

theorem fine_guess (i : ℕ) : Fin' ans (find P B (4 ^ i * unitSq B)) 53
    fun o => ∀ U ∈ o, Full B U ∧ ∀ u ∈ U, P02.normSq u ≤ P.len (4 ^ i * unitSq B) :=
  fine_find h hB ha (mul_pos (by positivity) (unitSq_pos h hB)) (gsMaxSq_le_unitSq h hB i)

theorem fine_guesses : Fin' ans (guesses P B) 57 fun o => ∀ v ∈ o, ∃ U, Full B U ∧ v = toFn U := by
  refine Meets.step_bind (Fine.last (.mapA (a := 2) (b := 53) (by simpa using le_trans (by omega) P.rounds_le)
    fun i _ => Meets.step_bind (fine_guess h hB ha i)) fun r hr v hv => ?_)
  obtain ⟨U, found, rfl⟩ := Option.mem_map.1 hv
  obtain ⟨_, mem, rfl⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨_, _, made⟩ := hr.2 _ mem
  exact ⟨U, (made U rfl).1, rfl⟩

theorem fine_reduced : Fin' ans (guesses P (reduced B)) 57 fun o => ∀ v ∈ o, ∃ U, Full B U ∧ v = toFn U := by
  have basis := basis_reduced hB
  refine (fine_guesses h basis.indep ha).imp fun o ho v hv => ?_
  obtain ⟨U, full, e⟩ := ho v hv
  exact ⟨U, ⟨full.indep, full.len, basis.spanZ_eq ▸ full.mem⟩, e⟩

end QL.MP13
