/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.GN08.Projected
import QL.Text.Alg.Loops.Intervals
import QL.Data.ZModule.Vectors

/-! # Slide reduction [GN08]: reduced bases, the potential, the local algorithms -/

public section

namespace QL.Slide

open Matrix Finset Submodule RatLat Alg

/-! ## Slide-reduced bases [GN08, Section 3.2], for every rank [MV13, Section 2]; the potential
The primal blocks begin at the multiples `c` of the block size `k` (the last one may be shorter), the dual blocks end
there. The factor is `1 + ε = 4/3`. -/

section
variable {n k a c e j : ℕ}

/-- The end of the primal block that contains the place `j`. -/
@[expose] def blockEnd (k n j : ℕ) : ℕ := min ((j / k + 1) * k) n

/-- The block of the rows `a, …, e - 1` is SVP-reduced. -/
@[expose] def Sharp (Γ : Matrix (Fin n) (Fin n) ℚ) (a e : ℕ) : Prop := ∀ z ≠ 0, gs Γ a ≤ quadZ (block Γ a (e - a)) z

/-- A vector whose coordinates from `a` on are integers, not all zero, and vanish from `e` on. -/
theorem Sharp.gs_le_quad {Γ : Matrix (Fin n) (Fin n) ℚ} {a e : ℕ} (h : Sharp Γ a e) (hΓ : Γ.PosDef) (he : e ≤ n)
    {w : Fin n → ℚ} {z : Fin n → ℤ} (same : ∀ l : Fin n, a ≤ l → w l = z l) {l : Fin n} (hl : a ≤ l) (ne : z l ≠ 0)
    (beyond : ∀ i : Fin n, e ≤ i → z i = 0) : gs Γ a ≤ quad Γ w := by
  have before : l < e := lt_of_not_ge fun le => ne (beyond l le)
  have fits : e - a + a ≤ n := by omega
  refine (h (fun i => z ((i.addNat a).castLE fits)) fun zero => ne ?_).trans
    (le_of_eq_of_le ?_ (quad_block_le hΓ fits (x := w) fun i hi => ?_))
  · exact (congrArg z (Fin.ext (by simp; omega))).trans (congrFun zero ⟨l - a, by omega⟩)
  · exact congrArg _ (funext fun i => (same _ (by simp)).symm)
  · rw [same i (by omega), beyond i (by omega), Int.cast_zero]

/-- The primal conditions, apart from size reduction. -/
@[expose] def IsPrimal (k : ℕ) (Γ : Matrix (Fin n) (Fin n) ℚ) : Prop := ∀ j < n, Sharp Γ j (blockEnd k n j)

/-- The block of `k` rows that ends at `c` is DSVP-reduced, by the test in line 6 of Algorithm 3. -/
@[expose] def DualSharp (k : ℕ) (Γ : Matrix (Fin n) (Fin n) ℚ) (c : ℕ) : Prop :=
  ∀ z ≠ 0, (gs Γ c)⁻¹ ≤ (4 / 3) ^ 2 * quadZ (block Γ (c + 1 - k) k)⁻¹ z

/-- [GN08, Definition 1], for `ε = 1/3` and the test in line 6 of Algorithm 3. -/
structure IsSlideReduced (k : ℕ) (Γ : Matrix (Fin n) (Fin n) ℚ) : Prop where
  size : IsSizeReduced Γ
  primal : IsPrimal k Γ
  dual : ∀ c < n, k ∣ c → 0 < c → DualSharp k Γ c

theorem lt_blockEnd (hk : 0 < k) (hj : j < n) : j < blockEnd k n j :=
  lt_min (mul_comm k _ ▸ Nat.lt_mul_div_succ j hk) hj

theorem succ_lt_blockEnd (hk : 0 < k) (hj : j + 1 < n) (inside : ¬k ∣ j + 1) : j + 1 < blockEnd k n j :=
  lt_min (lt_of_le_of_ne (mul_comm k _ ▸ Nat.lt_mul_div_succ j hk) fun e => inside (e ▸ dvd_mul_left ..)) hj

theorem blockEnd_le : blockEnd k n j ≤ n := min_le_right ..

theorem blockEnd_eq (hd : k ∣ c) (le : c ≤ j) (lt : j < c + k) : blockEnd k n j = min (c + k) n := by
  obtain ⟨i, rfl⟩ := hd
  rw [blockEnd, Nat.div_eq_of_lt_le (by rwa [mul_comm]) (by rwa [add_one_mul, mul_comm]), add_one_mul, mul_comm]

/-! ### SVP-reduced blocks and flags -/

variable {Q : Matrix (Fin n) (Fin n) ℚ} {B B' : Matrix (Fin n) (Fin n) ℤ}

theorem sharp_iff (hQ : Q.PosDef) (hB : B.det ≠ 0) (le : a ≤ e) (he : e ≤ n) : Sharp (rowsGram Q B) a e ↔
    ∀ x ∈ flag B.row e, x ∉ flag B.row a → gs (rowsGram Q B) a ≤ distSq Q (flag B.row a) x := by
  have fits : e - a + a ≤ n := by omega
  refine ⟨fun h x hx out => ?_, fun h z ne => ?_⟩
  · obtain ⟨z, eq, mem⟩ := exists_quadZ_block hQ hB fits (x := x) (by rwa [Nat.sub_add_cancel le])
    exact eq ▸ h z (mt mem out)
  · have pos := quadZ_pos (posDef_block (posDef_rowsGram hQ hB) a _) ne
    rw [quadZ_block hQ hB fits] at pos ⊢
    exact h _ (mem_flag_row.2 ⟨_, fun l hl => shift_mulVec_outside z (.inr (by omega)), rfl⟩)
      fun mem => pos.ne' (distSq_of_mem hQ mem)

/-- The property depends on three terms of the flag only. -/
theorem Sharp.congr (h : Sharp (rowsGram Q B) a e) (hQ : Q.PosDef) (hB : B.det ≠ 0) (hB' : B'.det ≠ 0) (lt : a < e)
    (he : e ≤ n) (same : ∀ i ∈ [a, a + 1, e], flag B'.row i = flag B.row i) : Sharp (rowsGram Q B') a e := by
  rw [sharp_iff hQ hB' lt.le he, gramSchmidtVector_congr hQ hB hB' (by omega) (same _ (by simp)) (same _ (by simp)),
    same a (by simp), same e (by simp)]
  exact (sharp_iff hQ hB lt.le he).1 h

theorem sharp_succ (hQ : Q.PosDef) (h : a < n) : Sharp Q a (a + 1) := by
  rw [Sharp, Nat.add_sub_cancel_left]
  intro z ne
  have block := posDef_block hQ a 1
  refine (gsSq_block hQ (m := 1) (by omega) 0).ge.trans (gsSq_le_quad block ?_ (by simp))
  exact fun zero => ne (funext fun i => Subsingleton.elim i 0 ▸ zero)

/-- In an SVP-reduced block the second vector has no shorter projection than the first. -/
theorem Sharp.le_gs_swap {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ} {i : Fin n} (h : Sharp Q i e) (hQ : Q.PosDef)
    (lt : i + 1 < e) (he : e ≤ n + 1) : gs Q i ≤ gs (Q.submatrix (nbSwap i) (nbSwap i)) i := by
  let S := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).submatrix (nbSwap i) id
  have gram : Q.submatrix (nbSwap i) (nbSwap i) = rowsGram Q S := by
    ext
    simp [rowsGram_eq, S, mul_apply, one_apply]
  have det : S.det ≠ 0 := by simp [S, det_permute]
  have flags : flag S.row i = unitFlag (n + 1) i := by
    rw [unitFlag, flag, flag]
    exact congrArg _
      (Set.image_congr fun j (hj : j.val < i.val) => congrArg (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).row
      (Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne hj.ne) (Fin.ne_of_val_ne (by simp; omega))))
  have swapped := gs_eq_distSq hQ det i.castSucc
  rw [← rowsGram_one Q, sharp_iff hQ (by simp) (by omega) he, rowsGram_one] at h
  rw [gram, show gs _ i = _ from swapped, Fin.val_castSucc, flags]
  refine h _ (Submodule.subset_span ⟨i.succ, lt, congrArg _ (Equiv.swap_apply_left ..).symm⟩)
    fun mem => ?_
  exact (gs_pos (posDef_rowsGram hQ det) _).ne' (swapped.trans (distSq_of_mem hQ (flags ▸ mem)))

/-! ### The potential -/

/-- `P(B)`, the product of the determinants at the places where two primal blocks meet. -/
@[expose] def potential (k : ℕ) (Γ : Matrix (Fin n) (Fin n) ℚ) : ℚ := ∏ c ∈ range n with k ∣ c, vol Γ c

variable {Γ Γ' : Matrix (Fin n) (Fin n) ℚ}

theorem potential_pos (hΓ : Γ.PosDef) : 0 < potential k Γ := prod_pos fun c _ => vol_pos hΓ c

theorem potential_le (hΓ' : Γ'.PosDef) (le : ∀ c < n, k ∣ c → vol Γ' c ≤ vol Γ c) : potential k Γ' ≤ potential k Γ :=
  prod_le_prod₀ (fun c _ => (vol_pos hΓ' c).le) fun c hc => by simp at hc; exact le c hc.1 hc.2

theorem potential_drop (hΓ' : Γ'.PosDef) (le : ∀ c < n, k ∣ c → vol Γ' c ≤ vol Γ c) (hc : c < n) (hd : k ∣ c)
    (drop : 4 * vol Γ' c ≤ 3 * vol Γ c) : 4 * potential k Γ' ≤ 3 * potential k Γ := by
  have mem : c ∈ (range n).filter (k ∣ ·) := by simpa using ⟨hc, hd⟩
  rw [potential, potential, ← mul_prod_erase _ _ mem, ← mul_prod_erase _ _ mem, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul drop (prod_le_prod₀ (fun i _ => (vol_pos hΓ' i).le) fun i hi => ?_)
    (prod_nonneg fun i _ => (vol_pos hΓ' i).le) (by linarith [vol_pos hΓ' c])
  simp at hi
  exact le i hi.2.1 hi.2.2

variable {G : Matrix (Fin n) (Fin n) ℤ} (hG : (ratM G).PosDef)
include hG

/-- In an LLL-reduced basis the Gram-Schmidt vectors are short. -/
theorem gsSq_le_of_isLLL (hB : IsUnit B.det) (h : IsLLL (rowsGram (ratM G) B)) (i : Fin n) :
    gsSq (rowsGram (ratM G) B) i ≤ 2 ^ n * G.det := by
  obtain _ | n := n
  · exact i.elim0
  have hp := posDef_rowsGram hG hB.ne_zero
  have e := vol_self hp
  rw [vol_succ, gs, dite_eq_left n.lt_succ_self, det_rowsGram hB, det_map_ringHom, eq_intCast] at e
  refine (h.gsSq_le hp i.le_last).trans (mul_le_mul (pow_le_pow_right₀ one_le_two (by simp; omega)) ?_
    (gsSq_pos hp _).le (by positivity))
  exact e ▸ le_mul_of_one_le_left (gsSq_pos hp _).le (one_le_vol hG hB.ne_zero n.le_succ)

theorem one_le_potential (hB : B.det ≠ 0) : 1 ≤ potential k (rowsGram (ratM G) B) :=
  prod_const_one.ge.trans (prod_le_prod₀ (fun _ _ => zero_le_one) fun c hc =>
    one_le_vol hG hB (by simp at hc; exact hc.1.le))

/-- If the primal conditions hold, LLL keeps them, or it makes a special swap between two primal blocks. -/
theorem IsPrimal.lllBasis (hk : 0 < k) (h : IsPrimal k (ratM G)) :
    IsPrimal k (rowsGram (ratM G) (lllBasis G)) ∨
      4 * potential k (rowsGram (ratM G) (lllBasis G)) ≤ 3 * potential k (ratM G) := by
  obtain _ | n := n
  · exact .inl nofun
  refine (lllBasis_induction hG (P := fun Δ => IsPrimal k Δ ∧ potential k Δ ≤ potential k (ratM G) ∨
    4 * potential k Δ ≤ 3 * potential k (ratM G)) (.inl ⟨h, le_rfl⟩) (fun Δ N pos lower diag old => ?_)
      fun Δ i pos viol old => ?_).imp_left And.left
  · have unit : IsUnit N.det := by simp [det_of_isLowerTriangular N fun i j lt => lower i j lt, diag]
    have flags (i) (hi : i ≤ n + 1) : flag N.row i = unitFlag (n + 1) i := by
      simpa using flagAt_mul pos unit (B := 1) (by simp) hi fun i j lt le => lower i j (lt.trans_le le)
    have same : potential k (rowsGram Δ N) = potential k Δ := prod_congr rfl fun c hc => by
      simpa [rowsGram_one] using
        vol_congr pos (by simp) unit.ne_zero (by simp at hc; omega) (flags c (by simp at hc; omega))
    rw [same]
    refine old.imp_left (And.imp_left fun primal j hj => ?_)
    have := blockEnd_le (k := k) (n := n + 1) (j := j)
    exact Sharp.congr (B := 1) (by simpa [rowsGram_one] using primal j hj) pos (by simp) unit.ne_zero
      (lt_blockEnd hk hj) this
      fun i hi => flags i (by simp at hi; omega)
  · have pos' := pos.submatrix (nbSwap i).injective
    have first := gsSq_nbSwap pos.isSymm (gsSq_ne_zero pos) i
    have other (c) (hc : c ≤ n + 1) (ne : c ≠ i + 1) : vol (Δ.submatrix (nbSwap i) (nbSwap i)) c = vol Δ c := by
      rw [← det_lead_eq pos hc, ← det_lead_eq pos' hc, det_lead_nbSwap Δ i hc ne]
    have shorter : 4 * gs (Δ.submatrix (nbSwap i) (nbSwap i)) i < 3 * gs Δ i := by
      rw [gs, gs, dite_eq_left (by omega), dite_eq_left (by omega)]
      unfold ViolatesLovasz at viol
      exact (congrArg _ first).trans_lt (by change _ < 3 * gsSq Δ i.castSucc; linarith)
    have drop : 4 * vol (Δ.submatrix (nbSwap i) (nbSwap i)) (i + 1) ≤ 3 * vol Δ (i + 1) := by
      rw [vol_succ, vol_succ, other i (by omega) (by omega), mul_left_comm, mul_left_comm 3]
      exact mul_le_mul_of_nonneg_left shorter.le (vol_pos pos i).le
    have le (c) (hc : c < n + 1) (_ : k ∣ c) : vol (Δ.submatrix (nbSwap i) (nbSwap i)) c ≤ vol Δ c :=
      (eq_or_ne c (i + 1)).elim (fun e => by rw [e]; linarith [vol_pos pos' (i + 1)]) fun ne => (other c hc.le ne).le
    refine .inr (old.elim (fun ⟨primal, below⟩ => ?_) fun below => by linarith [potential_le pos' le])
    have special : k ∣ i + 1 := by_contra fun inside => by
      linarith [(primal i (by omega)).le_gs_swap pos (succ_lt_blockEnd hk (by omega) inside) blockEnd_le, gs_pos pos i]
    linarith [potential_drop pos' le (by omega) special drop]

end

/-! ## The local algorithms of slide reduction [GN08, Theorems 4 and 5] -/

variable {n k a c e : ℕ} {Q Γ : Matrix (Fin n) (Fin n) ℚ} {B B' : Matrix (Fin n) (Fin n) ℤ} {C : ℚ}

/-- The queries to an SVP oracle in dimension at most `k`. -/
@[expose] def Admissible (k : ℕ) (q : formSig.Query) : Prop := 1 ≤ q.1 ∧ q.1 ≤ k ∧ q.2.PosDef

/-- A bound for the coefficients of a shortest vector. -/
@[expose] noncomputable def coeffBound (P : Matrix (Fin k) (Fin k) ℚ) : ℕ := ⌈P⁻¹.trace * P.trace⌉₊

theorem Shortest.natAbs_le {P : Matrix (Fin k) (Fin k) ℚ} {α : Fin k → ℤ} (h : Shortest ⟨k, P⟩ α) (hP : P.PosDef)
    (i : Fin k) : (α i).natAbs ≤ coeffBound P := by
  have short : quadZ P α ≤ P i i :=
    (h.2 (Pi.single i 1) (by simp)).trans_eq (by simp [quadZ, quad_apply, castVec_single])
  refine Nat.cast_le.1 (le_trans ?_ (Nat.le_ceil _))
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact abs_intCast_le_mul hP (hP.inv.posSemidef.diag_le_trace i) (short.trans (hP.posSemidef.diag_le_trace i))

/-! ### HKZ reduction of a block -/

/-- A basis with short vectors and short Gram-Schmidt vectors. -/
structure Tame (Q : Matrix (Fin n) (Fin n) ℚ) (B : Matrix (Fin n) (Fin n) ℤ) (C : ℚ) : Prop where
  unit : IsUnit B.det
  low : Each (distSq Q · · ≤ C) ⊥ (List.ofFn B.row)
  short : ∀ x ∈ List.ofFn B.row, quadZ Q x ≤ (n + 1) * C

variable (a e B B') in
/-- The lattices of the first `i` rows agree, except for the places inside the block. -/
@[expose] def SameOutside : Prop := ∀ i, i ≤ a ∨ e ≤ i → flag B'.row i = flag B.row i

variable (Q) in
/-- The state holds a basis with the property `P`, and its GSO. -/
@[expose] def Keeps (P : Matrix (Fin n) (Fin n) ℤ → Prop) (s : LLL.Data n ℚ) : Prop := ∃ B, s = gso Q B ∧ P B

section
variable {P P' : Matrix (Fin n) (Fin n) ℤ → Prop} {s : LLL.Data n ℚ}

theorem Keeps.eq (h : Keeps Q P s) : s = gso Q s.b := by
  obtain ⟨_, rfl, -⟩ := h
  rfl

theorem Keeps.holds (h : Keeps Q P s) : P s.b := by
  obtain ⟨_, rfl, holds⟩ := h
  exact holds

theorem Keeps.imp (h : Keeps Q P s) (le : ∀ B, P B → P' B) : Keeps Q P' s :=
  Exists.imp (fun B => And.imp_right (le B)) h

theorem Keeps.form (h : Keeps Q P s) (pos : (rowsGram Q s.b).PosDef) :
    innerMu s a k * diagonal (innerSq s a k) * (innerMu s a k)ᵀ = block (rowsGram Q s.b) a k := by
  obtain ⟨_, rfl, -⟩ := h
  exact inner_form pos

theorem Keeps.getD (h : Keeps Q P s) : (List.ofFn s.B).getD a 1 = gs (rowsGram Q s.b) a := by
  obtain ⟨_, rfl, -⟩ := h
  exact getD_gso a

end

variable (hQ : Q.PosDef)
include hQ

/-- [GN08, Lemma 2], the input of ProjectedLLL in line 4 of Algorithm 2. -/
theorem Tame.insertable (h : Tame Q B C) (lt : a < e) (he : e ≤ n) {α : Fin (e - a) → ℤ} (ne : α ≠ 0)
    (shorter : quadZ (block (rowsGram Q B) a (e - a)) α < gs (rowsGram Q B) a) :
    Insertable Q (flag B.row e) ((List.ofFn B.row).take a) C ((n + 1) * C + quadZ Q ((shift n (e - a) a *ᵥ α) ᵥ* B))
      (quadZ (block (rowsGram Q B) a (e - a)) α)
      ((shift n (e - a) a *ᵥ α) ᵥ* B :: ((List.ofFn B.row).take e).drop a) := by
  have det := h.unit.ne_zero
  have dist := quadZ_block hQ det (show e - a + a ≤ n by omega) α
  have pos := quadZ_pos (posDef_block (posDef_rowsGram hQ det) a _) ne
  have mem : (shift n (e - a) a *ᵥ α) ᵥ* B ∈ flag B.row e :=
    mem_flag_row.2 ⟨_, fun l hl => shift_mulVec_outside α (.inr (by omega)), rfl⟩
  have first : gs (rowsGram Q B) a ≤ C := by
    have low := each_iff.1 h.low a (by simp; omega)
    rw [bot_sup_eq, List.getElem_ofFn, listSpan_take] at low
    exact (gs_eq_distSq hQ det ⟨a, lt.trans_le he⟩).trans_le low
  have C_nonneg : 0 ≤ C := (gs_pos (posDef_rowsGram hQ det) a).le.trans first
  have free := free_ofFn hQ det
  have low := h.low
  have short := h.short
  simp only [← listSpan_take] at *
  generalize (shift n (e - a) a *ᵥ α) ᵥ* B = v at *
  generalize List.ofFn B.row = b at *
  have split : b.take a ++ (b.take e).drop a = b.take e := by
    rw [show b.take a = (b.take e).take a by rw [List.take_take, min_eq_left lt.le], List.take_append_drop]
  rw [← b.take_append_drop e, ← split, each_append, each_append] at low
  rw [← b.take_append_drop a] at free
  have norm_nonneg : 0 ≤ quadZ Q v := Matrix.PosSemidef.quad_nonneg hQ.posSemidef _
  refine ⟨(each_append.1 free).1, ?_, each_append.2 ⟨low.1.1, ?_, ?_⟩, by simpa [← dist] using pos.ne', nofun, ?_⟩
  · rw [listSpan_cons, sup_left_comm, ← listSpan_append, split, sup_eq_right, span_singleton_le_iff_mem]
    exact mem
  · simpa [← dist] using shorter.le.trans first
  · exact low.1.2.mono (fun le near => (distSq_anti hQ le).trans near) le_sup_left
  · refine List.forall_mem_cons.2 ⟨le_add_of_nonneg_left (by positivity), fun x hx => ?_⟩
    exact (short x (List.mem_of_mem_take (List.mem_of_mem_drop hx))).trans (le_add_of_nonneg_right norm_nonneg)

theorem Tame.mem_take (h : Tame Q B C) (ha : a ≤ n) {x}
    (zero : distSq Q (listSpan ℤ ((List.ofFn B.row).take a)) x = 0) : x ∈ listSpan ℤ ((List.ofFn B.row).take a) := by
  rw [listSpan_take] at zero ⊢
  exact mem_flagAt_of_distSq hQ h.unit ha zero

/-- Line 5 of Algorithm 2. -/
private theorem Tame.store (h : Tame Q B C) (lt : a < e) (he : e ≤ n) {m : ℚ} {front : List (Fin n → ℤ)}
    (out : Inserted Q (flag B.row e) ((List.ofFn B.row).take a) C m front)
    (hB' : B' = of fun i : Fin n => (front ++ (List.ofFn B.row).drop e).getD i 0) :
    Tame Q B' C ∧ SameOutside a e B B' ∧ gs (rowsGram Q B') a ≤ m := by
  have len : front.length = e := by rw [← out.free.finrank_listSpan hQ, out.span, finrank_flagAt hQ h.unit.ne_zero he]
  have rows : List.ofFn B'.row = front ++ (List.ofFn B.row).drop e := by
    subst hB'
    refine List.ext_getElem (by simp [len, he]) fun i hi hi' => ?_
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ hi'
  obtain ⟨v, split, short, first⟩ := out.new
  have head : ((List.ofFn B.row).take a).length = a := by simp; omega
  have same : SameOutside a e B B' := by
    rintro i (le | le) <;> rw [← listSpan_take, rows]
    · rw [split, List.append_assoc, List.take_append_of_le_length (by omega), List.take_take, min_eq_left le,
        listSpan_take]
    · rw [List.take_append, List.take_of_length_le (by omega), listSpan_append, out.span, len, ← listSpan_take,
        ← listSpan_append, ← List.take_add, Nat.add_sub_cancel' le, listSpan_take]
  have unit : IsUnit B'.det := flag_row_eq_top_iff.1 ((same n (.inr he)).trans (flag_row_eq_top_iff.2 h.unit))
  have low := h.low
  rw [← List.take_append_drop e (List.ofFn B.row), each_append, listSpan_take] at low
  refine ⟨⟨unit, rows ▸ each_append.2 ⟨out.low, out.span ▸ low.2⟩, ?_⟩, same, ?_⟩
  · rw [rows, split]
    exact List.forall_mem_append.2 ⟨List.forall_mem_append.2
      ⟨fun x hx => h.short x (List.mem_of_mem_take hx), short⟩, fun x hx => h.short x (List.mem_of_mem_drop hx)⟩
  · rw [gs_eq_distSq hQ unit.ne_zero ⟨a, lt.trans_le he⟩, same a (.inl le_rfl), ← listSpan_take]
    refine first _ ?_
    have place : (List.ofFn B'.row)[a]? = some (B' ⟨a, lt.trans_le he⟩) := by
      rw [List.getElem?_ofFn, dite_eq_left (lt.trans_le he)]
      rfl
    rw [rows, List.getElem?_append_left (by omega), split, List.getElem?_append_right head.le, head,
      Nat.sub_self] at place
    rwa [List.head?_eq_getElem?]

variable (int : ∀ N : Submodule ℤ (Fin n → ℤ), 1 ≤ detSq Q N)
include int

/-- Lines 4 and 5 of Algorithm 2. -/
theorem Tame.stored {S : Interface} {ans : AllowedAnswers S} (h : Tame Q B C) (lt : a < e) (he : e ≤ n) {m : ℚ}
    {v family} (input : Insertable Q (flag B.row e) ((List.ofFn B.row).take a) C ((n + 1) * C + quadZ Q v) m family) :
    Sure ans (projectedLLL Q ((List.ofFn B.row).take a) family) fun front =>
      ∀ B', B' = (of fun i : Fin n => (front ++ (List.ofFn B.row).drop e).getD i 0) →
        Tame Q B' C ∧ SameOutside a e B B' ∧ gs (rowsGram Q B') a ≤ m :=
  (sure_projectedLLL hQ int (le_add_of_nonneg_right (Matrix.PosSemidef.quad_nonneg hQ.posSemidef _))
    (fun _ _ => h.mem_take hQ (by omega)) input).mono
    fun _ out _ => h.store hQ lt he out

theorem abides_svpReduce (h : Tame Q B C) (lt : a < e) (he : e ≤ n) (fits : e - a ≤ k) :
    Abides Shortest (Admissible k) (svpReduce Q e a (gso Q B)) (Keeps Q fun B' =>
      Tame Q B' C ∧ SameOutside a e B B' ∧ Sharp (rowsGram Q B') a e ∧ (Sharp (rowsGram Q B) a e → B' = B)) := by
  have pos := posDef_rowsGram hQ h.unit.ne_zero
  refine .step_bind (.step_bind ?_)
  rw [inner_form pos, getD_gso, gso_b]
  refine .ask ⟨Nat.sub_pos_of_lt lt, fits, posDef_block pos ..⟩ fun α ⟨ne, least⟩ =>
    .step_bind (.ite (fun test => ?_) fun test => .pure ⟨B, rfl, ?_⟩)
  · have shorter := of_decide_eq_true test
    refine .bind (h.stored hQ int lt he (h.insertable hQ lt he ne shorter)).abides fun front out =>
      .step ⟨_, rfl, ?_⟩
    obtain ⟨tame, same, first⟩ := out _ rfl
    refine ⟨tame, same, ?_, fun sharp => (shorter.not_ge (sharp α ne)).elim⟩
    rw [sharp_iff hQ tame.unit.ne_zero lt.le he, same a (.inl le_rfl), same e (.inr le_rfl)]
    intro x hx out
    obtain ⟨z, eq, mem⟩ := exists_quadZ_block hQ h.unit.ne_zero (m := e - a) (a := a) (x := x) (by omega)
      (by rwa [Nat.sub_add_cancel lt.le])
    exact first.trans (eq ▸ least z (mt mem out))
  · exact ⟨h, fun _ _ => rfl, fun z hz => (not_lt.1 (by simpa using test)).trans (least z hz), fun _ => rfl⟩

variable (Q C c e B) in
/-- The state of Algorithm 2 before the round `a`. -/
structure Hkz (a : ℕ) (B' : Matrix (Fin n) (Fin n) ℤ) : Prop where
  tame : Tame Q B' C
  same : SameOutside c e B B'
  sharp : ∀ j, c ≤ j → j < a → Sharp (rowsGram Q B') j e
  fixed : (∀ j, c ≤ j → j < e → Sharp (rowsGram Q B) j e) → B' = B

omit hQ int in
theorem Tame.hkz (h : Tame Q B C) : Hkz c e Q B C c B := ⟨h, fun _ _ => rfl, fun _ le lt => by omega, fun _ => rfl⟩

theorem Keeps.next {s} (kept : Keeps Q (Hkz c e Q B C a) s) (le : c ≤ a) (lt : a < e) (he : e ≤ n)
    (fits : e ≤ c + k) : Abides Shortest (Admissible k) (svpReduce Q e a s) (Keeps Q (Hkz c e Q B C (a + 1))) := by
  obtain ⟨B', rfl, h⟩ := kept
  exact (abides_svpReduce hQ int h.tame lt he (by omega)).imp fun _ new => new.imp fun _ ⟨tame, same, sharp, fixed⟩ => {
    tame
    same i hi := (same i (by omega)).trans (h.same i hi)
    sharp j hj hj' := (Nat.lt_succ_iff_lt_or_eq.1 hj').elim (fun lt' => (h.sharp j hj lt').congr hQ h.tame.unit.ne_zero
      tame.unit.ne_zero (by omega) he fun i hi => same i (by simp at hi; omega)) (· ▸ sharp)
    fixed all := (fixed (h.fixed all ▸ all a le lt)).trans (h.fixed all) }

/-- [GN08, Theorem 4], the output; size reduction is left to line 5 of Algorithm 1. -/
theorem abides_hkzReduce (h : Tame Q B C) (lt : c < e) (he : e ≤ n) (fits : e ≤ c + k) :
    Abides Shortest (Admissible k) (hkzReduce Q c e (gso Q B)) (Keeps Q (Hkz c e Q B C e)) := by
  refine (Abides.forRange' (fun a => Keeps Q (Hkz c e Q B C a)) ⟨B, rfl, h.hkz⟩ fun a le lt' _ h' =>
    h'.next hQ int le (by omega) he fits).imp fun _ last => last.imp fun B' h' =>
      { h' with sharp := fun j hj hj' => ?_ }
  rcases lt_or_ge j (e - 1) with lt' | ge
  · exact h'.sharp j hj (by omega)
  · exact (show j + 1 = e by omega) ▸ sharp_succ (posDef_rowsGram hQ h'.tame.unit.ne_zero) (by omega)

/-! ### DSVP reduction of a block -/

omit hQ int

variable {α : Fin k → ℤ} {A : ℕ} {S : Interface} {ans : AllowedAnswers S}

variable (α A) in
/-- The state of Algorithm 3 after the pairs in `u`: the invariant of [GN08, Lemma 4] and, in place of Lemma 5, a factor
`2A + 2` for each pair; `A` bounds the coefficients `α_i`. -/
structure Merged (u : List (Fin k × Fin k)) (s : (Fin k → ℤ) × Matrix (Fin k) (Fin k) ℤ) : Prop where
  unit : IsUnit s.2.det
  image : s.2 *ᵥ α = s.1
  zero : ∀ p ∈ u, s.1 p.2 = 0
  coeff_le : ∀ i, (s.1 i).natAbs ≤ A
  entry_le : ∀ i j, (s.2 i j).natAbs ≤ (2 * A + 2) ^ u.length

theorem merged_start (hA : ∀ i, (α i).natAbs ≤ A) : Merged α A [] (α, 1) :=
  ⟨by simp, one_mulVec _, nofun, hA, fun i j => by simp [one_apply]; split <;> simp⟩

private theorem xgcd_mul {c : ℕ} (hc : 0 < c) (x y : ℕ) : (c * x).xgcd (c * y) = x.xgcd y := by
  induction x using Nat.strong_induction_on generalizing y with
  | _ x ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · simp [Nat.xgcd]
    rw [Nat.xgcd_eq hx, Nat.xgcd_eq (mul_ne_zero hc.ne' hx), Nat.mul_mod_mul_left, ih _ (Nat.mod_lt y hx.bot_lt),
      Nat.mul_div_mul_left _ _ hc]

/-- Line 11 of Algorithm 3: `|u|, |w| ≤ max (1, |y|/d, |x|/d)`. -/
private theorem natAbs_gcdAB_le {x y : ℤ} (ne : x.gcd y ≠ 0) :
    (x.gcdA y).natAbs ≤ max 1 (y.natAbs / x.gcd y) ∧ (x.gcdB y).natAbs ≤ max 1 (x.natAbs / x.gcd y) := by
  have same : (x.gcdA y).natAbs = (x.natAbs.gcdA y.natAbs).natAbs ∧
      (x.gcdB y).natAbs = (x.natAbs.gcdB y.natAbs).natAbs := by
    cases x <;> cases y <;> simp [Int.gcdA, Int.gcdB]
  have reduced := xgcd_mul ne.bot_lt (x.natAbs / x.gcd y) (y.natAbs / x.gcd y)
  rw [Nat.mul_div_cancel' (Int.gcd_dvd_natAbs_left ..), Nat.mul_div_cancel' (Int.gcd_dvd_natAbs_right ..)] at reduced
  rw [same.1, same.2, Nat.gcdA, Nat.gcdB, reduced, max_comm, max_comm 1]
  exact Nat.natAbs_gcdA_gcdB ..

/-- The two new rows generate the two old ones. -/
private theorem isUnit_det_updateRows {M : Matrix (Fin k) (Fin k) ℤ} (hM : IsUnit M.det) {q r : Fin k} (ne : q ≠ r)
    {x y u w : ℤ} (one : x * u + y * w = 1) :
    IsUnit ((M.updateRow q (u • M q + w • M r)).updateRow r (y • M q - x • M r)).det := by
  let E : Matrix (Fin k) (Fin k) ℤ :=
    ((1 : Matrix _ _ ℤ).updateRow q (x • Pi.single q 1 + w • Pi.single r 1)).updateRow r
    (y • Pi.single q 1 - u • Pi.single r 1)
  have back : E * (M.updateRow q (u • M q + w • M r)).updateRow r (y • M q - x • M r) = M := by
    simp only [E, updateRow_mul, Matrix.one_mul, add_vecMul, sub_vecMul, smul_vecMul, single_one_vecMul]
    ext i j
    simp only [updateRow_apply, row, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ne, ite_true, ite_false]
    split_ifs with hr hq
    · rw [hr]
      linear_combination M r j * one
    · rw [hq]
      linear_combination M q j * one
    · rfl
  exact isUnit_of_mul_isUnit_right (det_mul E _ ▸ back.symm ▸ hM)

theorem Merged.next {u p s} (h : Merged α A u s) (ne : p.1 ≠ p.2) (fresh : ∀ p' ∈ u, p'.2 ≠ p.1) :
    Sure ans (merge p s) (Merged α A (u ++ [p])) := by
  obtain ⟨q, r⟩ := p
  obtain ⟨v, M⟩ := s
  have grow : (2 * A + 2) ^ u.length ≤ (2 * A + 2) ^ (u ++ [(q, r)]).length := Nat.pow_le_pow_right (by omega) (by simp)
  walk [merge] <;> rename_i test
  · exact { h with
      zero := List.forall_mem_append.2 ⟨h.zero, by simpa using (of_decide_eq_true test).2⟩
      entry_le i j := (h.entry_le i j).trans grow }
  have d_ne : ((v q).gcd (v r) : ℤ) ≠ 0 := by simpa [Int.gcd_eq_zero_iff] using test
  have first := Int.ediv_mul_cancel (Int.gcd_dvd_left (v q) (v r))
  have second := Int.ediv_mul_cancel (Int.gcd_dvd_right (v q) (v r))
  have bezout := Int.gcd_eq_gcd_ab (v q) (v r)
  have one : v q / (v q).gcd (v r) * (v q).gcdA (v r) + v r / (v q).gcd (v r) * (v q).gcdB (v r) = 1 :=
    mul_right_cancel₀ d_ne (by linear_combination (v q).gcdA (v r) * first + (v q).gcdB (v r) * second - bezout)
  have quotient (i) : max 1 ((v i).natAbs / (v q).gcd (v r)) ≤ A + 1 :=
    max_le (by omega) ((Nat.div_le_self ..).trans ((h.coeff_le i).trans A.le_succ))
  have small := (natAbs_gcdAB_le (mod_cast d_ne)).imp (·.trans (quotient r)) (·.trans (quotient q))
  have quot (i) : (v i / (v q).gcd (v r)).natAbs ≤ A + 1 :=
    (Int.natAbs_ediv_le_natAbs ..).trans ((h.coeff_le i).trans A.le_succ)
  have gcd_le : (v q).gcd (v r) ≤ A := (eq_or_ne (v q) 0).elim (fun zero => by simpa [zero] using h.coeff_le r)
    fun ne => (Int.gcd_le_natAbs_left _ ne).trans (h.coeff_le q)
  have row (i) : M i ⬝ᵥ α = v i := congrFun h.image i
  refine ⟨isUnit_det_updateRows h.unit ne one, ?_, List.forall_mem_append.2 ⟨fun p hp => ?_, by simp⟩, fun i => ?_,
    fun i j => ?_⟩
  · simp only [updateRow_mulVec, h.image, add_dotProduct, sub_dotProduct, smul_dotProduct, row, smul_eq_mul]
    congr 2 <;> [linear_combination -bezout; skip]
    exact mul_right_cancel₀ d_ne (by linear_combination v q * second - v r * first)
  · simp [Function.update_apply, fresh p hp, show v p.2 = 0 from h.zero p hp]
  · simp only [Function.update_apply]
    split_ifs with _ _
    exacts [A.zero_le, gcd_le, h.coeff_le i]
  · have comb {s t : ℤ} (hs : s.natAbs ≤ A + 1) (ht : t.natAbs ≤ A + 1) :
        (s * M q j).natAbs + (t * M r j).natAbs ≤ (2 * A + 2) ^ (u ++ [(q, r)]).length := by
      rw [List.length_append, List.length_singleton, pow_succ, Int.natAbs_mul, Int.natAbs_mul]
      calc _ ≤ (A + 1) * (2 * A + 2) ^ u.length + (A + 1) * (2 * A + 2) ^ u.length :=
            Nat.add_le_add (Nat.mul_le_mul hs (h.entry_le q j)) (Nat.mul_le_mul ht (h.entry_le r j))
        _ = _ := by ring
    simp only [updateRow_apply]
    split_ifs with _ _
    exacts [(Int.natAbs_sub_le ..).trans (comb (quot r) (quot q)), (Int.natAbs_add_le ..).trans (comb small.1 small.2),
      (h.entry_le i j).trans grow]

theorem mergeOrder_pairwise : (mergeOrder k).Pairwise fun p p' => p.2 ≠ p'.1 := by
  have key {t t' : ℕ} (le : t ≤ t') {p p' : Fin k × Fin k} (hp : 2 ^ (t + 1) ∣ p.1.val ∧ p.2.val = p.1 + 2 ^ t)
      (hp' : 2 ^ (t' + 1) ∣ p'.1.val) : p.2 ≠ p'.1 := fun e => by
    have : 2 ^ (t + 1) ∣ p.1.val + 2 ^ t := hp.2 ▸ e ▸ (pow_dvd_pow 2 (by omega)).trans hp'
    exact (Nat.pow_lt_pow_succ one_lt_two).not_ge (Nat.le_of_dvd (by positivity) ((Nat.dvd_add_right hp.1).1 this))
  refine List.pairwise_flatMap.2 ⟨fun t _ => List.pairwise_of_forall_mem_list fun p hp p' hp' => ?_,
    List.pairwise_lt_range.imp fun lt p hp p' hp' => ?_⟩
  all_goals simp only [List.mem_filter, decide_eq_true_eq] at hp hp'
  exacts [key le_rfl hp.2 hp'.2.1, key lt.le hp.2 hp'.2.1]

theorem ne_of_mem_mergeOrder {p} (h : p ∈ mergeOrder k) : p.1 ≠ p.2 := fun e => by
  simp only [mergeOrder, List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨t, -, -, -, h⟩ := h
  have := Nat.two_pow_pos t
  omega

theorem exists_mem_mergeOrder {i : Fin k} (h : i.val ≠ 0) : ∃ p ∈ mergeOrder k, p.2 = i := by
  obtain ⟨t, m, ⟨l, rfl⟩, e⟩ := Nat.exists_eq_two_pow_mul_odd h
  have split : i.val = 2 ^ (t + 1) * l + 2 ^ t := by rw [e]; ring
  have := Nat.two_pow_pos t
  refine ⟨(⟨2 ^ (t + 1) * l, by omega⟩, i), List.mem_flatMap.2 ⟨t, ?_, by simpa using split⟩, rfl⟩
  exact List.mem_range.2 ((Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega))

theorem Merged.step {u p v s} (split : mergeOrder k = u ++ p :: v) (h : Merged α A u s) :
    Sure ans (merge p s) (Merged α A (u ++ [p])) :=
  h.next (ne_of_mem_mergeOrder (by simp [split])) fun p' hp' =>
    (List.pairwise_append.1 (split ▸ mergeOrder_pairwise)).2.2 p' hp' p (.head _)

/-- [GN08, Lemma 4] for every `α`, primitive or not: it is `v₁` times the first row of `M^(-t)`. -/
theorem Merged.eq_smul_row {κ : ℕ} {α : Fin (κ + 1) → ℤ} {s} (h : Merged α A (mergeOrder (κ + 1)) s) :
    α = s.1 0 • s.2⁻¹ᵀ 0 := by
  have gathered : s.1 = s.1 0 • Pi.single 0 1 := funext fun i => by
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · obtain ⟨p, hp, rfl⟩ := exists_mem_mergeOrder (Fin.val_ne_zero_iff.2 hi)
      simp [h.zero p hp, hi]
  rw [← one_mulVec α, ← nonsing_inv_mul _ h.unit, ← mulVec_mulVec, h.image, gathered, mulVec_smul, mulVec_single_one]
  simp
  rfl

/-- The new basis of the dual block begins with a vector that is not longer than `α`. -/
theorem Merged.inv_last {κ : ℕ} {α : Fin (κ + 1) → ℤ} {s} (h : Merged α A (mergeOrder (κ + 1)) s) (ne : α ≠ 0)
    {P : Matrix (Fin (κ + 1)) (Fin (κ + 1)) ℚ} (hP : P.PosDef) :
    (gsSq (rowsGram P (s.2.submatrix Fin.rev Fin.rev)) (.last κ))⁻¹ ≤ quadZ (P⁻¹.submatrix Fin.rev Fin.rev) α := by
  have unit : IsUnit (s.2.submatrix Fin.revPerm Fin.revPerm).det := by
    rw [det_submatrix_equiv_self]
    exact h.unit
  have line := h.eq_smul_row
  have factor : (1 : ℚ) ≤ s.1 0 ^ 2 :=
    mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs fun zero => ne (by rw [line, zero, zero_smul]))
  have first : (rowsGram P (s.2.submatrix Fin.revPerm Fin.revPerm))⁻¹ (.last κ) (.last κ) =
      quadZ (P⁻¹.submatrix Fin.rev Fin.rev) (s.2⁻¹ᵀ 0) := by
    rw [inv_rowsGram unit, rowsGram_apply_self, inv_submatrix_equiv, quadZ, quadZ, quad_rev]
    exact congrArg _ (funext fun i => by simp)
  have scaled : quadZ (P⁻¹.submatrix Fin.rev Fin.rev) α =
      s.1 0 ^ 2 * quadZ (P⁻¹.submatrix Fin.rev Fin.rev) (s.2⁻¹ᵀ 0) := by
    rw [← quad_smul_vec]
    exact congrArg (quad _) (funext fun i => by simpa using congrArg (Int.cast : ℤ → ℚ) (congrFun line i))
  have pos := posDef_rowsGram hP unit.ne_zero
  refine (Slide.inv_last pos).ge.trans (first.trans_le ?_)
  rw [scaled]
  exact le_mul_of_one_le_left (first ▸ pos.inv.diag_pos.le) factor

/-- The form on which Algorithm 3 calls the oracle. -/
noncomputable abbrev dualForm (Γ : Matrix (Fin n) (Fin n) ℚ) (k a : ℕ) : Matrix (Fin k) (Fin k) ℚ :=
  (block Γ a k)⁻¹.submatrix Fin.rev Fin.rev

theorem posDef_dualForm (hΓ : Γ.PosDef) : (dualForm Γ k a).PosDef :=
  (posDef_block hΓ a k).inv.submatrix Fin.rev_injective

/-- The powers of a strictly lower triangular matrix move away from the diagonal. -/
private theorem pow_apply_eq_zero {N : Matrix (Fin k) (Fin k) ℚ} (lower : ∀ i j, i ≤ j → N i j = 0) (m : ℕ)
    (i j : Fin k) (near : i.1 < j + m) : (N ^ m) i j = 0 := by
  induction m generalizing j with
  | zero => exact one_apply_ne fun e => by simp [e] at near
  | succ m ih =>
    rw [pow_succ, mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    obtain le | lt := le_or_gt l j
    · rw [lower l j le, mul_zero]
    · rw [ih l (by have : j.1 < l := lt; omega), zero_mul]

private theorem mul_dualMu (P : Matrix (Fin k) (Fin k) ℚ) :
    (ldlU P).submatrix Fin.rev Fin.rev * dualMu (ldlU P)ᵀ = 1 := by
  have nilpotent : (1 - (ldlU P).submatrix Fin.rev Fin.rev) ^ k = 0 := by
    ext i j
    refine pow_apply_eq_zero (fun i j le => ?_) k i j (by omega)
    obtain rfl | lt := le.eq_or_lt
    · simp
    · have above : ldlU P i.rev j.rev = 0 := (isLowerUnitriangular_ldlU P).lower (Fin.rev_lt_rev.2 lt)
      simp [lt.ne, above]
  simpa [dualMu, nilpotent] using mul_neg_geom_sum (1 - (ldlU P).submatrix Fin.rev Fin.rev) k

/-- `μ'` and `D'` are the GSO of the reversed dual. -/
private theorem dual_gso {P : Matrix (Fin k) (Fin k) ℚ} (hP : P.PosDef) :
    dualMu (ldlU P)ᵀ * diagonal (dualSq (gsSq P)) * (dualMu (ldlU P)ᵀ)ᵀ = P⁻¹.submatrix Fin.rev Fin.rev := by
  have ne := gsSq_ne_zero hP
  set U := (ldlU P).submatrix Fin.rev Fin.rev
  have reversed : P.submatrix Fin.revPerm Fin.revPerm = Uᵀ * diagonal (fun i => gsSq P i.rev) * U := by
    conv_lhs => rw [eq_ldlU hP.isSymm (gsSq_ne_zero hP), ← submatrix_mul_equiv _ _ _ Fin.revPerm,
      ← submatrix_mul_equiv _ _ _ Fin.revPerm, submatrix_diagonal_equiv]
    rfl
  have lengths : diagonal (fun i => gsSq P i.rev) * diagonal (dualSq (gsSq P)) = 1 := by
    simp [diagonal_mul_diagonal, dualSq, ne]
  have transposed : Uᵀ * (dualMu (ldlU P)ᵀ)ᵀ = 1 := by
    rw [← transpose_mul, mul_eq_one_comm.1 (mul_dualMu P), transpose_one]
  refine ((inv_submatrix_equiv P Fin.revPerm Fin.revPerm).symm.trans (inv_eq_right_inv ?_)).symm
  calc _ = Uᵀ * (diagonal (fun i => gsSq P i.rev) * (U * dualMu (ldlU P)ᵀ) * diagonal (dualSq (gsSq P))) *
        (dualMu (ldlU P)ᵀ)ᵀ := by simp only [reversed, Matrix.mul_assoc]
    _ = 1 := by rw [mul_dualMu, Matrix.mul_one, lengths, Matrix.mul_one, transposed]

/-- Line 5 of Algorithm 3: the form that `μ'` and `D'²` define. -/
theorem dual_form (pos : (rowsGram Q B).PosDef) : dualMu (innerMu (gso Q B) a k) *
    diagonal (dualSq (innerSq (gso Q B) a k)) * (dualMu (innerMu (gso Q B) a k))ᵀ = dualForm (rowsGram Q B) k a :=
  innerMu_gso pos ▸ innerSq_gso pos ▸ dual_gso (posDef_block pos a k)

theorem Keeps.dual_form {P s} (h : Keeps Q P s) (pos : (rowsGram Q s.b).PosDef) :
    dualMu (innerMu s a k) * diagonal (dualSq (innerSq s a k)) * (dualMu (innerMu s a k))ᵀ =
      dualForm (rowsGram Q s.b) k a := by
  obtain ⟨_, rfl, -⟩ := h
  exact Slide.dual_form pos

variable (Q A k c B) in
/-- The block of `k` rows that ends at `c` has been changed, and the determinant at `c` has fallen. -/
structure Lengthened (B' : Matrix (Fin n) (Fin n) ℤ) : Prop where
  change : ∃ U : Matrix (Fin k) (Fin k) ℤ, IsUnit U.det ∧ B' = emb n (c + 1 - k) U * B ∧
    ∀ i j, (U i j).natAbs ≤ (2 * A + 2) ^ (mergeOrder k).length
  drop : 4 * vol (rowsGram Q B') c ≤ 3 * vol (rowsGram Q B) c

theorem quadZ_rev {P : Matrix (Fin k) (Fin k) ℚ} {z : Fin k → ℤ} :
    quadZ (P.submatrix Fin.rev Fin.rev) (z ∘ Fin.rev) = quadZ P z :=
  (quad_rev _).trans (congrArg _ (funext fun i => by simp))

theorem isUnit_det_rev {V : Matrix (Fin k) (Fin k) ℤ} (h : IsUnit V.det) : IsUnit (V.submatrix Fin.rev Fin.rev).det :=
  (det_submatrix_equiv_self Fin.revPerm V).symm ▸ h

/-- If `b_c^*` is longer by the factor `1 + ε` and the determinant at `c + 1` is the same, then the one at `c` falls. -/
private theorem vol_drop {Δ : Matrix (Fin n) (Fin n) ℚ} (old : Γ.PosDef) (new : Δ.PosDef)
    (longer : (4 / 3) ^ 2 * gs Γ c ≤ gs Δ c) (same : vol Δ (c + 1) = vol Γ (c + 1)) : 4 * vol Δ c ≤ 3 * vol Γ c := by
  have vol_nonneg := (vol_pos new c).le
  have gs_nonneg := (gs_pos old c).le
  rw [vol_succ, vol_succ] at same
  refine le_of_mul_le_mul_right ?_ (gs_pos old c)
  calc 4 * vol Δ c * gs Γ c = 3 * (vol Δ c * (4 / 3 * gs Γ c)) := by ring
    _ ≤ 3 * (vol Δ c * ((4 / 3) ^ 2 * gs Γ c)) := by gcongr; norm_num
    _ ≤ 3 * (vol Δ c * gs Δ c) := by gcongr
    _ = 3 * vol Γ c * gs Γ c := by rw [same, mul_assoc]

/-- [GN08, Theorem 5], the output, with the bound of `Lengthened` for the entries of the transformation in place of the
sizes in Lemma 5; the GSO is that of an earlier basis `B₁` with the same block (Lemma 3). -/
theorem abides_dsvpReduce {B₁} (hQ : Q.PosDef) (hB : IsUnit B.det) (hB₁ : IsUnit B₁.det) (hk : 0 < k) (le : k ≤ c)
    (hc : c < n) (same : block (rowsGram Q B) (c + 1 - k) k = block (rowsGram Q B₁) (c + 1 - k) k)
    (hA : ∀ α, Shortest ⟨_, dualForm (rowsGram Q B₁) k (c + 1 - k)⟩ α → ∀ i, (α i).natAbs ≤ A) :
    Abides Shortest (Admissible k) (dsvpReduce (gso Q B₁) k (c + 1 - k) B) fun B' =>
      B' = B ∧ DualSharp k (rowsGram Q B₁) c ∨ Lengthened k c Q B A B' := by
  obtain ⟨κ, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have fits : κ + 1 + (c + 1 - (κ + 1)) ≤ n := by omega
  have old := posDef_rowsGram hQ hB.ne_zero
  have earlier := posDef_rowsGram hQ hB₁.ne_zero
  have first : (List.ofFn (dualSq (innerSq (gso Q B₁) (c + 1 - (κ + 1)) (κ + 1)))).headD 1 =
      (gs (rowsGram Q B₁) c)⁻¹ := by
    rw [List.ofFn_succ, List.headD_cons, dualSq, innerSq_gso earlier, gsSq_block earlier fits]
    exact congrArg (gs _ ·)⁻¹ (by simp; omega)
  refine .step_bind (.step_bind (.step_bind (.step_bind ?_)))
  rw [dual_form earlier, first]
  generalize rowsGram Q B₁ = Γ at *
  refine .ask ⟨hk, le_rfl, posDef_dualForm earlier⟩ fun α short =>
    .step_bind (.step_bind (.ite (fun test => .pure (.inl ⟨rfl, ?_⟩)) fun test =>
      (Abides.forEach (Merged α A) (merged_start (hA α short)) fun _ _ _ _ split h =>
        ⟨h.step split, by walk [merge]⟩).bind fun s h => .step (.inr ?_)))
  · intro z hz
    have reversed : quadZ (dualForm Γ (κ + 1) (c + 1 - (κ + 1))) (z ∘ Fin.rev) =
        quadZ (block Γ (c + 1 - (κ + 1)) (κ + 1))⁻¹ z := quadZ_rev
    refine (of_decide_eq_true test).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact reversed ▸ short.2 _ fun zero => hz (funext fun i => by simpa using congrFun zero i.rev)
  · have unit : IsUnit (s.2.submatrix Fin.rev Fin.rev).det := isUnit_det_rev h.unit
    refine ⟨⟨_, unit, rfl, fun i j => h.entry_le ..⟩, ?_⟩
    have new := posDef_rowsGram old ((det_emb fits).symm ▸ unit.ne_zero)
    have last {Δ : Matrix (Fin n) (Fin n) ℚ} (pos : Δ.PosDef) :
        gsSq (block Δ (c + 1 - (κ + 1)) (κ + 1)) (.last κ) = gs Δ c :=
      (gsSq_block pos fits _).trans (congrArg _ (by simp; omega))
    have longer := h.inv_last short.1 (posDef_block old (c + 1 - (κ + 1)) (κ + 1))
    rw [← block_emb old fits unit, last new, same] at longer
    rw [decide_eq_true_eq, not_le, ← last earlier, ← same, last old] at test
    have ratio := (mul_le_mul_of_nonneg_left longer (by positivity)).trans test.le
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (gs_pos new c) (gs_pos old c), one_mul] at ratio
    rw [rowsGram_mul]
    exact vol_drop old new ratio (vol_emb old fits unit (k := c + 1) hc (by omega))

end QL.Slide
