/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Decode.Text
import QL.P01.Decode.Lattice.VJ
public import QL.Algo.Lattice.Given.Filtration
import QL.Algo.Lattice.Routines
public import QL.Text.Alg.Value.NoCalls
import QL.Comb.List.Split

/-! # Theorem 11.14 and Corollary 11.15: outputs, queries and numbers of queries of Construction 11.13 -/

public section

namespace QL

open Module Euclid Alg
open scoped ENNReal

variable {r n k J : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {q : Given r} {b : Fin r → F}
  {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} {τ : Fin r → ℚ} {ϱ w l : ℝ} {R : ℚ}

/-- The input of Construction 11.13: a module lattice, `J`, and `ϱ` with `ϱ² = R`; with the numbers `w` and `λ = l`. -/
structure DecodeData (n k : ℕ) (q : Given r) (b : Fin r → F) (Λ : Submodule ℤ F) (ζ : F ≃ₗᵢ[ℝ] F) (J : ℕ) (ϱ w l : ℝ)
    (R : ℚ) : Prop extends q.Realizes b Λ ζ, Radii J ϱ w l where
  isModLat : IsModLat n k Λ ζ
  sq : ϱ ^ 2 = R

theorem Given.Realizes.decodeData (hq : q.Realizes b Λ ζ) (hΛ : IsModLat n k Λ ζ) (hJ : 1 ≤ J) (hϱ : 0 < ϱ)
    (hR : ϱ ^ 2 = R) : DecodeData n k q b Λ ζ J ϱ (ϱ / √J) (ϱ * √(1 + 1 / J)) R := ⟨hq, ⟨hJ, hϱ, rfl, rfl⟩, hΛ, hR⟩

theorem Given.Realizes.decodeData_sqrt (hq : q.Realizes b Λ ζ) (hΛ : IsModLat n k Λ ζ) (hJ : 1 ≤ J) (hR : 0 < R) :
    DecodeData n k q b Λ ζ J √R (√R / √J) (√R * √(1 + 1 / J)) R :=
  hq.decodeData hΛ hJ (Real.sqrt_pos.2 (mod_cast hR)) (Real.sq_sqrt (mod_cast hR.le))

theorem DecodeData.neZero (H : DecodeData n k q b Λ ζ J ϱ w l R) : NeZero n := ⟨H.isModLat.pos.ne'⟩

theorem DecodeData.isNear (H : DecodeData n k q b Λ ζ J ϱ w l R) {x} :
    IsNear q.G τ R x ↔ ‖rationalPoint b τ - latticePoint b x‖ ≤ ϱ :=
  H.isNear_iff H.pos.le H.sq

/-- `l` is the list of all points of the lattice with the basis `b` within distance `ϱ` of `t`. -/
@[expose] def IsNearList (b : Fin r → F) (t : F) (ϱ : ℝ) (l : List (Fin r → ℤ)) : Prop :=
  l.Nodup ∧ ∀ x, x ∈ l ↔ ‖t - latticePoint b x‖ ≤ ϱ

/-- The output is the list of all points within distance `ϱ` of `t`, or a sublattice `W ≠ 0` with `nd W ≤
c`. -/
@[expose] def IsDecoding (b : Fin r → F) (t : F) (ϱ c : ℝ) : Decoding r → Prop :=
  Sum.elim (IsNearList b t ϱ) fun W => W ≠ ⊥ ∧ normalizedDet (latOf b W) ≤ c

/-- The routine of instruction 6 returns a basis of the lattice that it is given. -/
@[expose] def Unimodular (reduce : ∀ {g : ℕ}, Matrix (Fin g) (Fin g) ℚ → Alg filtSig (Matrix (Fin g) (Fin g) ℤ)) :
    Prop := ∀ ⦃g⦄ ⦃G : Matrix (Fin g) (Fin g) ℚ⦄, G.PosDef → (reduce G).Sure filtAns (IsUnit ·.det)

theorem unimodular_lllText : Unimodular lllText := fun _ _ pos =>
  (sure_lllText pos).mono fun _ same => same ▸ (lllRat_spec pos).1

theorem IsDecodingQuery.le {x : FiltQuery} (h : IsDecodingQuery n k J x) : x.n ≤ n ∧ x.k ≤ max (k + 1) (2 * J - 1) := by
  rcases h.2.2 with ⟨a, b⟩ | ⟨_, -, -, a, b⟩
  · exact ⟨a.le, b.le.trans (le_max_left _ _)⟩
  · exact ⟨a.le.trans (Nat.div_le_self _ _), b.trans (le_max_right _ _)⟩

section Quiet

variable {S : Interface} {ans : AllowedAnswers S} {E : Fn S} {c : ℝ≥0∞} {h : ℕ} {Z : Submodule ℤ (Fin (r + n) → ℤ)}

/-- The instructions 2 to 5 cost nothing. -/
theorem wp_decodeExit : (decodeExit n q τ R J h Z).wp E c 0 = 0 := by simp [decodeExit]

section Enumeration

variable {g : ℕ} {Γ : Matrix (Fin g) (Fin g) ℚ} {x : Fin g → ℚ}

/-- The round for `i` leads from the families with indices above `i` to those with indices from `i` on. -/
theorem gsPart_round {u v : List (Fin g)} {i : Fin g} (e : (List.finRange g).reverse = u ++ i :: v) :
    g - u.length = i + 1 ∧ gsStep Γ x R i (gsPart Γ x R (g - u.length)) = gsPart Γ x R (g - (u ++ [i]).length) := by
  have count := List.reverse_finRange_eq_append_cons e
  have before : g - u.length = i + 1 := by omega
  exact ⟨before, by rw [before, show g - (u ++ [i]).length = i by simp; omega, gsPart_eq]⟩

theorem sure_enumerateNear : (enumerateNear Γ x R).Sure ans (· = gsList Γ x R) := by
  have rounds := Sure.forEach (ans := ans) (l := (List.finRange g).reverse) (s := [0])
    (f := fun i families => Alg.step [11, 13, 7, 2] (gsStep Γ x R i families))
    (fun u families => families = gsPart Γ x R (g - u.length)) (gsPart_top ..).symm
    fun _ _ _ _ e before => .step (before ▸ (gsPart_round e).2)
  simpa [gsList, enumerateNear] using rounds

instance : NoCalls (enumerateNear Γ x R : Alg S _) := by walk !

end Enumeration

instance : NoCalls (decodeExit n q τ R J h Z : Alg S _) := by walk !

variable (n q τ R) in
/-- Instructions 6 and 7 of Construction 11.13, with the algorithm of [LLL82]. -/
@[expose] noncomputable def decodeLast (F : Submodule ℤ (Fin (r + n) → ℤ)) (D : Submodule ℤ (Fin r → ℤ)) :
    Alg S (Decoding r) := decodeLastBy n q τ R lllText F D

instance {D} : NoCalls (decodeLast n q τ R Z D : Alg S _) := by walk [decodeLast, decodeLastBy]

/-- The instructions 6 and 7 cost nothing, if a round costs nothing. -/
theorem wp_decodeLast {D} (L : Laws S) (p) : (decodeLast n q τ R Z D).wp (L.fn p) 0 0 ≤ 0 :=
  (wp_mono_fn (L.good 0) le_rfl fun x o _ => (Asks.none (ok := ⊥) x o).elim).trans wp_zero.le

/-- What the instructions 6 and 7 return from the basis `B`. -/
@[expose] def IsLastOutput (q : Given r) (τ : Fin r → ℚ) (R : ℚ) (Z : Submodule ℤ (Fin (r + n) → ℤ)) {g : ℕ}
    (B : Matrix (Fin g) (Fin r) ℤ) (y : Decoding r) : Prop :=
  if quad q.G (fun i => (firstRow B i : ℚ)) ≤ R then y = .inr (ℤ ∙ firstRow B)
  else y = .inl (nearAmong q.G τ R B (basePoint Z)
    (gsList (rowsGram q.G B) (projRows q.G B (τ - ratV (basePoint Z))) R))

/-- After the run of the routine in instruction 6 the text goes on from the basis that it gives. -/
theorem out_decodeLastBy {reduce : ∀ {g : ℕ}, Matrix (Fin g) (Fin g) ℚ → Alg S (Matrix (Fin g) (Fin g) ℤ)} {D y}
    (o : (decodeLastBy n q τ R reduce Z D).Out ans y) :
    ∃ U, (reduce (gramOf q.G D)).Out ans U ∧ IsLastOutput q τ R Z (U * hnfOf D) y := by
  obtain ⟨_, gram, U, run, o⟩ := o
  obtain rfl := out_step.1 gram
  refine ⟨U, run, ?_⟩
  simp only [bind_eq, out_bind, out_step, exists_eq_left, out_ite, pure_eq, out_pure, decide_eq_true_eq,
    headD_diag_rowsGram] at o
  split_ifs at o with short
  · exact (ite_eq_left short).mpr o
  · obtain ⟨_, families, rfl⟩ := o
    obtain rfl := sure_enumerateNear _ families
    exact (ite_eq_right short).mpr (by rw [projRows, ← Matrix.mulVec_mulVec _ (ratM _)]; rfl)

/-- The run of the LLL algorithm in instruction 6 gives `reducedBasis`. -/
theorem out_decodeLast (hG : q.G.PosDef) {D y} (o : (decodeLast n q τ R Z D).Out ans y) :
    IsLastOutput q τ R Z (reducedBasis q.G D) y := by
  obtain ⟨U, run, last⟩ := out_decodeLastBy o
  obtain rfl := sure_lllText ((isGram_vecsOf hG).basisOf D).posDef U run
  exact last

theorem length_decodeExit_le {l} (o : (decodeExit n q τ R J h Z).Out ans (.inr (.inl l))) : l.length ≤ 1 := by
  simp only [decodeExit, bind_eq, out_bind, out_step, exists_eq_left, out_ite, pure_eq, out_pure] at o
  split_ifs at o <;> cases o <;> simp

end Quiet

theorem wp_decode (L : Laws filtSig) (p) :
    (decode n q τ R J).wp (L.fn p) 0 0 ≤ (decodeLoop n q τ R J).wp (L.fn p) 0 0 :=
  (wp_bind ..).trans_le (wp_mono (t := decodeLoop n q τ R J) (g := 0) (L.good p)
    fun | .inl _, _ => wp_decodeLast L p | .inr _, _ => le_rfl)

theorem decodeRound_wp_le (L : Laws filtSig) (p : FiltQuery → ℝ≥0∞) (c : ℝ≥0∞) (X) (h : ℕ) (Z) {f} {x : ℝ≥0∞}
    (hf : ∀ y, (decodeRound n q τ R J X h Z).Out L.ans y → f y ≤ x) :
    (decodeRound n q τ R J X h Z).wp (L.fn p) c f ≤ p ⟨n / 2 ^ h, _, (X.pow (2 ^ h)).sub Z⟩ + x :=
  Laws.fn_le_const fun Y hY => (wp_le_add (g := 0) (L.good p) fun y o =>
    (hf y ⟨_, out_step.2 rfl, _, ⟨Y, hY, rfl⟩, _, out_step.2 rfl, _, out_step.2 rfl, o⟩).trans_eq
      (add_zero x).symm).trans_eq (by rw [wp_decodeExit, add_zero])

/-- Theorem 11.14(b), the count, for every oracle: if a query of ring degree `m` costs `p m` and a round of the loop
costs `c`, the instructions 1 to 5 cost at most `c + ∑_{h ≤ lg n} (c + p n_h)`. -/
theorem decodeLoop_wp_le (n : ℕ) (q : Given r) (τ : Fin r → ℚ) (R : ℚ) (J : ℕ) (L : Laws filtSig) (p : ℕ → ℝ≥0∞)
    (c : ℝ≥0∞) :
    (decodeLoop n q τ R J).wp (L.fn fun x => p x.n) c 0 ≤ c + ∑ h ∈ Finset.range (n.log2 + 1), (c + p (n / 2 ^ h)) := by
  refine (wp_loop_le (fun s => c + (s.1.map fun h => c + p (n / 2 ^ h)).sum) ?_ _).trans_eq rfl
  rintro ⟨_ | ⟨h, v⟩, Z⟩
  · simp
  · simp only [wp_bind, wp_pure, List.map_cons, List.sum_cons, add_assoc]
    refine add_le_add_right ((decodeRound_wp_le L _ c _ h Z.1 (x := c + (v.map fun h => c + p (n / 2 ^ h)).sum)
      ?_).trans_eq (add_left_comm ..)) _
    rintro (_ | _) - <;> simp

/-- If a query costs `T` and a round `c`. -/
theorem decodeLoop_cost (q : Given r) (τ : Fin r → ℚ) (R : ℚ) (J : ℕ) (L : Laws filtSig) (T c : ℝ≥0∞) :
    (decodeLoop n q τ R J).wp (L.fn fun _ => T) c 0 ≤ (n.log2 + 1) * (T + c) + c :=
  (decodeLoop_wp_le n q τ R J L (fun _ => T) c).trans_eq (by simp [add_comm, mul_add])

/-- If a query costs `T`. -/
theorem decode_cost (q : Given r) (τ : Fin r → ℚ) (R : ℚ) (J : ℕ) (L : Laws filtSig) (T : ℝ≥0∞) :
    (decode n q τ R J).wp (L.fn fun _ => T) 0 0 ≤ (n.log2 + 1) * T :=
  (wp_decode L _).trans ((decodeLoop_cost q τ R J L T 0).trans_eq (by simp))

/-- Theorem 11.14(b): at most one query of each ring degree. -/
theorem decode_calls_le_one {a : ℕ} (hn : n = 2 ^ a) (q : Given r) (τ : Fin r → ℚ) (R : ℚ) (J : ℕ) (L : Laws filtSig)
    (m : ℕ) : (decode n q τ R J).wp (L.fn fun x => if x.n = m then 1 else 0) 0 0 ≤ 1 := by
  refine (wp_decode L _).trans ((decodeLoop_wp_le n q τ R J L (fun x => if x = m then 1 else 0) 0).trans ?_)
  simp only [zero_add, Finset.sum_boole, Nat.cast_le_one, Finset.card_le_one, Finset.mem_filter, Finset.mem_range, hn,
    Nat.log2_two_pow]
  rintro h ⟨lt, degree⟩ h' ⟨lt', degree'⟩
  rw [← degree', Nat.pow_div (by omega) two_pos, Nat.pow_div (by omega) two_pos, Nat.pow_right_inj one_lt_two] at degree
  omega

/-- All queries are asked in the instructions 1 to 5. -/
theorem decode_asked_iff {ans : AllowedAnswers filtSig} {x : FiltQuery} :
    (decode n q τ R J).Asked ans x ↔ (decodeLoop n q τ R J).Asked ans x :=
  or_iff_left fun
    | ⟨.inl p, _, h⟩ => Asks.none (t := decodeLast n q τ R p.1 p.2) (ok := ⊥) _ h
    | ⟨.inr _, _, h⟩ => h

/-- Proof of 11.14, Step 5: a list of more than one point is returned by instruction 7 only. -/
theorem length_le_one_of_loop {l} (o : (decodeLoop n q τ R J).Out filtAns (.inr (.inl l))) : l.length ≤ 1 := by
  obtain ⟨X, -, o⟩ := o
  refine Sure.forEachUntil (P := fun y => ∀ l, y = .inl l → l.length ≤ 1) (fun _ _ => True) trivial ?_ _ o l rfl
  rintro _ _ _ _ - - (_ | y) ⟨_, -, _, -, _, -, _, -, o⟩
  exacts [trivial, fun l e => length_decodeExit_le (e ▸ o)]

variable [FiniteDimensional ℝ F]

private theorem meetZ_inf_comap (Z : Submodule ℤ (Fin (r + n) → ℤ)) (W : Submodule ℤ (Fin n → ℤ)) :
    meetZ (Z ⊓ W.comap (lastZ r n)) = meetZ Z := by
  rw [meetZ, inf_assoc, inf_of_le_right (LinearMap.ker_le_comap _), meetZ]

section Invariant

variable [NeZero n] {h : ℕ} {Z : Submodule ℤ (Fin (r + n) → ℤ)}

variable (Λ ζ b τ ϱ w l J) in
/-- What holds of the lattice that is passed on after `h` rounds: of `Z` for `h ≤ lg n` (Steps 1 and 3 of the proof of
Theorem 11.14), and of `F` for `h = lg n + 1`. -/
structure Passed (h : ℕ) (Z : Submodule ℤ (Fin (r + n) → ℤ)) : Prop where
  stage : Stage Λ ζ (rationalPoint b τ) ϱ w (min h n.log2) (embLat n b ζ τ w Z)
  first : h = 0 → Z = ⊤
  one : 0 < h → oneZ n ∈ Z.map (lastZ r n)
  covol_le : 0 < h → covolume (embLat n b ζ τ w Z) ≤ max 1 l ^ (r + n) * max 1 w⁻¹ ^ n
  rank_le : 0 < h → h ≤ n.log2 → finrank ℤ Z ≤ (2 * J - 1) * (n / 2 ^ h)
  last : n.log2 < h → meetZ Z ≠ ⊥ ∧ finrank ℤ (meetZ Z) < J
  two_le : 0 < h → 2 ≤ J

variable (Λ ζ b τ ϱ w l J) in
/-- The second lattice that is passed on is `D = Z ∩ Λ`. -/
structure PassedWith (h : ℕ) (p : Passing r n) : Prop extends Passed J b Λ ζ τ ϱ w l h p.1 where
  meet : p.2 = if h = 0 then ⊥ else meetZ p.1

variable (H : DecodeData n k q b Λ ζ J ϱ w l R)
include H

omit [FiniteDimensional ℝ F] in
theorem realizes_kannan : (q.kannan n τ (R / J)).Realizes (kannanBasis n b ζ (rationalPoint b τ) w)
    (kannan n Λ ζ (rationalPoint b τ) w) (embZeta n ζ) :=
  Given.Realizes.kannan H.toRealizes H.isModLat H.w_pos (by simp [H.w_sq, H.sq])

theorem passed_zero : PassedWith J b Λ ζ τ ϱ w l 0 ((⊤, ⊥) : Passing r n) := by
  refine ⟨⟨?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · rw [embLat, (realizes_kannan H).lat_eq, Nat.zero_min]
    exact stage_zero H.isModLat (H.pt_mem τ) H.w_pos ϱ
  all_goals exact fun h => absurd h (Nat.not_lt_zero _)

omit [NeZero n] [FiniteDimensional ℝ F] in
private theorem two_pow_dvd (hh : h ≤ n.log2) : 2 ^ h ∣ n := by
  obtain ⟨a, rfl⟩ := H.isModLat.pow_two
  exact pow_dvd_pow 2 (by simpa using hh)

omit [FiniteDimensional ℝ F] in
/-- For `1 ∈ z(F)` the near points are those of the coset `x₀ + D` that pass the test. -/
theorem near_iff (hZ : Stage Λ ζ (rationalPoint b τ) ϱ w h (embLat n b ζ τ w Z))
    (h1 : oneZ n ∈ Z.map (lastZ r n)) (x : Fin r → ℤ) :
    ‖rationalPoint b τ - latticePoint b x‖ ≤ ϱ ↔ x - basePoint Z ∈ meetZ Z ∧ IsNear q.G τ R x := by
  have := hZ.mem_near_iff H.isModLat (H.pt_mem τ) H.w_pos (x := latticePoint b x) (embVec_basePoint_mem h1)
    (lastCoord_embVec H.w_pos.ne' _ _)
  rw [fst_embVec, sub_sub_sub_cancel_left, ← map_sub, ← latOf_meetZ H.toRealizes H.w_pos, H.mem_latOf, ← neg_mem_iff,
    neg_sub] at this
  rw [H.isNear, ← this]
  exact (and_iff_right (H.latticePoint_mem x)).symm

/-- Instruction 5: the lattice that is passed on. -/
private theorem passed_succ (hh : h ≤ n.log2) (hZ : Stage Λ ζ (rationalPoint b τ) ϱ w h (embLat n b ζ τ w Z))
    (hc : covolume (embLat n b ζ τ w Z) ≤ l ^ latticeRank (embLat n b ζ τ w Z)) (one : oneZ n ∈ Z.map (lastZ r n))
    (ne_bot : meetZ Z ≠ ⊥) (rank_lt : finrank ℤ (meetZ Z) < J * (n / 2 ^ h)) : Passed J b Λ ζ τ ϱ w l (h + 1)
      (if h < n.log2 then Z ⊓ (subringZ n (h + 1)).comap (lastZ r n) else Z) := by
  have hw := H.w_pos
  have ht := H.pt_mem τ
  have hX := realizes_kannan (τ := τ) H
  obtain ⟨u, hu, hu1⟩ := (oneZ_mem_map_iff (b := b) (ζ := ζ) (τ := τ) hw Z).1 one
  have rank_eq : finrank ℤ (meetZ Z) = latticeRank (meet Λ (embLat n b ζ τ w Z)) := by
    rw [← latOf_meetZ H.toRealizes hw, H.rk_latOf]
  have covol_le : covolume (embLat n b ζ τ w Z) ≤ max 1 l ^ (r + n) := by
    refine hc.trans ((pow_le_pow_left₀ H.l_pos.le (le_max_right 1 l) _).trans (pow_le_pow_right₀ (le_max_left _ _) ?_))
    exact (hX.rk_latOf Z).trans_le (Z.finrank_le.trans_eq (finrank_fin_fun ℤ))
  have two_le : 2 ≤ J := by
    have le_rank := Nat.le_of_dvd (Nat.pos_of_ne_zero (rank_eq ▸ Submodule.finrank_eq_zero.not.2 ne_bot))
      (hZ.covol_meet_le H.isModLat ht hw hu hu1).1
    exact lt_of_mul_lt_mul_right (((one_mul _).trans_le (le_rank.trans rank_eq.ge)).trans_lt rank_lt) (Nat.zero_le _)
  split_ifs with lt
  · have hd := two_pow_dvd H lt
    have e := latOf_inf_comap (b := b) (ζ := ζ) (τ := τ) hw Z hd
    refine ⟨?_, nofun, fun _ => (oneZ_mem_map_iff (b := b) (ζ := ζ) (τ := τ) hw _).2 ⟨u, ?_, hu1⟩, fun _ => ?_,
      fun _ _ => ?_, fun _ => by omega, fun _ => two_le⟩
    · rw [e, min_eq_left lt]
      exact hZ.next H.isModLat ht hw hd
    · exact e ▸ ⟨hu, mem_overSubring.2 (hu1 ▸ ringOne_mem_subring)⟩
    · rw [e]
      exact (hZ.covol_next_le H.isModLat ht hw hd).trans (by gcongr)
    · rw [← hX.rk_latOf, embLat] at *
      exact e ▸ hZ.rk_next_le H.isModLat ht hw hd hu hu1 (rank_eq ▸ rank_lt)
  · obtain rfl : h = n.log2 := by omega
    refine ⟨by rwa [min_eq_right (Nat.le_succ _)], nofun, fun _ => one, fun _ => covol_le.trans ?_, fun _ _ => by omega,
      fun _ => ⟨ne_bot, ?_⟩, fun _ => two_le⟩
    · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_max_left _ _))
    · obtain ⟨a, rfl⟩ := H.isModLat.pow_two
      simpa using rank_lt

/-- Instructions 2 to 5. -/
theorem decodeExit_sure {S : Interface} {ans : AllowedAnswers S} (hh : h ≤ n.log2)
    (hZ : Stage Λ ζ (rationalPoint b τ) ϱ w h (embLat n b ζ τ w Z))
    (hc : covolume (embLat n b ζ τ w Z) ≤ l ^ latticeRank (embLat n b ζ τ w Z)) :
    (decodeExit n q τ R J h Z).Sure ans
      (Sum.elim (PassedWith J b Λ ζ τ ϱ w l (h + 1)) (IsDecoding b (rationalPoint b τ) ϱ (decodingRatio J * ϱ))) := by
  have one_iff := oneZ_mem_map_iff (b := b) (ζ := ζ) (τ := τ) H.w_pos Z
  have point : -headZ r n (zSolve Z (lastZ r n) (oneZ n)) = basePoint Z := rfl
  intro y o
  simp only [decodeExit, bind_eq, out_bind, out_step, exists_eq_left, out_ite, pure_eq, out_pure, point] at o
  split_ifs at o with one bot near large lt <;> subst o <;> simp only [decide_eq_true_eq, lastZ_zSolve_iff] at *
  · exact ⟨List.nodup_singleton _, fun x => by simpa [near_iff H hZ one, bot, sub_eq_zero] using (· ▸ near)⟩
  · exact ⟨List.nodup_nil, fun x => by simpa [near_iff H hZ one, bot, sub_eq_zero] using (· ▸ near)⟩
  · obtain ⟨u, hu, hu1⟩ := one_iff.1 one
    rw [← H.rk_latOf, latOf_meetZ H.toRealizes H.w_pos] at large
    exact ⟨bot, latOf_meetZ H.toRealizes H.w_pos Z ▸
      (hZ.nd_meet_le H.isModLat (H.pt_mem τ) H.toRadii hc hu hu1 large).2⟩
  · exact ⟨by simpa [lt] using passed_succ H hh hZ hc one bot (not_le.1 large), (meetZ_inf_comap ..).symm⟩
  · exact ⟨by simpa [lt] using passed_succ H hh hZ hc one bot (not_le.1 large), rfl⟩
  · have empty := hZ.near_eq_empty H.w_pos fun u hu e => one (one_iff.2 ⟨u, hu, e⟩)
    exact ⟨List.nodup_nil, fun x => iff_of_false List.not_mem_nil fun hx => empty.le ⟨H.latticePoint_mem x, hx⟩⟩

/-- Instruction 1: the lattice `F` is `Z^{≤ λ}`. -/
theorem decodeRound_out {y} (hy : (decodeRound n q τ R J (q.kannan n τ (R / J)) h Z).Out filtAns y) :
    ∃ (Y : Submodule ℤ (Fin (r + n) → ℤ)) (lZ : IsDiscreteLattice (embLat n b ζ τ w Z)),
      embLat n b ζ τ w Y = below lZ l ∧ (decodeExit n q τ R J h Y).Out filtAns y := by
  obtain ⟨_, power, Y, hY, _, numbers, _, term, o⟩ := hy
  obtain rfl := out_step.1 power
  obtain rfl := out_step.1 numbers
  obtain rfl := out_step.1 term
  have hX := (realizes_kannan (τ := τ) H).toIsGram
  exact ⟨_, _, hX.latOf_belowOf _ (askFiltration_sure (q := (q.kannan n τ (R / J)).pow (2 ^ h)) hX _ Z Y hY)
    le_rfl H.l_pos
    (by simp [H.l_sq, H.sq]), o⟩

theorem decodeRound_sure (hh : h ≤ n.log2) (hZ : Passed J b Λ ζ τ ϱ w l h Z) :
    (decodeRound n q τ R J (q.kannan n τ (R / J)) h Z).Sure filtAns
      (Sum.elim (PassedWith J b Λ ζ τ ϱ w l (h + 1)) (IsDecoding b (rationalPoint b τ) ϱ (decodingRatio J * ϱ))) :=
        fun y hy => by
  obtain ⟨Y, lZ, e, o⟩ := decodeRound_out H hy
  have := hZ.stage
  rw [min_eq_left hh] at this
  exact decodeExit_sure H hh (e ▸ this.below H.isModLat (H.pt_mem τ) H.toRadii lZ) (e ▸ covol_below_le lZ H.l_pos) y o

theorem decodeLoop_sure : (decodeLoop n q τ R J).Sure filtAns
    (Sum.elim (PassedWith J b Λ ζ τ ϱ w l (n.log2 + 1)) (IsDecoding b (rationalPoint b τ) ϱ (decodingRatio J * ϱ))) :=
    by
  have := Sure.forEachUntil (l := List.range (n.log2 + 1)) (ans := filtAns)
    (f := fun h p => decodeRound n q τ R J (q.kannan n τ (R / J)) h p.1)
    (fun u => PassedWith J b Λ ζ τ ϱ w l u.length) (passed_zero H) fun u x v p e hp => by
      obtain ⟨rfl, hx⟩ := List.range_eq_append_cons e
      simpa using decodeRound_sure H (by omega) hp.toPassed
  exact .step_bind (by simpa using this)

/-- What is passed on to the instructions 6 and 7. -/
theorem passed_of_decodeLoop {Z D} (o : (decodeLoop n q τ R J).Out filtAns (.inl (Z, D))) :
    Passed J b Λ ζ τ ϱ w l (n.log2 + 1) Z ∧ D = meetZ Z :=
  ⟨(decodeLoop_sure H _ o).toPassed, (decodeLoop_sure H _ o).meet⟩

/-- Instructions 6 and 7. -/
theorem decodeLastBy_sure {reduce} (unimodular : Unimodular reduce) (hZ : Passed J b Λ ζ τ ϱ w l (n.log2 + 1) Z) :
    (decodeLastBy n q τ R reduce Z (meetZ Z)).Sure filtAns
    (IsDecoding b (rationalPoint b τ) ϱ (decodingRatio J * ϱ)) := by
  intro y o
  obtain ⟨U, run, o⟩ := out_decodeLastBy o
  obtain ⟨indep, span⟩ := basis_mul_hnfOf (unimodular ((isGram_vecsOf H.posDef).basisOf _).posDef U run)
  rw [IsLastOutput] at o
  split_ifs at o with short <;> subst o
  · have nonzero := (firstRow_ne_zero indep (Nat.pos_of_ne_zero (Submodule.finrank_eq_zero.not.2
      (hZ.last (Nat.lt_succ_self _)).1))).1
    refine ⟨by simpa using nonzero, ?_⟩
    rw [latOf, Submodule.map_span, Set.image_singleton, nd_span_singleton
      (by simpa using H.latticePoint_injective.ne nonzero)]
    refine le_trans ?_ (le_mul_of_one_le_left H.pos.le (one_lt_vJ H.one_le).le)
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) H.pos.le two_ne_zero, ← pt_intCast, H.norm_pt_sq, H.sq]
    exact_mod_cast short
  · obtain ⟨nodup, mem⟩ := nearAmong_spec (τ := τ) (R := R) H.posDef indep (basePoint Z)
    exact ⟨nodup, fun x => by rw [mem, span, near_iff H hZ.stage (hZ.one (Nat.succ_pos _))]⟩

/-- Step 3: the query of a round. -/
theorem Passed.query (hh : h ≤ n.log2) (hZ : Passed J b Λ ζ τ ϱ w l h Z) :
    let x : FiltQuery := ⟨n / 2 ^ h, _, ((q.kannan n τ (R / J)).pow (2 ^ h)).sub Z⟩
    IsDecodingQuery n k J x ∧ (h = 0 → x.n = n ∧ x.k = k + 1) := by
  have hX := realizes_kannan (τ := τ) H
  have hs := hZ.stage
  rw [min_eq_left hh] at hs
  have hm := hs.isModLat H.isModLat (H.pt_mem τ) H.w_pos
  have hv := ((hX.pow (2 ^ h)).sub fun _ => hs.isSubmod.apply_mem).valid hm
  rw [hX.rk_latOf] at hv
  have first (e : h = 0) : n / 2 ^ h = n ∧ finrank ℤ Z / (n / 2 ^ h) = k + 1 := by
    rw [hZ.first e, e, ← hX.rk_latOf, hX.lat_eq, (H.isModLat.isModLat_kannan (H.pt_mem τ) H.w_pos).rk_eq]
    simp [H.isModLat.pos]
  refine ⟨⟨hv, ?_⟩, first⟩
  rcases h.eq_zero_or_pos with e | e
  · exact ⟨(first e).2.ge.trans' (by omega), .inl (first e)⟩
  · refine ⟨Nat.pos_of_ne_zero fun e' => ?_,
      .inr ⟨h, e, hh, rfl, Nat.div_le_of_le_mul ((hZ.rank_le e hh).trans_eq (mul_comm ..))⟩⟩
    obtain ⟨u, hu, last⟩ := (oneZ_mem_map_iff (b := b) (ζ := ζ) (τ := τ) H.w_pos Z).1 (hZ.one e)
    have rank := (hs.covol_meet_le H.isModLat (H.pt_mem τ) H.w_pos hu last).2.1
    have rank_eq := hv.rank_eq
    rw [show finrank ℤ Z / (n / 2 ^ h) = 0 from e'] at rank_eq
    rw [hX.rk_latOf] at rank
    have := hm.pos
    omega

theorem decode_asks_of {ok : FiltQuery → Prop} (hok : ∀ h ≤ n.log2, ∀ Z, Passed J b Λ ζ τ ϱ w l h Z →
    ok ⟨n / 2 ^ h, _, ((q.kannan n τ (R / J)).pow (2 ^ h)).sub Z⟩) : (decode n q τ R J).Asks filtAns ok := by
  refine Asks.bind (.step_bind (.forEachUntil (fun u => PassedWith J b Λ ζ τ ϱ w l u.length) (passed_zero H) ?_ ?_))
    fun | .inl p, _ => .none (t := decodeLast n q τ R p.1 p.2) | .inr _, _ => .pure
  · intro u x v Z Z' e hZ o
    obtain ⟨rfl, hx⟩ := List.range_eq_append_cons e
    simpa using decodeRound_sure H (by omega) hZ.toPassed _ o
  · intro u x v Z e hZ
    obtain ⟨rfl, hx⟩ := List.range_eq_append_cons e
    exact .step_bind (.bind (fun y hy => askFiltration_asked hy ▸ hok _ (by omega) Z.1 hZ.toPassed) fun _ _ =>
      .step_bind (.step_bind .none))

end Invariant

section
variable (H : DecodeData n k q b Λ ζ J ϱ w l R)
include H

/-- Theorem 11.14(a), first assertion, for any routine in instruction 6. -/
theorem decodeBy_sure {reduce} (unimodular : Unimodular reduce) :
    (decodeBy n q τ R J reduce).Sure filtAns (IsDecoding b (rationalPoint b τ) ϱ (decodingRatio J * ϱ)) := by
  have := H.neZero
  refine (decodeLoop_sure H).bind ?_
  rintro (⟨Z, D⟩ | y) h
  · obtain rfl : D = meetZ Z := h.meet
    exact decodeLastBy_sure H unimodular h.toPassed
  · exact .pure h

/-- The same with the algorithm of [LLL82]. -/
theorem decode_sure : (decode n q τ R J).Sure filtAns (IsDecoding b (rationalPoint b τ) ϱ (decodingRatio J * ϱ)) :=
  decodeBy_sure H unimodular_lllText

/-- Theorem 11.14(a), second assertion, for any routine in instruction 6. -/
theorem decodeBy_list {reduce} (unimodular : Unimodular reduce)
    (hmin : .ofReal (decodingRatio J * ϱ) < extendedMinNormalizedDet Λ) :
    (decodeBy n q τ R J reduce).Sure filtAns fun y =>
    ∃ l, y = .inl l ∧ IsNearList b (rationalPoint b τ) ϱ l ∧ (l.length : ℝ) ≤ (1 + 2 / decodingRatio J) ^ (J - 1) := by
  rintro (l | W) o <;> have h := decodeBy_sure H unimodular _ o
  · have := H.neZero
    have hv := vJ_pos H.one_le
    refine ⟨l, rfl, h, ?_⟩
    obtain ⟨⟨Z, D⟩ | y, o, c⟩ := o
    · classical
      have hZ := (passed_of_decodeLoop H o).1
      have rank_lt : latticeRank (meet Λ (embLat n b ζ τ w Z)) < J := by
        rw [← latOf_meetZ H.toRealizes H.w_pos, H.rk_latOf]
        exact (hZ.last (Nat.lt_succ_self _)).2
      rw [← List.length_map (latticePoint b), ← List.toFinset_card_of_nodup (h.1.map H.latticePoint_injective)]
      refine hZ.stage.card_near_le H.isModLat (H.pt_mem τ) H.toRadii (embVec_basePoint_mem (hZ.one (Nat.succ_pos _)))
        (lastCoord_embVec H.w_pos.ne' _ _) rank_lt hmin fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
      exact ⟨H.latticePoint_mem x, (h.2 x).1 hx⟩
    · exact (Nat.cast_le_one.2 (length_le_one_of_loop ((show _ = y from c) ▸ o))).trans
        (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  · exact absurd ((ndMin_le (H.lat_eq ▸ latOf_mono le_top) (H.latOf_eq_bot_iff.not.2 h.1)).trans
      (ENNReal.ofReal_le_ofReal h.2)) hmin.not_ge

/-- The same with the algorithm of [LLL82]. -/
theorem decode_list (hmin : .ofReal (decodingRatio J * ϱ) < extendedMinNormalizedDet Λ) :
    (decode n q τ R J).Sure filtAns fun y =>
    ∃ l, y = .inl l ∧ IsNearList b (rationalPoint b τ) ϱ l ∧ (l.length : ℝ) ≤ (1 + 2 / decodingRatio J) ^ (J - 1) :=
  decodeBy_list H unimodular_lllText hmin

/-- Theorem 11.14(b), the ring degrees and ranks of the queries. -/
theorem decode_asks : (decode n q τ R J).Asks filtAns (IsDecodingQuery n k J) :=
  have := H.neZero
  decode_asks_of H fun _ hh _ hZ => (hZ.query H hh).1

end

variable (H : DecodeData n k q b Λ ζ 1 ϱ w l R)
include H

/-- Corollary 11.15(a): the query has ring degree `n` and rank `k + 1`. -/
theorem bdd_asks : (decode n q τ R 1).Asks filtAns fun x => x.Valid ∧ x.n = n ∧ x.k = k + 1 :=
  have := H.neZero
  decode_asks_of H fun h hh _ hZ => ⟨(hZ.query H hh).1.1,
    (hZ.query H hh).2 (h.eq_zero_or_pos.resolve_right fun e => absurd (hZ.two_le e) (by omega))⟩

/-- Corollary 11.15(a): one query, in one round. -/
theorem bdd_wp_le (p c : ℝ≥0∞) : (decode n q τ R 1).wp ((Laws.on filtAns).fn fun _ => p) c 0 ≤ c + p := by
  have := H.neZero
  have hs := decodeRound_sure (τ := τ) H (Nat.zero_le _) (passed_zero H).toPassed
  have ha (x a) : (Laws.on filtAns).ans x a → filtAns x a := fun ⟨_, h, h'⟩ => h _ h'
  have early : (decode n q τ R 1).wp ((Laws.on filtAns).fn fun _ => p) c 0 ≤
      (decodeLoop n q τ R 1).wp ((Laws.on filtAns).fn fun _ => p) c 0 := by
    refine (wp_bind ..).trans_le (wp_mono (t := decodeLoop n q τ R 1) (g := 0) (ans := filtAns)
      (Laws.good_of (fun _ _ h => h) _) ?_)
    rintro (y | y) o
    exacts [absurd ((decodeLoop_sure H _ o).two_le (Nat.succ_pos _)) (by omega), le_rfl]
  refine early.trans ?_
  rw [decodeLoop, List.range_succ_eq_map]
  refine wp_loop_le_of_inv (Laws.good_of (fun _ _ h => h) _) (· = (0 :: (List.range n.log2).map Nat.succ, ⊤, ⊥))
    (fun _ => c + p) rfl ?_ ?_
  · rintro _ _ rfl ⟨y | y, hy, ⟨⟩⟩
    exact absurd ((hs _ hy).two_le one_pos) (by omega)
  · rintro _ rfl
    refine add_le_add_right ((decodeRound_wp_le _ _ c _ 0 ⊤ (x := 0) ?_).trans_eq (add_zero _)) _
    rintro (y | y) hy
    exacts [absurd ((hs _ (hy.mono ha)).two_le one_pos) (by omega), le_rfl]

/-- Corollary 11.15(b). -/
theorem bdd_list (hmin : .ofReal (2 * ϱ) < extendedMinNormalizedDet Λ) : (decode n q τ R 1).Sure filtAns fun y =>
    ∃ l, y = .inl l ∧ IsNearList b (rationalPoint b τ) ϱ l ∧ l.length ≤ 1 :=
  (decode_list H (vJ_one ▸ hmin)).mono fun _ ⟨l, e, h, h'⟩ => ⟨l, e, h, by simpa using h'⟩

end QL
