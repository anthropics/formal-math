/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.FollowApprox
import QL.Papers.P01.FollowCycles
import QL.P01.RankTwoOracle.Basic

/-! # Construction 23.4 of `PaperDetails`: outputs, the numbers `D`, and the text of the library -/

public section

namespace QL.P01

open NumberField Module Matrix Real Procedure _root_.QL.RankTwo Tower

/-- The fields of the library. -/
@[expose, reducible] noncomputable def tower : CosineTower where
  E := EN
  θ := thetaBasis
  cosine := Part3.isCosineBasis
  double k i i' e := by rw [thetaBasis_apply, thetaBasis_apply, e, algebraMap_theta]

variable {k : ℕ} {fine : Event → Prop} {V : Display SamplingAndCoins Event} {n : ℕ → ApproxNumbers 4}

private theorem codes_query (q : Query (EN k)) : Codes q.data (writeQuery q).1 :=
  ⟨(isPlaneQuery q).1, (BinaryTree.cons.inj (writeQuery_spec q).1).1.symm, (writeQuery_spec q).2⟩

/-- The procedure shows nothing and returns `a`. -/
private def Yields {α : Type} (p : Procedure α) (a : α) : Prop := ∀ l o, p l o ↔ l = [] ∧ ∀ b ∈ o, b = a

private theorem Yields.keeps {α : Type} {p : Procedure α} {a} (h : Yields p a) {P : α → Prop} (good : P a) :
    p.Keeps fine P := fun l o run => Keeps.pure good l o ((h l o).1 run)

private theorem Yields.refines {S} {V : Display S Event} {α β : Type} {p : Procedure β} {b} (h : Yields p b)
    (quiet : Quiet V) {t : Alg S α} {a} (plain : t.Plain a) {R : α → β → Prop} (rel : R a b)
    (free : t.Notes ⊤ Uncounted := by uncounted) : Refines (t.Shown V) p R := fun l o run =>
  have ⟨l', o', run', rest⟩ := Refines.pure quiet plain rel free l o run
  ⟨l', o', (h l' o').2 run', rest⟩

/-- A value that is determined is chosen and written. -/
private theorem returns_any {α β : Type} {good : α → Prop} {a} (h : ∀ a', good a' ↔ a' = a) (f : α → β) :
    Yields (any good >>= fun a => pure (f a)) (f a) := by
  refine fun l o => ⟨?_, ?_⟩
  · rintro (⟨run, rfl⟩ | ⟨_, a', _, ⟨rfl, chosen⟩, ⟨rfl, same⟩, rfl⟩)
    exacts [⟨run.1, nofun⟩, ⟨rfl, (h _).1 (chosen a' rfl) ▸ same⟩]
  · rintro ⟨rfl, same⟩
    exact .inr ⟨[], a, [], ⟨rfl, fun _ e => Option.some.inj e ▸ (h a).2 rfl⟩, ⟨rfl, same⟩, rfl⟩

private theorem returns_line (q : Query (EN k)) (S : Submodule (EN k) (Fin 2 → EN k)) :
    Yields (.inr <$> writeSubmodule (thetaBasis k) (writeQuery q).1 q.lat (q.lat.saturatedCut S))
      (writeAnswer q (.inr S)) := returns_any (fun _ => (codes_query q).written_iff) _

private theorem lat_eq {q : Query (EN k)} {P} (h : IsPlaneQuery (thetaBasis k) (writeQuery q) P) : P = q.lat := by
  obtain ⟨q', same, rfl⟩ := eq_writeQuery h
  rw [Enc.Injective.inj ((writeQuery_spec q).1.symm.trans ((congrArg enc same).trans (writeQuery_spec q').1))]

/-- On other inputs nothing is shown and nothing is returned. -/
private theorem of_written {P : PlaneQuery (2 ^ k) → PlaneAnswer (2 ^ k) → Prop} (p)
    (h : ∀ q : Query (EN k), (rankTwo tower n k (writeQuery q)).Keeps fine (P (writeQuery q))) :
    (rankTwo tower n k p).Keeps fine (P p) := by
  by_cases written : ∃ q, p = writeQuery q
  · obtain ⟨q, rfl⟩ := written
    exact h q
  · cases k <;> exact .any_bind fun _ given => (written ((eq_writeQuery given).imp fun _ => And.left)).elim

/-! ## The case `N = 1` -/

section Base

variable (q : Query (EN k))

/-- The Gram matrix in the basis `b`. -/
private noncomputable abbrev gramIn (b : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℚ :=
  b.map (↑) * (writeQuery q).1.2.map (fun a => tr ((thetaBasis k).equivFun.symm a)) * bᵀ.map (↑)

private theorem gramIn_apply (b i j) : gramIn q b i j = val (q.gram.map tr) (b i) (b j) := by
  have entries : (writeQuery q).1.2.map (fun a => tr ((thetaBasis k).equivFun.symm a)) = q.gram.map tr :=
    congrArg (Matrix.map · tr) (map_coord_map q.gram)
  simp only [gramIn, entries, val, mul_apply, dotProduct, mulVec, Fin.sum_univ_two, map_apply, transpose_apply]
  ring

/-- The answer that is read from the basis `b`. -/
private noncomputable def baseAnswer (b : Tower.Pair) : Answer (EN k) :=
  if val (q.gram.map tr) b.1 b.1 < q.x⁻¹ then .inr (Submodule.span (EN k) {fun i => (b.1 i : EN k)})
  else .inl ((roundedForm (4 * q.x) (q.gram.map tr) b).map (↑))

private theorem reduced_iff {b : Matrix (Fin 2) (Fin 2) ℤ} :
    IsUnit b.det ∧ 2 * |gramIn q b 0 1| ≤ gramIn q b 0 0 ∧ gramIn q b 0 0 ≤ gramIn q b 1 1 ↔
      Pair.IsBasis (b 0, b 1) ∧ Pair.Reduced (q.gram.map tr) (b 0, b 1) := by
  simp only [gramIn_apply, det_fin_two]
  rfl

private theorem rounded_iff {b 𝔥 : Matrix (Fin 2) (Fin 2) ℤ} (unit : IsUnit b.det) :
    b * 𝔥 * bᵀ = (gramIn q b).map (fun a => round (4 * q.x * a)) ↔
      𝔥 = roundedForm (4 * q.x) (q.gram.map tr) (b 0, b 1) := by
  have rows : of ![b 0, b 1] = b := by ext i j; fin_cases i <;> rfl
  have values : (gramIn q b).map (fun a => round (4 * q.x * a)) =
      of fun i j => round (4 * q.x * val (q.gram.map tr) (![b 0, b 1] i) (![b 0, b 1] j)) := by
    ext i j
    rw [map_apply, gramIn_apply, of_apply, show ![b 0, b 1] = b from rows]
  have square : b.det * b.det = 1 := (sq _).symm.trans (Int.isUnit_sq unit)
  rw [roundedForm, rows, ← values]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [← e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, adjugate_mul, Matrix.mul_assoc, ← transpose_mul, adjugate_mul]
    simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, square, one_smul]
  · rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_adjugate, Matrix.mul_assoc, ← transpose_mul, mul_adjugate]
    simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, square, one_smul]

/-- Steps 2 and 3. -/
private theorem returns_base {b : Matrix (Fin 2) (Fin 2) ℤ} (unit : IsUnit b.det) : Yields
    (if gramIn q b 0 0 < q.x⁻¹ then .inr <$> writeSubmodule (thetaBasis k) (writeQuery q).1 q.lat
      (q.lat.saturatedCut (.span (EN k) {fun i => (b 0 i : EN k)}))
    else any (fun 𝔥 => b * 𝔥 * bᵀ = (gramIn q b).map fun a => round (4 * q.x * a)) >>= fun 𝔥 =>
      pure (.inl (𝔥.map fun z => (thetaBasis k).equivFun z))) (writeAnswer q (baseAnswer q (b 0, b 1))) := by
  rw [baseAnswer, gramIn_apply]
  split
  exacts [returns_line q _, returns_any (fun _ => rounded_iff q unit) _]

private theorem correct_baseAnswer (q : Query (EN 0)) {b : Tower.Pair} (hb : b.IsBasis)
    (hr : b.Reduced (q.gram.map tr)) {a₀ : ℚ} (ha : 6 ≤ a₀) : q.Correct a₀ (baseAnswer q b) := by
  have h1 := finrank_EN 0
  unfold baseAnswer
  split_ifs with h
  · have h0 : (fun i => (b.1 i : EN 0)) ≠ 0 := fun e => hb.fst_ne_zero (funext fun i => by simpa using congrFun e i)
    obtain ⟨v⟩ : Nonempty (Place (EN 0)) := inferInstance
    have e := sqAt_eq_val (h := q.lat.metric) h1 (plane_over q.r_pos q.t) 1 v b.1
    simp only [one_mulVec, transpose_one, Matrix.one_mul, Matrix.mul_one] at e
    have short : q.lat.metric.squaredNormAt v (fun i => (b.1 i : EN 0)) < (q.x : ℝ)⁻¹ := e.trans_lt (mod_cast h)
    have logs := log_lt_log (q.lat.metric.squaredNormAt_pos v h0) short
    refine ⟨finrank_span_singleton h0, lt_of_lt_of_eq ?_
      ((congrArg _ (cut_span_fst _ hb)).trans (deg_span h1 _ h0 v)).symm⟩
    rw [log_inv] at logs
    rw [Query.kappa]
    linarith
  · obtain ⟨integral, lower, upper⟩ := roundedForm_spec h1 q hb hr (not_lt.1 h) rfl
    have pos := totPos_gram q.r_pos q.t
    have one_le := q.one_le_x
    exact ⟨integral, (pos.smul_mono (by linarith)).trans lower, upper.trans (pos.smul_mono (by gcongr))⟩

private theorem base_keeps (q : Query (EN 0)) : (rankTwoBase (thetaBasis 0) (writeQuery q)).Keeps fine
    fun y => ∃ a, writeAnswer q a = y ∧ ∀ a₀ : ℚ, 6 ≤ a₀ → q.Correct a₀ a := by
  refine .any_bind fun P given => ?_
  obtain rfl := lat_eq given
  refine .any_bind fun b reduced => (returns_base q reduced.1).keeps ⟨_, rfl, fun a₀ => ?_⟩
  exact correct_baseAnswer q ((reduced_iff q).1 reduced).1 ((reduced_iff q).1 reduced).2

private theorem base_refines (quiet : Quiet V) (q : Query (EN 0)) :
    Refines ((base q).Shown V) (rankTwoBase (thetaBasis 0) (writeQuery q)) fun a y => writeAnswer q a = y := by
  refine .any_bind q.lat (isPlaneQuery q) (.bind (R := fun b b' => b = (b' 0, b' 1) ∧ IsUnit b'.det)
    (.of_asks quiet (gaussReduce_asks ⊥) ((gaussReduce_sure (gram_spec q).1).mono fun b h => ?_)) ?_)
  · have reduced := (reduced_iff q (b := of ![b.1, b.2])).2 h
    exact ⟨_, reduced, rfl, reduced.1⟩
  · rintro _ b ⟨rfl, unit⟩
    refine (returns_base q unit).refines quiet (a := baseAnswer q (b 0, b 1)) ?_ rfl
    unfold baseAnswer
    split <;> exact .step

end Base

/-! ## The case `N ≥ 2` -/

section Step

variable (q : Query (EN (k + 1))) {U : LatData (EN k) (Fin 4)} {x : WrittenLattice (2 ^ k) 4}

open Classical in
/-- Steps 2 and 3. -/
private theorem returns_step (codes : Codes U x) (β : Basis (Fin 4) (EN k) (Fin 2 → EN (k + 1))) (θ₁)
    (o : Approx.Output U) :
    let Y₁ := (((writtenOutput o).chain.map (submoduleOfRows (thetaBasis k) x U.lat)).find? (· ≠ ⊥)).getD ⊤
    Yields (if Y₁ ≠ ⊤ ∧ log (writeQuery q).2 / 2 < U.lat.metric.submoduleSlope Y₁.1 then
      .inr <$> writeSubmodule (thetaBasis (k + 1)) (writeQuery q).1 q.lat (q.lat.saturatedCut (lineSpace β θ₁ Y₁.span))
    else pure (.inl ((liftForm β θ₁ ((writtenOutput o).form.map (thetaBasis k).equivFun.symm)).map
      (thetaBasis (k + 1)).equivFun))) (writeAnswer q (answerOf θ₁ q β U o)) := by
  intro Y₁
  have chain : (writtenOutput o).chain.map (submoduleOfRows (thetaBasis k) x U.lat) = o.𝒲.map U.lat.saturatedCut :=
    List.map_map.trans (List.map_congr_left fun S _ => spelled_written codes.rows S)
  have first : Y₁ = U.lat.saturatedCut o.first := by
    unfold Y₁
    rw [chain]
    simp only [List.find?_map, Function.comp_def, ne_eq, HermitianLattice.saturatedCut_eq_bot,
      Approx.Output.first]
    cases List.find? _ o.𝒲 <;> simp
  have top : U.lat.saturatedCut o.first = ⊤ ↔ o.first = ⊤ := by
    rw [← HermitianLattice.saturatedCut_top, HermitianLattice.saturatedCut_injective.eq_iff]
  simp only [first, answerOf, ne_eq, top, HermitianLattice.span_saturatedCut, writtenOutput, map_coord_map]
  split_ifs with h h' h'
  exacts [returns_line q _, (h' h).elim, (h h').elim, fun _ _ => .rfl]

private theorem parOk (k : ℕ) : Approx.ParOk (2 ^ k, 4, 1) := ⟨Nat.one_le_two_pow, by norm_num, one_pos, le_rfl⟩

private theorem threshold_eq (N : ℕ) : 2 ^ 880 * roundingFactor N ^ 4 = Const.Ca * Theta0 N N ^ 4 := by
  rw [Const.cast_Ca, roundingFactor, Theta0, sq (N : ℝ), mul_assoc 2 (N : ℝ)]

/-- The bound for the numbers `D`. -/
private theorem columns_le {p : ApproxNumbers 4} (allowed : p.IsAllowed (2 ^ k) 1) :
    p.D ≤ (2 * 2 ^ (k + 1)) ^ (4 + 27700000 * 17) := by
  have near : (p.M : ℝ) ≤ 4 * exp (27700000 * (log (2 * (2 ^ k : ℕ)) + 4 ^ 2)) := by
    simpa only [Rat.cast_natCast, Rat.cast_one, div_one, log_one, add_zero, Nat.cast_ofNat] using allowed.M.2.2
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = 2 * 2 ^ (k + 1) := ⟨_, rfl⟩
  have pos := k.two_pow_pos
  have four : (4 : ℝ) ≤ X := mod_cast by omega
  have one : 1 ≤ log X := (le_log_iff_exp_le (by linarith)).2 (exp_one_lt_three.le.trans (by linarith))
  have half : log (2 * (2 ^ k : ℕ)) ≤ log X := log_le_log (by positivity) (mod_cast by omega)
  have power : exp (27700000 * (log (2 * (2 ^ k : ℕ)) + 4 ^ 2)) ≤ X ^ (27700000 * 17) := by
    rw [← exp_log (show (0 : ℝ) < X by linarith), ← exp_nat_mul]
    push_cast at half ⊢
    exact exp_le_exp.2 (by linarith)
  have le : (p.M : ℝ) ≤ 4 * X ^ (27700000 * 17) := near.trans (by gcongr)
  rw [ApproxNumbers.D, ← hX, pow_add, ← Nat.cast_le (α := ℝ)]
  generalize 27700000 * 17 = n at le ⊢
  push_cast
  nlinarith [pow_le_pow_left₀ zero_le_four four 4, pow_nonneg X.cast_nonneg n (M₀ := ℝ)]

variable {𝒪 : Oracles (2 ^ k)}

private theorem step_keeps {p : ApproxNumbers 4} (allowed : p.IsAllowed (2 ^ k) 1)
    (samples : ∀ I, (𝒪.sample I).Keeps fine ⊤) (planes : ∀ p, (𝒪.plane p).Keeps fine ⊤)
    (start : ∀ D ≤ (2 * 2 ^ (k + 1)) ^ (4 + 27700000 * 17), fine (.approx D)) (outer : fine .outerIteration)
    (found : fine .newSubmodule) (step : fine .descentStep) :
    (rankTwoStep (thetaBasis (k + 1)) (thetaBasis k) (θ₁ k) 𝒪 p (writeQuery q)).Keeps fine fun y =>
      ∃ a, writeAnswer q a = y ∧
        ∀ a₀ : ℚ, Const.Ca * Theta0 (2 ^ (k + 1) : ℕ) (2 ^ (k + 1) : ℕ) ^ 4 ≤ a₀ → q.Correct a₀ a := by
  refine .any_bind fun P given => ?_
  obtain rfl := lat_eq given
  refine .any_bind ?_
  rintro ⟨β, x, _⟩ ⟨encoded, points, metric⟩
  obtain ⟨U, rfl, codes⟩ := encoded.exists_codes
  have res : IsRes β q.lat U.lat := ⟨points, q.gram, plane_over q.r_pos q.t, by
    rw [← map_coord_map q.gram, ← show _ = resGram β ((q.gram.map coord).map _) from metric, codes.gram]
    exact U.over⟩
  refine (approx_keeps codes ((isAllowed_iff (parOk k)).1 allowed) samples planes (start _ (columns_le allowed)) outer
    found step).bind ?_
  rintro _ ⟨o, rfl, good, scale⟩
  exact (returns_step q codes β _ o).keeps ⟨_, rfl, fun _ =>
    correct_answerOf q good scale res (Nat.pow_le_pow_right two_pos k.le_succ)⟩

private theorem step_refines {V} (sees : Sees V 𝒪) : Refines ((step k q).Shown V)
    (rankTwoStep (thetaBasis (k + 1)) (thetaBasis k) (θ₁ k) 𝒪 (numbersOf k 4 1) (writeQuery q))
    fun a y => writeAnswer q a = y := by
  obtain ⟨x, codes⟩ := exists_codes (resData q)
  obtain ⟨v⟩ : Nonempty (Place (EN k)) := inferInstance
  have metric : (resData q).T = resGram (resBasis (resMat q)) q.gram := Matrix.map_injective v.injective
    (((resData q).over v).symm.trans (lat_resData q ▸ (plane_over q.r_pos q.t).res _ v))
  refine .plain_bind sees.toQuiet (plain_resText q) <| .any_bind q.lat (isPlaneQuery q) <|
    .any_bind (resBasis (resMat q), x, (resData q).lat) ⟨codes.given, (isRes_resData q).mod,
      codes.gram.trans (metric.trans (congrArg _ (map_coord_map q.gram).symm))⟩ <|
    .bind (approx_refines codes (parOk k) sees) ?_
  rintro o _ rfl
  exact (returns_step q codes _ _ o).refines sees.toQuiet (plain_readAnswer ..) rfl

end Step

theorem isAllowed_plane (k : ℕ) : (numbersOf k 4 1).IsAllowed (2 ^ k) 1 := isAllowed_numbersOf (parOk k)

theorem weights_plane (k : ℕ) : (numbersOf k 4 1).w = weight 4 := rfl

private theorem rankTwo_succ : rankTwo tower n (k + 1) =
    rankTwoStep (thetaBasis (k + 1)) (thetaBasis k) (θ₁ k) ⟨fun I => call I, rankTwo tower n k⟩ (n k) :=
  congrArg (rankTwoStep _ _ · _ _) (thetaBasis_apply ..)

/-- Proposition 23.5 (a). -/
theorem rankTwo_keeps : ∃ C : ℕ, ∀ n : ℕ → ApproxNumbers 4, (∀ k, (n k).IsAllowed (2 ^ k) 1) → ∀ k p,
    (rankTwo tower n k p).Keeps (fun e => ∀ D, e = .approx D → D ≤ (2 * 2 ^ k) ^ C)
    fun y => ∀ U (a₀ : ℚ), IsPlaneQuery (thetaBasis k) p U → 2 ^ 880 * roundingFactor (2 ^ k) ^ 4 ≤ a₀ →
      IsCorrectAnswer (thetaBasis k) a₀ p U y := by
  refine ⟨4 + 27700000 * 17, fun n allowed k => ?_⟩
  generalize hC : 4 + 27700000 * 17 = C
  suffices ∀ q : Query (EN k), (rankTwo tower n k (writeQuery q)).Keeps
      (fun e => ∀ D, e = .approx D → D ≤ (2 * 2 ^ k) ^ C) fun y => ∃ a, writeAnswer q a = y ∧
        ∀ a₀ : ℚ, Const.Ca * Theta0 (2 ^ k : ℕ) (2 ^ k : ℕ) ^ 4 ≤ a₀ → q.Correct a₀ a by
    refine fun p => of_written (P := fun p y => ∀ U (a₀ : ℚ), IsPlaneQuery (thetaBasis k) p U →
      2 ^ 880 * roundingFactor (2 ^ k) ^ 4 ≤ a₀ → IsCorrectAnswer (thetaBasis k) a₀ p U y) p fun q => (this q).imp ?_
    rintro _ ⟨a, rfl, correct⟩ U a₀ given le
    refine lat_eq given ▸ correct_iff.2 (correct a₀ ?_)
    rw [← threshold_eq]
    exact_mod_cast le
  induction k with
  | zero =>
    refine fun q => (base_keeps q).imp fun _ => .imp fun _ => .imp_right fun correct a₀ le => correct a₀ ?_
    have one_le : 1 ≤ Theta0 1 1 ^ 4 := one_le_pow₀ (by linarith [le_Theta0 le_rfl le_rfl])
    rw [pow_zero, Nat.cast_one] at le
    exact_mod_cast (show (6 : ℝ) ≤ Const.Ca from mod_cast Const.six_le_Ca).trans
      ((le_mul_of_one_le_right (by positivity) one_le).trans le)
  | succ k ih =>
    refine fun q => rankTwo_succ ▸ step_keeps q (allowed k) (fun I => (Keeps.call I).mono ?_ fun _ => id)
      (fun p => of_written (P := ⊤) p fun q =>
        (ih q).mono (fun e few D same => (few D same).trans ?_) fun _ _ => trivial)
      (fun D le _ same => Event.approx.inj same ▸ hC ▸ le) nofun nofun nofun
    · rintro _ bit _ rfl
      cases bit
    · exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right two_pos k.le_succ)) C

/-- The text of the library follows the construction. -/
theorem rankTwo_refines {V} (sees : SeesSamples V fun I => call I) (k : ℕ) (q : RankTwo.Query (EN k)) :
    Refines ((RankTwo.rankTwo k q).Shown V) (rankTwo tower (numbersOf · 4 1) k (writeQuery q))
      fun a y => writeAnswer q a = y := by
  induction k with
  | zero => exact base_refines sees.toQuiet q
  | succ k ih =>
    obtain ⟨V', both, same⟩ := sees.answer ih
    exact rankTwo_succ ▸ (same (step k q)).symm ▸ step_refines q both

end QL.P01
