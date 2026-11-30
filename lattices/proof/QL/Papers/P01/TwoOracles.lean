/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.Written

/-! # Programs with a sampling oracle and a rank-two oracle: from the library to `PaperDetails` -/

public section

namespace QL.P01

open NumberField Module Matrix Common Common.Letter ModuleLattices Part3 _root_.QL.RankTwo

section Respell

variable {I I' : Type} {O : I → Type} {O' : I' → Type} [Enc I] [Enc I'] [∀ q, Enc (O q)] [∀ q, Enc (O' q)]
  [∀ q, Enc.Injective (O' q)] {query : I' → I} {answer : ∀ q, O' q → O (query q)}

variable (answer) in
/-- The laws `L` are those of `L'`, with the answers written otherwise. -/
@[expose] def Pulls (L : OracleClass I O) (L' : OracleClass I' O') : Prop :=
  ∀ q, ∀ μ ∈ L (query q), ∃ ν ∈ L' q, μ = ν.map (Option.map (answer q))

variable (queries : ∀ q, enc (query q) = enc q) (answers : ∀ q y, enc (answer q y) = enc y)
include queries answers

theorem Pulls.kept {L L' u u'} {log : List (BitVec (64 * 1) × BitVec (64 * 1))} (h : Pulls answer L L')
    (same : ∀ q, u (query q) = u' q) (kept : AnswersFit L u log) : AnswersFit L' u' log :=
  fun e earlier q last fetch asked => by
  have now := kept e earlier (query q) last fetch (asked.trans (congrArg BinaryTree.prefixCode (queries q)).symm)
  revert now
  cases bit e.2
  case some => exact fun short => same q ▸ short
  rintro ⟨μ, mem, possible⟩
  obtain ⟨ν, mem', rfl⟩ := h q μ mem
  obtain ⟨o, occurs, found⟩ := (PMF.mem_support_map_iff ..).1 possible
  suffices same : o = Letter.read (pending earlier).2 from ⟨ν, mem', same ▸ occurs⟩
  obtain _ | y := o
  · refine (Option.eq_none_iff_forall_ne_some.2 fun y spelt => ?_).symm
    have code : ∃ z : O (query q), bitsOf z = (pending earlier).2 :=
      ⟨answer q y, (congrArg BinaryTree.prefixCode (answers q y)).trans (bitsOf_of_read spelt)⟩
    rw [Letter.read, dite_eq_left code] at found
    cases found
  · exact (read_eq_some.2 ((congrArg BinaryTree.prefixCode (answers q y)).symm.trans (bitsOf_of_read found.symm))).symm

private theorem respell {α β : Type} [Enc α] [Enc β] {P} {x : α} {L₁ L₂ L₁' L₂' u u' ok ok' N} {good : β → Prop}
    (h : SolvesByLetters P x L₁' L₂' u' ok' good N) (any : Pulls answer L₁ L₁') (fair : Pulls answer L₂ L₂')
    (same : ∀ q, u (query q) = u' q) (asked : ∀ q, ok' q → ok (query q)) : SolvesByLetters P x L₁ L₂ u ok good N where
  classical := h.classical
  sure := h.sure.imp fun _ sure 𝒪 T m r hr ⟨n, kept⟩ =>
    (sure 𝒪 T m r hr ⟨n, any.kept queries answers (fun _ => rfl) kept⟩).imp_left fun spelt e earlier last fetch =>
      have ⟨q, fine, string⟩ := spelt e earlier last fetch
      ⟨query q, asked q fine, string.trans (congrArg BinaryTree.prefixCode (queries q)).symm⟩
  steps K speaks kept := by
    refine h.steps K ⟨fun t possible => (speaks.1 t possible).imp fun _ => fair.kept queries answers fun _ => rfl,
      fun t q now => ?_⟩ fun t possible => fair.kept queries answers same (kept t possible)
    obtain ⟨ends, μ, mem, law⟩ := speaks.2 t (query q)
      (now.trans (congrArg (·, []) (congrArg BinaryTree.prefixCode (queries q)).symm))
    obtain ⟨ν, mem', rfl⟩ := fair q μ mem
    have injective : Function.Injective (Option.map (answer q)) := Option.map_injective fun y y' e =>
      Enc.Injective.inj ((answers q y).symm.trans ((congrArg enc e).trans (answers q y')))
    refine ⟨ends, ν,
      mem', fun y => ((congrArg (answerProbability K t) (congrArg BinaryTree.prefixCode (answers q y)).symm).trans
      (law (answer q y))).trans ?_⟩
    rw [PMF.map_apply, tsum_eq_single (some y) fun o ne => ite_eq_right fun e => ne (injective (a₂ := some y) e.symm)]
    exact ite_eq_left rfl

end Respell

variable {k : ℕ}

private theorem mem_one_iff {y : EN k} :
    y ∈ (1 : FractionalIdealOf (EN k)) ↔ y ∈ Submodule.span ℤ (Set.range fun j : Fin (2 ^ k) => theta k j) := by
  refine ⟨fun hy => ?_, fun hy => isIntegral_iff_mem_one.1 ?_⟩
  · choose z hz using isIntegral_iff_coord.1 (isIntegral_iff_mem_one.2 hy)
    refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨z, .trans ?_ ((thetaBasis k).sum_repr y)⟩
    exact Finset.sum_congr rfl fun j _ => by rw [thetaBasis_apply, show (thetaBasis k).repr y j = _ from hz j,
      Int.cast_smul_eq_zsmul]
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hy
    exact .sum _ fun j _ => (isIntegral_theta k j).zsmul _

/-- An input of the rank-two oracle, written by coordinates. -/
@[expose] noncomputable def writeQuery (q : Query (EN k)) : PlaneQuery (2 ^ k) :=
  ((fun _ => (1, 1), q.gram.map coord), q.x)

/-- An answer, written by coordinates. -/
@[expose] noncomputable def writeAnswer (q : Query (EN k)) : Answer (EN k) → PlaneAnswer (2 ^ k) :=
  Sum.map (·.map coord) fun S => q.data.written S

theorem isPlaneQuery (q : Query (EN k)) : IsPlaneQuery (thetaBasis k) (writeQuery q) q.lat := by
  have vector (i j) : idealVector (thetaBasis k) (writeQuery q).1 i j = theta k j := by
    rw [← thetaBasis_apply, ← (thetaBasis k).equivFun.symm_apply_apply (thetaBasis k j)]
    refine congrArg (thetaBasis k).equivFun.symm (funext fun t => ?_)
    rw [Basis.equivFun_self]
    simp [writeQuery, one_apply]
  obtain ⟨i, hi⟩ := q.x_pow
  obtain ⟨j, hj⟩ := q.r_pow
  have exact {x : ℚ} {n : ℤ} (h : (x : ℝ) = 2 ^ n) : x = 2 ^ n := Rat.cast_injective (α := ℝ) (by simpa using h)
  have power : (q.r : EN k) = 2 ^ j := by simp [exact hj]
  refine ⟨⟨fun i => ⟨isHNF_one, ⟨le_rfl, fun j => ?_⟩, fun _ => And.left⟩, fun y => ?_, fun v => ?_⟩, rfl, q.one_le_x,
    i, j, q.t, exact hi, ?_⟩
  · rw [vector]
    simpa [writeQuery] using isIntegral_theta k j
  · simp only [funext (vector _)]
    exact mem_directSumOfIdeals.trans (forall_congr' fun _ => mem_one_iff)
  · exact (congrArg (Matrix.map · v) (map_coord_map q.gram)).symm
  · exact (map_coord_map q.gram).trans (power ▸ rfl)

private theorem eq_data {q : Query (EN k)} {D : LatData (EN k) (Fin 2)} (same : D.lat = q.lat) : D = q.data := by
  obtain ⟨v⟩ : Nonempty (Place (EN k)) := inferInstance
  have ideals : D.ideal = fun _ => 1 := funext fun i => FractionalIdeal.ext fun y => by
    have points (𝔞 : Fin 2 → FractionalIdealOf (EN k)) : Pi.single i y ∈ directSumOfIdeals 𝔞 ↔ y ∈ 𝔞 i :=
      mem_directSumOfIdeals.trans ⟨fun all => by simpa using all i, fun hy j => by
        obtain rfl | ne := eq_or_ne j i
        exacts [by simpa using hy, by simpa [ne] using (𝔞 j).zero_mem]⟩
    exact (points _).symm.trans
      ((SetLike.ext_iff.1 (congrArg HermitianLattice.carrierModule same) _).trans (points fun _ => 1))
  have metric : D.T = q.gram :=
    Matrix.map_injective v.injective ((D.over v).symm.trans (congrArg (·.metric.gram v) same))
  obtain ⟨_, _, _, _⟩ := D
  cases ideals
  cases metric
  rfl

private theorem written_eq {U U' : LatData (EN k) (Fin 2)} (e : U.ideal = U'.ideal) (S) :
    U.written S = U'.written S := by
  cases U
  cases U'
  cases e
  rfl

theorem writeQuery_spec (q : Query (EN k)) : enc (writeQuery q) = enc q ∧
    ∀ rows, q.data.rows rows = rows.map (rowVector (thetaBasis k) (writeQuery q).1) := by
  obtain ⟨D, lattice, string, rows⟩ := (isPlaneQuery q).1.exists_data
  obtain rfl := eq_data lattice
  exact ⟨congrArg₂ BinaryTree.cons string.symm rfl, rows⟩

theorem eq_writeQuery {p : PlaneQuery (2 ^ k)} {U} (h : IsPlaneQuery (thetaBasis k) p U) :
    ∃ q : Query (EN k), p = writeQuery q ∧ U = q.lat := by
  obtain ⟨written, free, one_le, i, j, t, number, metric⟩ := h
  let q : Query (EN k) := ⟨2 ^ j, t, p.2, ⟨j, by simp⟩, ⟨i, by simp [number]⟩, one_le⟩
  have lattice : U = q.lat := HermitianLattice.ext free (Metric.ext (funext fun v => (written.2.2 v).trans
    (congrArg (Matrix.map · v) (metric.trans (by simp [q, RankTwo.gram])))))
  obtain ⟨D, same, string, -⟩ := written.exists_data
  obtain rfl := eq_data (same.trans lattice)
  exact ⟨q, Enc.Injective.inj ((congrArg₂ BinaryTree.cons string.symm rfl).trans (writeQuery_spec q).1.symm), lattice⟩

theorem card_index (q : Query (EN k)) : Enumeration.card q.data.ZIdx = 2 * 2 ^ k := by
  have rank : zrk ((1 : FractionalIdealOf (EN k)) : Submodule (ON k) (EN k)) = 2 ^ k :=
    (congrArg (fun P : Submodule ℤ (EN k) => finrank ℤ P) (Submodule.ext fun _ => mem_one_iff)).trans
      ((finrank_span_eq_card ((linearIndependent_theta k).restrict_scalars' ℤ)).trans (Fintype.card_fin _))
  rw [← Fintype.card_fin (Enumeration.card _), Fintype.card_congr (Enumeration.equiv _), Fintype.card_sigma]
  exact (Finset.sum_congr rfl fun _ _ => (Fintype.card_fin _).trans rank).trans (by simp)

theorem written_read {δ} {D : LatData (EN k) (Fin δ)} {r n : ℕ} (e : n = Enumeration.card D.ZIdx)
    {H : Matrix (Fin r) (Fin n) ℤ} (hermite : IsHNF H) {rows} (listed : rows = .ofFn fun i => .ofFn (H i))
    (basis : (D.lat.saturatedCut (D.read rows)).1.restrictScalars ℤ = .span ℤ {y | y ∈ D.rows rows}) :
    D.written (D.read rows) = rows := by
  subst e
  have form : IsHNF H := hermite
  have injective : Function.Injective (latticePoint D.zBasis) :=
    (D.isZBasis_zBasis.indep.restrict_scalars' ℤ).fintypeLinearCombination_injective
  have span : LatData.relSub (D.lat.saturatedCut (D.read rows)) = rowSpan H := by
    rw [LatData.relSub, basis, ← Submodule.comap_map_eq_of_injective injective (rowSpan H), rowSpan,
      Submodule.map_span, ← Set.range_comp]
    refine congrArg (fun s => (Submodule.span ℤ s).comap _) (Set.ext fun y => ?_)
    simp [listed, LatData.rows, List.getD_eq_getElem?_getD]
    rfl
  have unique {s} (rank : s = r) : (List.ofFn fun i => List.ofFn (hnfBasis s (rowSpan H) i)) = rows := by
    subst rank
    rw [form.hnfBasis_rowSpan, listed]
  exact (congrArg (fun P => List.ofFn fun i => List.ofFn (hnfOf P i)) span).trans (unique form.finrank_rowSpan)

theorem spelled_eq (q : Query (EN k)) (rows) :
    submoduleOfRows (thetaBasis k) (writeQuery q).1 q.lat rows = q.data.lat.saturatedCut (q.data.read rows) := by
  rw [submoduleOfRows, ← (writeQuery_spec q).2]
  rfl

theorem exists_answer {q : Query (EN k)} {y} (h : IsPlaneAnswer (thetaBasis k) (writeQuery q) q.lat y) :
    ∃ a, writeAnswer q a = y := by
  obtain M | rows := y
  · exact ⟨.inl (M.map (thetaBasis k).equivFun.symm),
      congrArg Sum.inl (Matrix.ext fun _ _ => (thetaBasis k).equivFun.apply_symm_apply _)⟩
  obtain ⟨⟨r, H, hermite, listed⟩, basis⟩ := h
  rw [Generate, spelled_eq, ← (writeQuery_spec q).2] at basis
  have back := written_read (card_index q).symm hermite listed basis
  generalize q.data.read rows = S at back
  exact ⟨.inr S, congrArg Sum.inr back⟩

theorem isPlaneAnswer (q : Query (EN k)) (S) :
    IsPlaneAnswer (thetaBasis k) (writeQuery q) q.lat (.inr (q.data.written S)) :=
  isHNFBasis_written (D := q.data) (writeQuery_spec q).2 S

private theorem form_iff {q : Query (EN k)} {a₀ : ℚ} {H} : (q.lat.IsIntegralForm H ∧ ∀ v : Place (EN k),
    q.lat.IsAtMostAt v ((1 / 3 : ℝ) • q.gram.map v) (H.map v) ∧
      q.lat.IsAtMostAt v (H.map v) ((a₀ * q.x : ℝ) • q.gram.map v)) ↔
      q.IsForm a₀ H := by
  have full : q.lat.Full := inferInstanceAs q.data.lat.Full
  have symm (v : Place (EN k)) (c : ℝ) : (c • q.gram.map v).IsSymm := ((isSymm_gram q.r q.t).map v).smul c
  have lower (h : H.IsSymm) : (∀ v : Place (EN k), q.lat.IsAtMostAt v ((1 / 3 : ℝ) • q.gram.map v) (H.map v)) ↔
      TotLe (((1 / 3 : ℚ) : EN k) • q.gram) H := by
    rw [smul_totLe_iff, show ((1 / 3 : ℚ) : ℝ) = 1 / 3 by norm_num]
    exact forall_congr' fun v => q.lat.leAt_iff_le (symm v _) (h.map v)
  have upper (h : H.IsSymm) : (∀ v : Place (EN k), q.lat.IsAtMostAt v (H.map v) ((a₀ * q.x : ℝ) • q.gram.map v)) ↔
      TotLe H (((a₀ * q.x : ℚ) : EN k) • q.gram) := by
    rw [totLe_smul_iff, Rat.cast_mul]
    exact forall_congr' fun v => q.lat.leAt_iff_le (h.map v) (symm v _)
  exact ⟨fun h => ⟨h.1, (lower h.1.symm).1 fun v => (h.2 v).1, (upper h.1.symm).1 fun v => (h.2 v).2⟩, fun h =>
    ⟨h.integral, fun v => ⟨(lower h.integral.symm).2 h.lower v, (upper h.integral.symm).2 h.upper v⟩⟩⟩

theorem correct_iff {q : Query (EN k)} {a₀ : ℚ} {a : Answer (EN k)} :
    IsCorrectAnswer (thetaBasis k) a₀ (writeQuery q) q.lat (writeAnswer q a) ↔ q.Correct a₀ a := by
  obtain H | S := a
  · refine (and_iff_right trivial).trans (.trans ?_ form_iff)
    simp only [writeAnswer, Sum.map_inl, Sum.elim_inl, map_coord_map]
    rfl
  · refine (and_iff_right (isPlaneAnswer q S)).trans ?_
    simp only [writeAnswer, Sum.map_inr, Sum.elim_inr, spelled_eq]
    rw [q.data.read_written S, q.data.lat.rk_saturatedCut S]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.finrank_eq, h.lt_deg⟩⟩

private theorem enc_sum {α β α' β' : Type} [Enc α] [Enc β] [Enc α'] [Enc β'] {f : α → α'} {g : β → β'}
    (left : ∀ a, enc (f a) = enc a) (right : ∀ b, enc (g b) = enc b) : ∀ x, enc (Sum.map f g x) = enc x
  | .inl a => congrArg (BinaryTree.cons _) (left a)
  | .inr b => congrArg (BinaryTree.cons _) (right b)

private theorem enc_rows {D D' : LatData (EN k) (Fin 2)} (e : D.ideal = D'.ideal) (S : D'.Sub) :
    enc (D.written S) = enc S := congrArg enc (written_eq e S)

/-- In both data all coefficient ideals are `1`. -/
theorem enc_writeAnswer (q : Query (EN k)) : ∀ a : Answer (EN k), enc (writeAnswer q a) = enc a :=
  enc_sum enc_map_coord (enc_rows (D := q.data) (D' := standard _) (.trans (b := fun _ => 1) rfl rfl))

@[expose] noncomputable def writeBoth : (bothSig k).Query → SamplingInstance ⊕ PlaneQuery (2 ^ k) :=
  Sum.map ofGiven writeQuery

@[expose] noncomputable def writeReply : ∀ q, (bothSig k).Answer q → Reply (2 ^ k) (writeBoth q)
  | .inl _ => id
  | .inr q => writeAnswer q

theorem pulls {samplers L allowed} {ans : AllowedAnswers (planeSig (EN k))}
    (le : ∀ I, samplers (ofGiven I) ⊆ PMF.map some '' L I)
    (read : ∀ q y, allowed (writeQuery q) q.lat y → ∃ a, ans q a ∧ writeAnswer q a = y) :
    Pulls writeReply (twoOracles (thetaBasis k) samplers allowed) (bothLaws L (.on ans))
  | .inl I, μ, mem => ⟨μ, le I mem, ((congrArg (PMF.map · μ) Option.map_id).trans μ.map_id).symm⟩
  | .inr q, _, ⟨μ, law, rfl⟩ => by
    classical
    choose! back fine same using fun y (occurs : y ∈ μ.support) => read q y (law _ (isPlaneQuery q) y occurs)
    refine ⟨_, ⟨μ.map back, fun a occurs => ?_, rfl⟩, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 occurs
      exact fine y hy
    · have again : (μ.map back).map (writeAnswer q) = μ := by
        rw [PMF.map_comp, ← μ.bind_pure_comp]
        refine (PMF.ext fun y => ?_).trans μ.bind_pure
        refine tsum_congr fun z => ?_
        by_cases occurs : z ∈ μ.support
        · rw [Function.comp, Function.comp, same z occurs]
          rfl
        · rw [Classical.not_not.1 occurs, zero_mul, zero_mul]
      exact (congrArg (PMF.map some) again.symm).trans ((PMF.map_comp ..).trans
        (PMF.map_comp some (μ.map back) (Option.map (writeAnswer q))).symm)

theorem bitSize_writeQuery (q : Query (EN k)) : bitSize (writeQuery q) = bitSize q :=
  congrArg (fun v : BinaryTree => v.prefixCode.length) (writeQuery_spec q).1

/-- With a correct rank-two oracle all calls are short. -/
theorem _root_.QL.Part3.Consults.solves_correct {α β : Type} [Enc α] [Enc β] {F c} {a₀ : ℚ} {x : α}
    {t : Alg (Two (EN k)) β} {good good' : β → Prop} {D b b' T₀ w B : ℕ} {u : Query (EN k) → ℕ} {T}
    (h : Consults F c a₀ x t good D b b' T₀) (sure : t.Sure ⊤ good') (short : ∀ y, good' y → bitSize y < w)
    (steps : VegasByLetters F x (bothLaws (gaussOn (IsBrief c)) (.on (correct a₀))) (Sum.elim (bitSize · ^ c) u) T)
    (samples : b ≤ B) (planes : b' ≤ B) :
    SolvesByLetters F x (bothLaws (.on (IsBrief c)) (.on (correct a₀)))
      (bothLaws (gaussOn (IsBrief c)) (.on (correct a₀))) (Sum.elim (bitSize · ^ c) u)
      (Sum.elim (bitSize · ≤ B) (bitSize · ≤ B)) good' T := by
  have fewer : ∀ y, bothLaws (.on (IsBrief c)) (.on (correct (E := EN k) a₀)) y ⊆ bothLaws (.on (IsBrief c)) (.on ⊤) y
    | .inl _ => le_rfl
    | .inr _ => Set.image_mono fun _ _ _ _ => trivial
  have spoken_sure (q : (Two (EN k)).Query) :
      (spokenTwo q).Sure (Letter.possible (bothLaws (.on (IsBrief c)) (.on (correct a₀))))
        ((((IsBrief c).add ⊤ : AllowedAnswers SamplingAndCoins).add (correct a₀)) q) := by
    obtain (I | n) | q := q
    case inl.inr => exact fun _ _ => trivial
    all_goals
      rintro _ ⟨_, ⟨_, ⟨μ, mem, rfl⟩, drawn⟩, rfl⟩
      obtain ⟨y, occurs, rfl⟩ := (PMF.mem_support_map_iff ..).1 drawn
      exact mem y occurs
  refine .of_text h.classical (fun m => (h.executes m).mono fun l o _ run said =>
    ⟨o, Behavior.to_loose (run.imp_right (.imp_right fun lost n kept => lost n (kept.mono fewer))), said⟩)
    (fun O T r hr ⟨n, kept⟩ => h.begun O T r hr ⟨n, kept.mono fewer⟩)
    (Alg.Asks.subst_asked (fun q _ => spoken_sure q) ?_) (sure.subst_asked fun _ _ _ _ => trivial) steps short
  rintro ((I | n) | q) asked
  exacts [.bind (.ask (le_trans (h.lengths _ asked) samples)) fun _ _ => .pure, .ask trivial,
    .bind (.ask (le_trans (h.lengths _ asked) planes)) fun _ _ => .pure]

/-- The form for two oracles. -/
theorem withTwoOracles_of_solves {α β : Type} [Enc α] [Enc β] {F c} {a₀ : ℚ} {x : α} {good : β → Prop}
    {u : Query (EN k) → ℕ} {ok : Query (EN k) → Prop} {asked} {D B : ℕ} {T : ℝ}
    (room : ∀ q a, q.Correct a₀ a → bitSize a ≤ u q) (total : ∀ q : Query (EN k), ∃ a, q.Correct a₀ a)
    (h : SolvesByLetters F x (bothLaws (.on (IsBrief c)) (.on ⊤)) (bothLaws (gaussOn (IsBrief c)) (.on (correct a₀)))
      (Sum.elim (bitSize · ^ c) u) (Sum.elim (fun I => I.Valid ∧ 1 ≤ I.D ∧ I.D ≤ D) ok) good (.ofReal T))
    (h' : SolvesByLetters F x (bothLaws (.on (IsBrief c)) (.on (correct a₀)))
      (bothLaws (gaussOn (IsBrief c)) (.on (correct a₀))) (Sum.elim (bitSize · ^ c) u)
      (Sum.elim (bitSize · ≤ B) (bitSize · ≤ B)) good (.ofReal T))
    (known : ∀ q, ok q → asked (writeQuery q)) : WithTwoOracles (thetaBasis k) F c a₀ x good asked D B T := by
  have injective : Function.Injective (writeQuery (k := k)) := fun q q' e =>
    Enc.Injective.inj ((writeQuery_spec q).1.symm.trans ((congrArg enc e).trans (writeQuery_spec q').1))
  have read (q : Query (EN k)) y (right : IsCorrectAnswer (thetaBasis k) a₀ (writeQuery q) q.lat y) :
      ∃ a, correct a₀ q a ∧ writeAnswer q a = y :=
    (exists_answer right.1).imp fun a e => ⟨correct_iff.1 (by rwa [e]), e⟩
  have length (q : Query (EN k)) a : bitSize (writeAnswer q a) = bitSize a :=
    congrArg (fun v : BinaryTree => v.prefixCode.length) (enc_writeAnswer q a)
  obtain ⟨room', posed, idle⟩ : ∃ room' : PlaneQuery (2 ^ k) → ℕ, (∀ q, room' (writeQuery q) = u q) ∧
      ∀ p, (¬∃ q, writeQuery q = p) → room' p = bitSize (.inl 0 : PlaneAnswer (2 ^ k)) :=
    ⟨_, injective.extend_apply u _, Function.extend_apply' u fun _ => _⟩
  have queries : ∀ q : (bothSig k).Query, enc (writeBoth q) = enc q :=
    Sum.rec (fun _ => rfl) fun q => congrArg _ (writeQuery_spec q).1
  have answers : ∀ (q : (bothSig k).Query) y, enc (writeReply q y) = enc y := Sum.rec (fun _ _ => rfl) enc_writeAnswer
  have same : ∀ q : (bothSig k).Query, Sum.elim (bitSize · ^ c) room' (writeBoth q) = Sum.elim (bitSize · ^ c) u q :=
    Sum.rec (fun _ => rfl) posed
  have any := respell queries answers h
    (pulls samplers_le fun q y any => (exists_answer any).imp fun _ e => ⟨trivial, e⟩) (pulls gaussians_le read) same
    (ok := Sum.elim (fun I => I.IsValid ∧ I.rank ≤ D) fun q => asked q ∧ ∃ U, IsPlaneQuery (thetaBasis k) q U)
    (Sum.rec (fun _ ⟨valid, pos, le⟩ => ⟨isValid_iff.2 ⟨valid, pos⟩, le⟩) fun q fine =>
      ⟨known q fine, _, isPlaneQuery q⟩)
  refine ⟨room', fun p U y query right => ?_, fun p => ?_, any, respell queries answers h' (pulls samplers_le read)
    (pulls gaussians_le read) same (Sum.rec (fun _ => id) fun q => (bitSize_writeQuery q).trans_le),
    afterEveryHistory any.steps⟩
  · obtain ⟨q, rfl, rfl⟩ := eq_writeQuery query
    obtain ⟨a, fine, rfl⟩ := read q y right
    exact (length q a).trans_le ((room q a fine).trans_eq (posed q).symm)
  · by_cases written : ∃ q, writeQuery q = p
    · obtain ⟨q, rfl⟩ := written
      obtain ⟨a, fine⟩ := total q
      refine ⟨writeAnswer q a, fun U query => ?_, (length q a).trans_le ((room q a fine).trans_eq ?_)⟩
      · obtain ⟨q', same, rfl⟩ := eq_writeQuery query
        exact injective same ▸ correct_iff.2 fine
      · exact (posed q).symm
    · exact ⟨.inl 0, fun U query => absurd ((eq_writeQuery query).imp fun _ h => h.1.symm) written,
        (idle p written).ge⟩

end QL.P01
