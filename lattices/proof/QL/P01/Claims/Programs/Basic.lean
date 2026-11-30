/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Claims.Programs.Stopped
import QL.P01.Decode.Lattice.VJ
import QL.P01.Dense.Sivp
import QL.P01.Zero.Trusted.Finder
public import QLStatement.P01.Side.Held
import QL.Close.Short.AskWord
import QL.Num.Logs.Basic
import QL.Algo.Lattice.Data.Words
import QL.P01.Claims.Programs.WithOracle
public import QL.Text.Alg.Hosted.Shown
import QL.Lattice.Filtration.NdMax

/-! # Claims on algorithms and programs in the running text of Sections 9 and 11 -/

public section

namespace QL

open Alg Crypto

/-! ## The text after Theorem A -/

section Constant

variable {α β : Type} [Enc α] [Enc β] {V : Prog Empty Empty} {C C' : ℕ} {x : α} {y : β}

private theorem word_pow_le {κ : ℕ} (hκ : 1 ≤ κ) (le : C ≤ C') : (64 * κ) ^ C ≤ (64 * κ) ^ C' :=
  Nat.pow_le_pow_right (by omega) le

theorem PolyTime.mono (h : PolyTime V C) (le : C ≤ C') : PolyTime V C' :=
  fun _ hκ input => ⟨h.classical, fun O => (h.uses hκ).time.mono (word_pow_le hκ le) O _ input trivial⟩

theorem Maps.mono (h : Maps V C x y) (le : C ≤ C') : Maps V C' x y := fun κ input given =>
  (h κ input given).mono (word_pow_le given.begins.pos le)

theorem MapsBy.mono {t : Alg noInterface β} (h : MapsBy V C x t) (le : C ≤ C') : MapsBy V C' x t := fun κ input given =>
  have longer := word_pow_le given.begins.pos le
  (h κ input given).width fun _ _ _ same out => out.widen longer fun i hi => same i (hi.trans_le longer) hi

namespace ModuleLattices

theorem ModuleLattice.IsCertificate.mono {Λ : ModuleLattice} {Y w} (h : Λ.IsCertificate V C Y w) (le : C ≤ C') :
    Λ.IsCertificate V C' Y w := by
  have bits : 0 < (bitsOf Λ.data).length := (BinaryTree.size_pos _).trans_le (leafCount_le_length_bitsOf Λ.data)
  have base := Nat.mul_pos (Nat.mul_pos two_pos Λ.one_le) Λ.one_le_n
  exact ⟨h.1.trans (by gcongr), h.2.mono le⟩

variable [Part3.Apps] in
theorem Verifier.mono (h : Verifier V C) (le : C ≤ C') : Verifier V C' where
  time := h.time.mono le
  executes Λ o := (h.executes Λ o).mono le
  only Λ Y w hY := (h.only Λ Y w hY).mono le
  certificate Λ Y hY := (h.certificate Λ Y hY).imp fun _ => (.mono · le)

variable [Part3.Facts] [Part3.Apps] in
theorem Finder.mono {F} {cs C₀ C₀' : ℕ} (h : Finder F V C₀ cs C) (le₀ : C₀ ≤ C₀') (le : C ≤ C') :
    Finder F V C₀' cs C' := by
  intro Λ β short _
  have star : samplingRank C Λ.n Λ.k ≤ samplingRank C' Λ.n Λ.k := mStar_mono Λ.one_le_n le
  have pos : 0 < samplingRank C Λ.n Λ.k * β :=
    Nat.mul_pos (mStar_pos Λ.one_le_n) ((two_pos.trans_le two_le_bitSize).trans_le short)
  have lengths : (samplingRank C Λ.n Λ.k * β) ^ C ≤ (samplingRank C' Λ.n Λ.k * β) ^ C' :=
    (Nat.pow_le_pow_right pos le).trans (by gcongr)
  refine (h Λ β short).mono (fun _ => .imp_right (.mono · le₀)) star lengths
    (mul_le_mul ?_ (mod_cast lengths) (by positivity) (by positivity))
  gcongr
  exact one_le_two

/-- PAPER. After Theorem A: its assertions remain true if `C` is increased. -/
theorem TheoremA.mono [Part3.Apps] {F} {C₀ C₀' : ℕ} {C C' : ℕ → ℕ} (h : TheoremA V C₀ F C) (le₀ : C₀ ≤ C₀')
    (le : C ≤ C') : TheoremA V C₀' F C' :=
  ⟨h.verifier.mono le₀, fun cs => (h.finder cs).mono le₀ (le cs), h.gaussian⟩

end ModuleLattices

end Constant

/-! ## The oracle of (Sampler) -/

namespace IntLat

/-- PAPER. (Sampler of Section 9.3): an output of `𝒜₀` of at most `T(D, β)` bits fits into the format of
`HypSampler`. -/
theorem exists_TT_le_storedWords : ∃ e : ℕ, ∀ C D β : ℕ, 1 ≤ D → TT C D β ≤ storedWords (e, C) D β := by
  refine ⟨5 + 2 ^ 15, fun C D β hD => ?_⟩
  have digits : 1 ≤ D.size ^ 2 := Nat.one_le_pow _ _ (Nat.size_pos.2 hD)
  have exponent : unitsExp D ≤ (5 + 2 ^ 15) * D.size ^ 2 := by
    rw [unitsExp]
    omega
  calc TT C D β = TT 0 D 1 * β ^ C := by simp [TT]
    _ ≤ units D * β ^ C := by gcongr; exact TT_le_units D
    _ ≤ _ := mod_cast Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos exponent)

/-- PAPER. Lemma 9.6 (c): in the format of `hypSampler_named` the output of `𝒜₀` has at most `T(D, β)` bits. -/
theorem matBits_storedWords_le (e : ℕ) {D κ : ℕ} (hD : 1 ≤ D) (hκ : 1 ≤ κ) (G : MatrixInMemory κ D D) :
    let β := bits (toWords G)
    matrixBits (storedWords (0, e) D β) D D ≤ TT (e + 1) D β := by
  intro β
  have rank : (1 : ℝ) ≤ D := mod_cast hD
  have entries : matrixBits 1 D D ≤ β := (Nat.mul_le_mul_left 64 (Nat.le_mul_of_pos_left _ hκ)).trans_eq
    (congrArg (64 * ·) (Machine.length_toWords_mat G)).symm
  have exponent : 0 ≤ 4 * Real.logb 2 D + 4 * Real.logb 2 (Real.logb 2 (4 * D)) := by
    have lg_four : 1 ≤ Real.logb 2 (4 * D) := by logs
    have := Real.logb_nonneg one_lt_two lg_four
    have := Real.logb_nonneg one_lt_two rank
    positivity
  calc (matrixBits (storedWords (0, e) D β) D D : ℝ) = (β ^ e * matrixBits 1 D D : ℕ) := by
        simp [matrixBits, storedWords]
        ring
    _ ≤ (β ^ e * β : ℕ) := by gcongr
    _ ≤ _ := by
        rw [← pow_succ, Nat.cast_pow]
        exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow rank exponent)

end IntLat

/-! ## Section 9.7 -/

namespace ModuleLattices

open Sampler

attribute [local instance] Settings.apps

variable [Supplier] [Settings] {x : FiltQuery} {l : List (Sight .empty)}

/-- PAPER. Section 9.7: every chain that an execution of the algorithm of Corollary 9.9 returns is accepted by Verify;
hence it is correct by Theorem A (b). This holds for all choices of what the paper leaves open. -/
theorem Finding.verified {book} {F : Seen certSig} (h : Finding book F) (hk : 1 ≤ x.k) {r}
    (seen : F x l (some (some r))) :
    x.Valid ∧ (x.verify (S := noInterface) r.1 r.2).Out ⊤ true ∧ filtrationProblem.IsSolution x r.1 := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨hx, run⟩ := h x l _ seen
  obtain ⟨o, hosted, returned⟩ := run.out (ans := ⊤) fun _ _ _ _ => trivial
  have stored := sure_hosted (ans := ⊤) (I := ⊤) (fun _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩) trivial o hosted
  obtain ⟨p, rfl, value⟩ := Option.bind_eq_some_iff.1 returned.symm
  have found := sure_budget _ (stored p rfl).1 r value
  obtain ⟨correct, accepted⟩ := hx.find_sure hk _ r ((out_subst.1 found).mono fun _ _ _ => trivial)
  obtain ⟨b, halts⟩ := hx.exists_out_verify r.1 r.2
  exact ⟨hx, (hx.verify_sure _ _ b halts).2 accepted ▸ halts, (sol_iff hx).2 correct⟩

/-- PAPER. Section 9.7: the same for the chains that the algorithms use as canonical filtrations. -/
theorem Trying.verified {book} {F : Seen trySig} (h : Trying book F) (hk : 1 ≤ x.k) {Y}
    (seen : F x l (some (some Y))) :
    x.Valid ∧ ∃ π, (x.verify (S := noInterface) Y π).Out ⊤ true ∧ filtrationProblem.IsSolution x Y := by
  obtain ⟨G, finding, h⟩ := h
  obtain ⟨r, found, kept⟩ := h x l _ seen
  obtain ⟨r, rfl, rfl⟩ := Option.map_eq_some_iff.1 kept.symm
  exact (finding.verified hk found).imp_right fun verified => ⟨r.2, verified⟩

theorem Filtering.holdsInRuns {P} (h : Filtering P) (returns : ∀ q, (Supplier.programSeen q).Returns)
    (frugal : ∀ (Λ : ModuleLattice) κ input, 1 ≤ κ → Gives κ input Λ.data → Frugal P [κ] input) : HoldsInRuns P := by
  refine h.imp fun books performs Λ κ input hκ given => ?_
  obtain ⟨F, ⟨n, read, finding⟩, executes⟩ := performs Λ κ hκ
  obtain ⟨m, -, executes⟩ := executes input given
  refine ⟨m, _, read Λ.query, executes.alone (frugal Λ κ input hκ given) fun l _ rest shown sparing => ?_⟩
  obtain ⟨o, seen, -⟩ := shown_map.1 shown
  obtain ⟨_, run⟩ := finding _ l o seen
  exact (run.alone returns sparing).imp_left fun run => ⟨o, run⟩

end ModuleLattices

/-! ## Section 11.1 and the first paragraph of Section 11 -/

namespace ModuleLattices

open Euclid Real

variable {P V : Prog Empty Empty} {C : ℕ}

/-- The coordinates of a term of the canonical filtration. -/
private theorem exists_coords (Λ : ModuleLattice) {i : ℕ} (hi : i ≤ (degree Λ.isLat).len) :
    ∃ W, (filtrationOf Λ.G)[i]? = some W := by
  obtain ⟨ζ, hq, hΛ⟩ := Λ.exists_realizes
  have length := congrArg List.length (hq.map_filtration hΛ.isLat)
  simp only [terms, List.length_map, List.length_range] at length
  exact ⟨_, List.getElem?_eq_getElem (Nat.lt_succ_of_le hi |>.trans_eq length.symm)⟩

/-- PAPER. After Corollary 11.4: Theorem B (a) yields list decoding in `X / X_i` up to the distance `α_(i+1) / γ`. The
module lattice `Q` is the quotient, up to the isometry `f`. -/
theorem Decoding.quotient (h : Decoding P V C) (Λ : ModuleLattice) {X : ℕ → Submodule ℤ _} {s i : ℕ}
    (chain : IsCanonical (spannedLattice Λ.b) X s) (hi : i < s) : ∃ (Q : ModuleLattice) (f : _ →ₗ[ℝ] _),
      linearImage f (spannedLattice Q.b) = quotientLattice (X i) (spannedLattice Λ.b) ∧
        (∀ x ∈ linearSpan (spannedLattice Q.b), ‖f x‖ = ‖x‖) ∧ Q.n = Λ.n ∧ Q.k ≤ Λ.k ∧
      ∀ (t : Fin Q.r → ℚ) (γ : ℚ) (κ : ℕ), 1 < γ → 1 ≤ κ →
        SolvesWithin P κ (Q.data, t, γ) (steps C Q.n (decodingRank Q.k γ) κ)
          fun o : (ℚ × List (Fin Q.r → ℤ)) × List Bool => normalizedDet (quotientLattice (X i) (X (i + 1))) / γ ≤
            √o.1.1 ∧ Q.Lists t √o.1.1 o.1.2 := by
  obtain ⟨rfl, terms⟩ := (isCanonical_iff Λ.isLat).1 chain
  obtain ⟨W, hW⟩ := exists_coords Λ hi.le
  obtain ⟨ζ, hq, hΛ⟩ := Λ.exists_realizes
  obtain ⟨b', rank_pos, module, realizes, -⟩ := hq.term_quot hΛ hW hi
  let Q := ModuleLattice.ofValid (realizes.valid module) rank_pos
  obtain ⟨f, image, isometry⟩ :=
    exists_isometry Q.isGram.linearIndependent (Q.isGram.gram_eq.trans realizes.gram_eq.symm)
  rw [← lat_eq_latOf] at isometry
  have onto : linearImage f (spannedLattice Q.b) = quotientLattice (term hΛ.isLat i) (spannedLattice Λ.b) :=
    lat_eq_latOf Q.b ▸ (image ⊤).trans realizes.lat_eq
  have same : minNormalizedDet (spannedLattice Q.b) = stepNd Λ.isLat (i + 1) := by
    rw [← (Q.isLat.isometric_linearImage isometry).minNormalizedDet_eq, onto, ← toReal_ndMin,
      ndMin_along_term _ hi, ENNReal.toReal_ofReal (stepNd_pos ..).le]
  rw [terms i hi.le, terms _ hi]
  exact ⟨Q, f, onto, isometry, rfl, Nat.sub_le .., fun t γ κ hγ hκ => (h.decodes Q t γ κ hγ hκ).solves.mono le_rfl
    fun _ ⟨⟨far, nodup, lists, _⟩, _⟩ => ⟨(same ▸ far :), nodup, lists⟩⟩

/-- PAPER. After Corollary 11.4: Theorem B (d) yields samples from the discrete Gaussians on `X_(i+1)` of all widths at
least `ς_ε(rk X_(i+1)) α_(i+1)`. Here `Q` is the term, up to the isometry `f`. -/
theorem DGS.term (h : DGS P C) (Λ : ModuleLattice) {X : ℕ → Submodule ℤ _} {s i : ℕ}
    (chain : IsCanonical (spannedLattice Λ.b) X s) (hi : i < s) : ∃ (Q : ModuleLattice) (f : _ →ₗ[ℝ] _),
      linearImage f (spannedLattice Q.b) = X (i + 1) ∧ (∀ x ∈ linearSpan (spannedLattice Q.b), ‖f x‖ = ‖x‖) ∧
        Q.n = Λ.n ∧ Q.k ≤ Λ.k ∧ ∀ (c : Fin Q.r → ℚ) (ε sq : ℚ) (ς : ℝ) (κ : ℕ), 0 < ε → ε ≤ 1 / 2 → ς ^ 2 = sq →
        minWidth ε Q.r * normalizedDet (quotientLattice (X i) (X (i + 1))) ≤ ς → 1 ≤ κ →
          SamplesWithin P [κ] κ (Q.data, c, ε, sq) (steps C Q.n (Q.k + 1) κ) (Q.gauss ς c) ε := by
  obtain ⟨rfl, terms⟩ := (isCanonical_iff Λ.isLat).1 chain
  obtain ⟨W, hW⟩ := exists_coords Λ (i := i + 1) hi
  obtain ⟨ζ, hq, hΛ⟩ := Λ.exists_realizes
  obtain ⟨k', rank_pos, le, module, realizes⟩ := hq.term_sub hΛ hW i.succ_pos
  let Q := ModuleLattice.ofValid (realizes.valid module) rank_pos
  obtain ⟨f, image, isometry⟩ :=
    exists_isometry Q.isGram.linearIndependent (Q.isGram.gram_eq.trans realizes.gram_eq.symm)
  rw [← lat_eq_latOf] at isometry
  have onto : linearImage f (spannedLattice Q.b) = Euclid.term hΛ.isLat (i + 1) :=
    lat_eq_latOf Q.b ▸ (image ⊤).trans realizes.lat_eq
  have same : determinantSmoothing (spannedLattice Q.b) = stepNd Λ.isLat (i + 1) := by
    rw [← (Q.isLat.isometric_linearImage isometry).etaDet_eq, onto, ndMax_term _ i.succ_pos hi]
  rw [terms i hi.le, terms _ hi]
  exact ⟨Q, f, onto, isometry, rfl, le, fun c ε sq ς κ pos half square wide =>
    h Q c ε sq ς κ pos half square ((congrArg _ same).trans_le wide)⟩

/-- PAPER. Section 11, first paragraph: for `ϱ < nd_min Λ` all points within distance `ϱ` of `t` are computed from the
canonical filtrations of at most `1 + lg n` module lattices, whose ranks are bounded in terms of `k` and
`nd_min(Λ) / ϱ`. -/
theorem ListDecoding.below {P} (h : ListDecoding P C) (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) {R : ℚ} (hR : 0 < R)
    (lt : √R < minNormalizedDet (spannedLattice Λ.b)) :
    let J := leastListIndex (minNormalizedDet (spannedLattice Λ.b) / √R)
    WithOracle P C 1 (2 ^ (J + 1) ^ 2) (Λ.data, t, R, J) (decode Λ.n Λ.query.q t R J)
      (·.k ≤ decodingRank Λ.k (minNormalizedDet (spannedLattice Λ.b) / √R)) (1 + Λ.n.log2) 1 fun y => ∃ l,
        y = .inl l ∧ Λ.Lists t √R l := by
  intro J
  have radius_pos : 0 < √R := sqrt_pos.2 (mod_cast hR)
  have ratio := (one_lt_div radius_pos).2 lt
  refine (h Λ t R J hR (one_le_leastJ ratio)).imp (fun _ asked => asked.le.2) fun y ⟨lists, list⟩ => ?_
  obtain ⟨l, rfl, -⟩ := list ((lt_div_iff₀ radius_pos).1 (vJ_leastJ_lt ratio))
  exact ⟨l, rfl, lists⟩

end ModuleLattices

end QL
