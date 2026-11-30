/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.FindTwo
public import QL.P01.Exact.Numbers
public import QL.P01.Counts.Theorems.ApproxTheoremR
public import QL.P01.Exact.Query
import QL.P01.Exact.FindPoly

/-! # Theorem A, also over `𝒪_N`; Remark 23.8 and Corollary 24.8 -/

public section

open scoped ENNReal

namespace QL

open Module Echelon Alg Approx RankTwo
open ModuleLattices (samplingRank)
open Part3 (mStarOver mSharp)

/-! ## Theorem A over `𝒪_N` (Remark 24.10), from Theorem 14.1
Steps 2 and 3 of the proof of Theorem A. -/

section
variable {k δ : ℕ} {U : LatData (EN k) (Fin δ)} {β : Type} {tr : Span k δ → β}

theorem inv_pow_pos_le (k : ℕ) : (0 : ℚ) < 1 / 2 ^ k ∧ (1 : ℚ) / 2 ^ k ≤ 1 :=
  ⟨by positivity, div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)⟩

theorem Echelon.parOk_of_mem {A : Mat δ} (h : A ∈ proper δ) : ParOk (2 ^ k, δ, 1 / 2 ^ k) :=
  ⟨Nat.one_le_two_pow, two_le_of_mem_proper h, inv_pow_pos_le k⟩

/-- The part of `π` that comes from an output of Approx, by Theorem 14.1 (a) and (b). -/
theorem Part3.Approximates.ofTerms {C : ℕ} {η : ℚ} {o : Output U} (h : Part3.Approximates C U η o) :
    o.claim.OfTerms U (3 / 16 * η) (mSharp C k δ η) where
  written := congrArg _ h.certificate.1.symm
  nodup := h.certificate.1.symm ▸ h.chain.2.2.imp ne_of_lt
  term S hS := Part3.isStep_iff.1 (h.terms S (h.certificate.1 ▸ hS))
  le := h.exponent.2
  cert := Part3.certifies_iff.1 h.certificate.2

/-- Proof of Theorem A, Step 3: `m_* ≥ 2^δ²` bounds the number of executions of Approx
(`Echelon.length_proper_le`). -/
theorem two_pow_le_mStarOver (δ : ℕ) : 2 ^ (δ * δ) ≤ mStarOver Const.CR k δ (1 / 2 ^ k) := by
  have exponent : δ * δ ≤ Const.CR * δ ^ 4 :=
    calc δ * δ ≤ 1 * δ ^ 4 := by nlinarith [Nat.le_mul_self (δ * δ)]
      _ ≤ _ := Nat.mul_le_mul_right _ (le_trans (by decide) Const.four_le_CR)
  simpa using Part3.pow_mul_two_pow_le_mStarOver (inv_pow_pos_le k).1 (inv_pow_pos_le k).2 (Nat.zero_le _) exponent

variable [Enc β]

/-- Theorem A (c) over `𝒪_N`: the dimensions, by Theorem 14.1 (d). -/
theorem TheoremR.find_asks {cs a : ℕ} {e : Expo (ℕ × ℕ)} {R : BinaryTree} (h : TheoremR cs Const.CR a e R) :
    (U.find tr (approxN k δ)).Asks (baseAns cs) (OnInstance (mStarOver Const.CR k δ (1 / 2 ^ k))) :=
  LatData.find_asks fun _ hA =>
    (h ⟨k, δ, _, _, parOk_of_mem hA⟩ _ le_rfl).calls.mono fun q fits => fits.1.onInstance q

/-- The same for answers of any length, the constants in `m_*` being named apart. -/
theorem findN_asks [Part3.Apps] :
    (U.find tr (approxN k δ)).Asks ⊤ (OnInstance (mDim (2 ^ k) (max δ 4) (1 / 2 ^ k : ℚ))) :=
  LatData.find_asks fun _ hA => approxN_asks _ (parOk_of_mem hA)

end

/-- The number `(2 + m_♯) ^ δ²` is polynomially bounded; so are `(1 + m_♯) ^ δ²`, in which the parts of `π` are
measured, and `2 ^ δ²`. -/
abbrev ShortParts (Γ : Ctx) (k δ : Γ.ι → ℕ) : Prop :=
  PBd Γ fun i => (2 + mSharp Const.CR (k i) (δ i) (1 / 2 ^ k i)) ^ δ i ^ 2

/-- Proof of Theorem A, Step 2: these numbers are at most `(2kn) ^ (C k²)`; here `M = 2kn` and `e = k²`. -/
theorem ShortParts.of_pow {Γ : Ctx} {k δ M e : Γ.ι → ℕ} (hM : PBd Γ fun i => (M i ^ e i) ^ (4 * Const.CSharp))
    (two : ∀ i, 2 ≤ M i) (le : ∀ i, δ i * 2 ^ k i ≤ M i) (he : ∀ i, δ i ^ 2 ≤ 4 * e i) : ShortParts Γ k δ := by
  refine hM.of_le fun i => (Nat.pow_le_pow_left (mSharp_le (two i) (le i)) _).trans ?_
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right (two_pos.trans_le (two i)) (by nlinarith [Nat.mul_le_mul_left Const.CSharp (he i)])

section
variable {Γ : Ctx} {k δ : Γ.ι → ℕ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} {β : Γ.ι → Type}
  [∀ i, Enc (β i)] {tr : ∀ i, Span (k i) (δ i) → β i} (hk : PolyU Γ fun i => 2 ^ k i)
  (hι : PolyEnum Γ fun i => Fin (δ i)) (hU : Poly Γ U)

theorem Echelon.parOk_input (p : (Γ.ext _ fun i V => ∃ A ∈ proper (δ i), V = (U i).modif A).ι) :
    ParOk (2 ^ k p.1, δ p.1, 1 / 2 ^ k p.1) := have ⟨_, hA, _⟩ := p.2.2; parOk_of_mem hA

include hk in
theorem poly_inv_pow : Poly Γ fun i => (1 : ℚ) / 2 ^ k i :=
  (Poly.const 1).rat_div ((Poly.const 2).rat_pow (Poly.en_one hk).en_level)

include hk hι hU

/-- Proof of Theorem A, Step 2: the string `π` is short, if `ap` has the outputs of Theorem 14.1. -/
theorem small_find {S : Γ.ι → Interface} {ap : ∀ i (V : LatData (EN (k i)) (Fin (δ i))), ℚ → Alg (S i) (Output V)}
    (outputs : ∀ i V η, ParOk (2 ^ k i, δ i, η) → (ap i V η).Sure ⊤ (Part3.Approximates Const.CR V η))
    (hδ : ∀ i, 1 ≤ δ i) (parts : ShortParts Γ k δ) :
    Small Γ (fun _ => List Bool) fun i π => ∃ Y, ((U i).find (tr i) (ap i)).Out ⊤ (Y, π) :=
  (Small.parts hδ hk hι hU parts).mono fun _ _ ⟨_, o⟩ =>
    LatData.find_parts (fun _ hA => (outputs _ _ _ (parOk_of_mem hA)).mono fun _ h => h.ofTerms) _ o

variable [∀ i, Enc.Injective (β i)] (htr : Poly (Γ.all fun i => Span (k i) (δ i)) fun p => tr p.1 p.2.1)
  (pos : ∀ i, 1 ≤ δ i) {cs : ℕ} {m : Γ.ι → ℕ} (hm : PBd Γ m)
  (le : ∀ i, mStarOver Const.CR (k i) (δ i) (1 / 2 ^ k i) ≤ m i) (parts : ShortParts Γ k δ)
include htr pos hm le parts

/-- Proof of Theorem A, Step 3: Lemma 23.3, applied to the executions of Approx; the execution of Verify takes time
polynomial in the length of `π`. -/
private theorem vegas_find {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {𝒪 : ∀ i, Oracles (S i)}
    {ap : ∀ i (V : LatData (EN (k i)) (Fin (δ i))), ℚ → Alg (S i) (Output V)} {t : Γ.ι → ℝ≥0∞} (ht : ∀ i, 1 ≤ t i)
    (approx : Vegas (Γ.ext _ fun i V => ∃ A ∈ proper (δ i), V = (U i).modif A) (fun p => 𝒪 p.1)
      (fun p => ap _ p.2.1 (1 / 2 ^ k p.1)) (fun p => Part3.Approximates Const.CR p.2.1 (1 / 2 ^ k p.1))
      fun p => t p.1) :
    Vegas Γ 𝒪 (fun i => (U i).find (tr i) (ap i)) (fun i o => (U i).Verify (tr i) o.1 o.2) t := by
  have count : PBd Γ fun i => 2 ^ (δ i * δ i) := hm.of_le fun i => (two_pow_le_mStarOver _).trans (le i)
  obtain ⟨_, _, _, _, _, -, -, hO, -, run⟩ := approx.runs
  obtain ⟨Z, hZ, short⟩ := hO.of_ext (Small.modif hk hι hU)
  have exponents : PBd Γ fun i => (1 + mSharp Const.CR (k i) (δ i) (1 / 2 ^ k i)) ^ δ i ^ 2 :=
    parts.of_le fun i => Nat.pow_le_pow_left (Nat.add_le_add_right one_le_two _) _
  let cor i : AllowedAnswers (approxSig (k i) (δ i)) :=
    fun V o => Part3.Approximates Const.CR V (1 / 2 ^ k i) o ∧ leafCount o ≤ Z i
  have outer : Vegas Γ (fun i => (𝒪 i).add (cor i)) (fun i => (U i).findCalls (tr i))
      (fun i o => (U i).Verify (tr i) o.1 o.2) 1 :=
    (Feas.findCalls hk hι hU htr pos count (.of_le hZ fun _ _ ⟨_, _, _, o, e⟩ => e ▸ o.2)
      ((Small.claims pos hk hι hU exponents).mono fun _ _ ⟨A, _, _, o, e⟩ => ⟨A, e ▸ o.1.ofTerms⟩)).vegas
      (fun _ => LatData.findCalls_abides.sure)
      ⟨_, (PBd.const 4).add (count.mul (.const 3)), fun _ => LatData.findCalls_events fun _ _ _ o =>
        (((𝒪 _).add (cor _)).le _ _ o).1⟩
  refine outer.answer ((approx.le .findCalls).imp fun p => ?_) ht
  have execution := run ⟨p.1, p.2.1, LatData.findCalls_input p.2.2⟩
  exact execution.solves.sure.and (execution.out.mono fun _ e => e.trans (short ..))

/-- Theorem A (c) over `𝒪_N`, from Theorem 14.1 (d), (e). -/
theorem TheoremR.vegas_find {a : ℕ} {e : Expo (ℕ × ℕ)} {R : BinaryTree} (h : TheoremR cs Const.CR a e R) :
    Vegas Γ (fun _ => gaussian cs) (fun i => (U i).find (tr i) (approxN _ _)) (fun i o => (U i).Verify (tr i) o.1 o.2)
      fun i => quasiR a (2 ^ k i) :=
  QL.vegas_find hk hι hU htr pos hm le parts (fun _ => one_le_quasiR)
    (h.vegas (Γ := Γ.ext _ _) parOk_input .var (poly_inv_pow hk).weaken (hm.of_le le).weaken)

/-- The same proof with a rank-two oracle (Remark 23.8), by Proposition D.4. -/
theorem vegas_findTwo {ca : ℕ} : Vegas Γ (fun i => twoOracles cs ca (a0 (2 ^ k i)))
    (fun i => (U i).find (tr i) approx) (fun i o => (U i).Verify (tr i) o.1 o.2) 1 :=
  QL.vegas_find hk hι hU htr pos hm le parts (fun _ => le_rfl) (Vegas.approx parOk_input .var (poly_inv_pow hk).weaken
    (hm.weaken.of_le fun p => (mul_pow_le_mStarOver (parOk_input p)).trans (le p.1)))

end

/-! ### The statement over `𝒪_N` -/

/-- The nonzero lattices over the rings `𝒪_N`, `N = 2^k`, whose metrics are defined over `E_N`. -/
structure LatO : Type where
  /-- `N = 2^k` -/
  k : ℕ
  /-- the rank -/
  δ : ℕ
  U : LatData (EN k) (Fin δ)
  pos : 1 ≤ δ

/-- The lattices are given by their encodings; bounds are polynomials in `X N δ` and `β`. -/
@[expose, reducible] noncomputable def latsO (X : ℕ → ℕ → ℕ) : Ctx :=
  .two LatO (fun x => enc x.U) (fun x => X (2 ^ x.k) x.δ) fun x => leafCount x.U

/-- The canonical filtration, its terms given by their HNF bases (Definition C.2). -/
@[expose] noncomputable def LatO.terms (x : LatO) : List (List (List ℤ)) := x.U.lat.termSpans.map x.U.written

theorem poly_latsO {X : ℕ → ℕ → ℕ} : Poly (latsO X) fun x => x.U := ⟨.inp, .two_of_two⟩

theorem un_latsO {X : ℕ → ℕ → ℕ} : PolyU (latsO X) fun x => 2 ^ x.k := poly_latsO.lat_degree LatO.pos

theorem enum_latsO {X : ℕ → ℕ → ℕ} : PolyEnum (latsO X) fun x => Fin x.δ := (LatData.poly_T poly_latsO).enum_of_matrix

theorem pbd_latsO {X : ℕ → ℕ → ℕ} : PBd (latsO X) fun x => X (2 ^ x.k) x.δ := .one_of_two

private theorem LatO.two_le (x : LatO) : 2 ≤ 2 * x.δ * 2 ^ x.k := by nlinarith [x.pos, x.k.one_le_two_pow]

private theorem shortParts_latsO {X : ℕ → ℕ → ℕ}
    (h : PBd (latsO X) fun x => ((2 * x.δ * 2 ^ x.k) ^ x.δ ^ 2) ^ (4 * Const.CSharp)) :
    ShortParts (latsO X) LatO.k LatO.δ :=
  .of_pow h LatO.two_le (fun x => by nlinarith [Nat.zero_le (x.δ * 2 ^ x.k)])
    fun x => Nat.le_mul_of_pos_left _ four_pos

/-- Proof of Remark 24.10: Theorem A (b) over `𝒪_N`. Trusted form: `Part3.TheoremAOver`. -/
theorem LatO.eq_of_verify (x : LatO) {Y π} (v : x.U.Verify x.U.written Y π) : Y = x.terms := v.eq x.pos

/-- Theorem A (a) over `𝒪_N`. -/
theorem exists_find_over : ∃ᵈ c : ℕ, ∀ (x : LatO) (β : ℕ), leafCount x.U ≤ β →
    (x.U.find x.U.written (approxN _ _)).Sure ⊤ fun o =>
      leafCount o.2 ≤ (2 * x.δ * 2 ^ x.k) ^ (c * x.δ ^ 2) * β ^ c ∧ x.U.Verify x.U.written o.1 o.2 := by
  obtain ⟨K, hK, small⟩ := small_find (Γ := latsO fun N δ => (2 * δ * N) ^ δ ^ 2) (tr := fun x => x.U.written)
    un_latsO enum_latsO poly_latsO (fun _ => approxN_sure) LatO.pos (shortParts_latsO (pbd_latsO.pow _))
  obtain ⟨c, hc⟩ := hK.exists_mul_pow one_pos fun x =>
    (x.two_le.trans (Nat.le_self_pow (Nat.pow_pos x.pos).ne' _)).trans
      (Nat.le_mul_of_pos_right _ (BinaryTree.size_pos _))
  refine ⟨c, fun x β hβ o ho => ⟨((small x _ ⟨o.1, ho⟩).trans (hc x)).trans ?_, LatData.find_verify o ho⟩⟩
  rw [mul_comm c, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hβ) c

/-- The tree program `R` has the costs of Theorem A (c) with `N` and `δ` in place of `n` and `k`. -/
@[expose] def FindOverCosts (R : BinaryTree) (cs C : ℕ) : Prop := ∀ (x : LatO) (β : ℕ), leafCount x.U ≤ β →
  SamplesIn cs R (enc x.U) (x.U.find x.U.written (approxN _ _)) (fun o => x.U.Verify x.U.written o.1 o.2)
    (quasiR C (2 ^ x.k)) (samplingRank C (2 ^ x.k) x.δ) β (.all (C, C))

/-- Proof of Remark 24.10, first sentence: Theorem A (c) over `𝒪_N`, for the tree machine. Trusted form:
`Part3.TheoremAOver`. -/
theorem theoremAOver (cs : ℕ) : ∃ᵈ (C : ℕ) (R : BinaryTree), FindOverCosts R cs C := by
  have two (x : LatO) : 2 ^ 1 ≤ samplingRank Const.CA (2 ^ x.k) x.δ :=
    ModuleLattices.two_le_mStar Const.CA_pos Nat.one_le_two_pow x.pos
  have le (x : LatO) : mStarOver Const.CR x.k x.δ (1 / 2 ^ x.k) ≤ samplingRank Const.CA (2 ^ x.k) x.δ :=
    mStarOver_le le_rfl (by omega)
  have parts : ShortParts (latsO (samplingRank Const.CA)) LatO.k LatO.δ :=
    shortParts_latsO <| pbd_latsO.of_le fun x => mul_pow_sq_le_mStar Nat.one_le_two_pow Const.CSharp_le
  obtain ⟨a, _, _, hR⟩ := theoremR cs
  have find : Vegas (latsO (samplingRank Const.CA)) (fun _ => gaussian cs)
      (fun x => x.U.find x.U.written (approxN _ _))
      (fun x o => x.U.Verify x.U.written o.1 o.2) fun x => quasiR a (2 ^ x.k) :=
    .share (Poly.data_zBasis un_latsO enum_latsO poly_latsO) fun basis =>
      hR.vegas_find (Γ := (latsO (samplingRank Const.CA)).ext _ _) (U := fun p => p.1.U)
        (tr := fun p => p.1.U.written)
        un_latsO.weaken enum_latsO.weaken poly_latsO.weaken
        (.data_written_of un_latsO.weaken.weaken enum_latsO.weaken.weaken poly_latsO.weaken.weaken basis.weaken .var)
        (fun p => p.1.pos) pbd_latsO.weaken (fun p => le p.1) parts.weaken
  obtain ⟨R, e, cost⟩ := find.samples
    (fun x => hR.find_asks.mono (OnInstance.mono (le x))) one_pos two fun _ => BinaryTree.size_pos _
  exact ⟨Const.CA + a + (e.sum.1 + e.sum.2),
    R, fun x β hβ => (cost x β hβ).mono (ModuleLattices.mStar_pos Nat.one_le_two_pow)
    ((BinaryTree.size_pos _).trans_le hβ) (quasiR_mono_left (by omega))
      (ModuleLattices.mStar_mono Nat.one_le_two_pow (by omega))
    (Expo.le_all_pair (by omega))⟩

/-- Proof of Remark 24.10: Corollary 24.8 over `𝒪_N`, by the proof of 24.8. -/
theorem certificate_over : ∃ᵈ C : ℕ, ∀ (x : LatO) (β : ℕ), leafCount x.U ≤ β → ∃ π,
    leafCount π ≤ (2 * x.δ * 2 ^ x.k) ^ (C * x.δ ^ 2) * β ^ C ∧ x.U.Verify x.U.written x.terms π := by
  obtain ⟨C, found⟩ := exists_find_over
  refine ⟨C, fun x β hβ => ?_⟩
  obtain ⟨_, _, cost⟩ := theoremAOver 4
  obtain ⟨o, ho⟩ := (cost x β hβ).exists_out le_rfl
  obtain ⟨short, v⟩ := found x β hβ o ho
  exact ⟨o.2, short, x.eq_of_verify v ▸ v⟩

/-! ## Theorem A, Remark 23.8 for it, and Corollary 24.8 -/

open Part3 (mStarOver)

theorem FiltQuery.Valid.mStarOver_le {x : FiltQuery} (h : x.Valid) :
    mStarOver Const.CR (halfLog x.n) (Given.overRank x.r x.n) (1 / 2 ^ halfLog x.n) ≤
      samplingRank Const.CA x.n x.k :=
  QL.mStarOver_le h.bounds.1 h.bounds.2.2

/-- Theorem A (c): every call is made on a sampling instance of dimension at most `2 ^ dimExp`, a number of the form
of `m_*` with its constants named apart; it is at most `m_*` (`two_pow_dimExp_le`). -/
theorem FiltQuery.Valid.find_asks [Part3.Apps] {x : FiltQuery} (h : x.Valid) :
    (x.find approxN).Asks ⊤ (OnInstance (2 ^ dimExp x.n x.k)) :=
  h.plain_overText.asks_bind (findN_asks.mono (OnInstance.mono (mDim_le_two_pow h.bounds.1 h.bounds.2.2)))

private theorem shortParts {Γ : Ctx} {x : Γ.ι → FiltQuery} (hk : ∀ i, 1 ≤ (x i).k) (hx : ∀ i, (x i).Valid)
    (hm : PBd Γ fun i => ((2 * (x i).k * (x i).n) ^ (x i).k ^ 2) ^ (4 * Const.CSharp)) :
    ShortParts Γ (fun i => halfLog (x i).n) fun i => Given.overRank (x i).r (x i).n :=
  .of_pow hm (fun i => by nlinarith [hk i, Nat.one_le_two_pow.trans (hx i).bounds.1])
    (fun i => Nat.mul_le_mul (hx i).bounds.2.2 (hx i).bounds.1)
    fun i => (Nat.pow_le_pow_left (hx i).bounds.2.2 2).trans_eq (by ring)

/-- Proof of Theorem A, Step 2: the string `π` has at most `(2kn) ^ (C k²) β ^ C` bits. -/
theorem small_cert {Γ : Ctx} {x : Γ.ι → FiltQuery} (hx : ∀ i, (x i).Valid) (hk : ∀ i, 1 ≤ (x i).k) (hp : Poly Γ x)
    (hm : PBd Γ fun i => (2 * (x i).k * (x i).n) ^ (x i).k ^ 2) :
    Small Γ (fun i => (x i).Cert) fun i π => ∃ Y, ((x i).find approxN).Out ⊤ (Y, π) :=
  (small_find (tr := fun i => (hx i).under) (un_overDegree hx hk hp) (enum_overRank hx hk hp) (poly_overO hk hp)
    (fun _ => approxN_sure) (fun i => (hx i).one_le_overRank (hk i)) (shortParts hk hx (hm.pow _))).mono
      fun i _ ⟨Y, out⟩ => ⟨Y, (hx i).out_find.1 out⟩

namespace ModLat

variable (x : ModLat)

theorem one_le_n : 1 ≤ x.1.n := Nat.one_le_two_pow.trans x.2.1.bounds.1

theorem two_le : 2 ≤ 2 * x.1.k * x.1.n := by nlinarith [x.one_le_n, x.2.2]

end ModLat

/-- From the bound for `π` in the context of all module lattices to its printed form. -/
private theorem exists_short {P : ∀ x : ModLat, x.1.Cert → Prop}
    (small : Small (modLats fun n k => (2 * k * n) ^ k ^ 2) (fun x => x.1.Cert) P) : ∃ᵈ C : ℕ, ∀ (x : ModLat) (β : ℕ),
      leafCount x ≤ β → ∀ π, P x π → leafCount π ≤ (2 * x.1.k * x.1.n) ^ (C * x.1.k ^ 2) * β ^ C := by
  obtain ⟨_, hK, small⟩ := small
  obtain ⟨C, hC⟩ := hK.exists_mul_pow (by decide) ModLat.large
  refine ⟨C, fun x β hβ π h => ((small x π h).trans (hC x)).trans ?_⟩
  rw [mul_comm C, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hβ) C

/-- Proof of Theorem A (a), for answers of any bit length. The constant does not depend on `c_s` (last sentence of
Remark 24.7). The assertions on Verify are `Feas.verifyQuery` and `FiltQuery.Valid.Verify.eq`. Trusted form:
`ModuleLattices.TheoremA`. -/
theorem exists_find_out : ∃ᵈ C : ℕ, ∀ (x : ModLat) (β : ℕ), leafCount x ≤ β → (x.1.find approxN).Sure ⊤ fun o =>
    o.1 = filtrationOf x.1.q.G ∧ leafCount o.2 ≤ (2 * x.1.k * x.1.n) ^ (C * x.1.k ^ 2) * β ^ C ∧ x.2.1.Verify o.1 o.2 :=
  have ⟨C, short⟩ := exists_short (small_cert (fun x : ModLat => x.2.1) (fun x => x.2.2) poly_modLats pbd_modLats)
  ⟨C, fun x β hβ o ho => have ⟨e, v⟩ := x.2.1.find_sure x.2.2 _ o ho; ⟨e, short x β hβ _ ⟨o.1, ho⟩, v⟩⟩

/-- What Theorem A (c) says for the constant `c_s` and the tree program `R`. The number `m_*` is formed with
`C₀`, the exponents are `a` and `e`; in the paper all these are one constant `C`. -/
@[expose] def FindCosts (R : BinaryTree) (cs C₀ a : ℕ) (e : Expo (ℕ × ℕ)) : Prop :=
  ∀ (x : ModLat) (β : ℕ), leafCount x ≤ β →
  SamplesIn cs R (enc x) (x.1.find approxN) (fun o => o.1 = filtrationOf x.1.q.G ∧ x.2.1.Verify o.1 o.2)
    (quasiR a x.1.n) (samplingRank C₀ x.1.n x.1.k) β e

/-- Find on `Λ` computes the encoding of `U` and executes Find on `U`, with `ap` for Approx. -/
private theorem vegas_over {S : ModLat → Interface} [∀ x, InterfaceCode (S x)] {𝒪 : ∀ x, Oracles (S x)}
    {t : ModLat → ℝ≥0∞} {ap : ∀ (x : ModLat) (V : LatData (EN (halfLog x.1.n)) (Fin (Given.overRank x.1.r x.1.n))),
      ℚ → Alg (S x) (Output V)} (ht : ∀ x, 1 ≤ t x)
    (h : ∀ {Δ : Ctx} {π : Δ.ι → ModLat}, (PolyU Δ fun p => 2 ^ halfLog (π p).1.n) →
      (PolyEnum Δ fun p => Fin (Given.overRank (π p).1.r (π p).1.n)) → (Poly Δ fun p => (π p).2.1.overO) →
      (Poly (Δ.all fun p => Span (halfLog (π p).1.n) (Given.overRank (π p).1.r (π p).1.n))
        fun p => (π p.1).2.1.under p.2.1) → (PBd Δ fun p => samplingRank Const.CA (π p).1.n (π p).1.k) →
      ShortParts Δ (fun p => halfLog (π p).1.n) (fun p => Given.overRank (π p).1.r (π p).1.n) →
      Vegas Δ (fun p => 𝒪 (π p)) (fun p => (π p).2.1.overO.find (π p).2.1.under (ap _))
        (fun p o => (π p).2.1.Verify o.1 o.2) fun p => t (π p)) :
    Vegas (modLats (samplingRank Const.CA)) 𝒪
      (fun x => (x.1.q.overText x.1.n).bind fun y => y.1.find (y.2.1.under y.1 y.2.2) (ap x))
      (fun x o => x.2.1.Verify o.1 o.2) t :=
  .plain_bind (feas_overText (Γ := modLats _) (·.2.1) (·.2.2) poly_modLats) (fun x => x.2.1.plain_overText) ht
    fun {P} value => .share (poly_underData (Γ := (modLats (samplingRank Const.CA)).ext _ P) (x := fun p => p.1.1)
      (hx := fun p => p.1.2.1) (fun p => p.1.2.2) poly_modLats.weaken value) fun data =>
      have o : (((modLats (samplingRank Const.CA)).ext _ P).ext _ _).Le (modLats (samplingRank Const.CA))
          (·.1.1) :=
        Ctx.Le.refl.ext.ext
      h (PolyT.le (un_overDegree (Γ := modLats _) (·.2.1) (·.2.2) poly_modLats) o)
        (PolyT.le (enum_overRank (Γ := modLats _) (·.2.1) (·.2.2) poly_modLats) o) value.fst.weaken
        (poly_under (Γ := ((modLats (samplingRank Const.CA)).ext _ P).ext _ _) (x := fun p => p.1.1.1)
          (hx := fun p => p.1.1.2.1) (fun p => p.1.1.2.2) poly_modLats.weaken.weaken data) (pbd_modLats.le o)
        (shortParts (fun p => p.1.1.2.2) (fun p => p.1.1.2.1) ((pbd_modLats.le o).of_le fun p =>
          mul_pow_sq_le_mStar p.1.1.one_le_n Const.CSharp_le))

/-- Proof of Theorem A (c), for the tree machine. The exponents may depend on `c_s`, the constant `Const.CA` in `m_*`
does not. Steps 1, 2 and 3 of the printed proof give (b), (a) and (c); the last one rests on Theorem 14.1 (d), (e) and
Lemma 23.3. Trusted form: `ModuleLattices.TheoremA`. -/
theorem theoremA (cs : ℕ) : ∃ᵈ (a : ℕ) (e : Expo (ℕ × ℕ)) (R : BinaryTree), FindCosts R cs Const.CA a e := by
  obtain ⟨a, _, _, hR⟩ := theoremR cs
  have whole : Vegas (modLats (samplingRank Const.CA)) (fun _ => gaussian cs) (fun x => x.1.find approxN)
      (fun x o => x.2.1.Verify o.1 o.2) fun x => quasiR a (2 ^ halfLog x.1.n) :=
    vegas_over (fun _ => one_le_quasiR) fun {_ π} degree rank lattice terms hm =>
      hR.vegas_find (tr := fun p => (π p).2.1.under) degree rank lattice terms
        (fun p => (π p).2.1.one_le_overRank (π p).2.2) hm fun p => (π p).2.1.mStarOver_le
  obtain ⟨R, e, cost⟩ := (whole.imp fun x => (x.2.1.find_sure x.2.2 approxN).of_top).samples
    (fun x => x.2.1.plain_overText.asks_bind (hR.find_asks.mono (OnInstance.mono x.2.1.mStarOver_le))) Const.CA_pos
    (fun x => ModuleLattices.two_pow_le_mStar x.one_le_n x.2.2) fun _ => BinaryTree.size_pos _
  exact ⟨a, e,
    R, fun x β hβ => (cost x β hβ).mono (ModuleLattices.mStar_pos x.one_le_n) ((BinaryTree.size_pos _).trans_le hβ)
    (quasiR_mono_right Nat.one_le_two_pow x.2.1.bounds.1) le_rfl le_rfl⟩

section
variable {Γ : Ctx} {x : Γ.ι → FiltQuery} (hx : ∀ i, (x i).Valid) (hk : ∀ i, 1 ≤ (x i).k) (hp : Poly Γ x) {cs : ℕ}
  (hm : PBd Γ fun i => samplingRank Const.CA (x i).n (x i).k)
include hx hk hp hm

/-- Theorem A (c), for a family of module lattices. -/
private theorem vegas_findQuery : ∃ᵈ a : ℕ, Vegas Γ (fun _ => gaussian cs) (fun i => (x i).find approxN)
    (fun i o => o.1 = filtrationOf (x i).q.G ∧ (hx i).Verify o.1 o.2) fun i => quasiR a (x i).n :=
  have ⟨a, _, _, cost⟩ := theoremA cs
  ⟨a, SamplesIn.vegas hp.1 hm hp.leafCount fun i => cost ⟨x i, hx i, hk i⟩ _ le_rfl⟩

/-- The program of Theorem A (c) carries out Find with at most `(m_* β) ^ C` steps between two events. -/
theorem feas_findQuery {R : Γ.ι → ℕ} (spaced : ∀ i, Spaced ⊤ ⊤ (R i) ((x i).find approxN)) :
    Feas Γ (fun _ => baseAns cs) fun i => (x i).find approxN :=
  have ⟨_, vegas⟩ := vegas_findQuery hx hk hp hm
  vegas.feas fun i => (spaced i).of_top

/-- The expected number of events is at most `2 ^ (C log² 2n) (m_* β) ^ C`, by Theorem A (c). -/
theorem events_findQuery (hn : ∀ a, PBd Γ fun i => quasi (x i).n ^ a) :
    ∃ E, PBd Γ E ∧ ∀ i, ((x i).find approxN).events (gaussBits cs) ≤ E i := by
  obtain ⟨a, vegas⟩ := vegas_findQuery (cs := cs) hx hk hp hm
  obtain ⟨_, Y, _, _, _, hY, -, -, -, run⟩ := vegas.runs
  refine ⟨_, (hn a).mul hY, fun i => (run i).solves.events.trans ?_⟩
  rw [Nat.cast_mul (quasi _ ^ a)]
  exact mul_le_mul_left (quasiR_le (ModLat.one_le_n ⟨x i, hx i, hk i⟩) a) _

end

/-- Proof of Corollary 24.8. We fix `c_s = 4` (for the size `leafCount` of trees; for strings it is 5) and a Gaussian
sampling oracle; by Theorem A (c) some execution of Find returns an output, and by (a) it consists of `(Y_i)` and of a
string `π` as asserted. Trusted form: `ModuleLattices.Verifier.certificate`. -/
theorem exists_certificate : ∃ᵈ C : ℕ, ∀ (x : ModLat) (β : ℕ), leafCount x ≤ β → ∃ π : x.1.Cert,
    leafCount π ≤ (2 * x.1.k * x.1.n) ^ (C * x.1.k ^ 2) * β ^ C ∧ x.2.1.Verify (filtrationOf x.1.q.G) π :=
  have ⟨C, out⟩ := exists_find_out
  ⟨C, fun x β hβ =>
    have ⟨_, _, _, cost⟩ := theoremA 4
    have ⟨o, ho⟩ := (cost x β hβ).exists_out le_rfl
    have ⟨e, short, v⟩ := out x β hβ o ho
    ⟨o.2, short, e ▸ v⟩⟩

/-- Remark 23.8 with the rank-two algorithm left to an oracle: the costs outside its calls. -/
theorem vegas_findTwoLat (cs ca : ℕ) : Vegas (modLats (samplingRank Const.CA))
    (fun x => twoOracles cs ca (a0 (2 ^ halfLog x.1.n))) (fun x => x.1.findTwo)
    (fun x o => x.2.1.Verify o.1 o.2) 1 :=
  vegas_over (fun _ => le_rfl) fun {_ π} degree rank lattice terms hm parts =>
    vegas_findTwo (tr := fun p => (π p).2.1.under) degree rank lattice terms
      (fun p => (π p).2.1.one_le_overRank (π p).2.2) hm (fun p => (π p).2.1.mStarOver_le) parts

/-- The calls. -/
theorem findTwo_asks (x : ModLat) : x.1.findTwo.Asks ⊤
    (Sum.elim (OnInstance (samplingRank Const.CA x.1.n x.1.k)) fun q =>
      q.bits ≤ samplingRank Const.CA x.1.n x.1.k) :=
  x.2.1.plain_overText.asks_bind (LatData.find_asks fun _ hA => approx_asks_mDim _ (Echelon.parOk_of_mem hA)
    ((Echelon.parOk_of_mem hA).mDim_le.trans x.2.1.mStarOver_le))

/-- The outputs. -/
theorem exists_findTwo_out : ∃ᵈ C : ℕ, ∀ (x : ModLat) (β : ℕ), leafCount x ≤ β → x.1.findTwo.Sure ⊤ fun o =>
    leafCount o.2 ≤ (2 * x.1.k * x.1.n) ^ (C * x.1.k ^ 2) * β ^ C ∧ x.2.1.Verify o.1 o.2 :=
  let Γ := modLats fun n k => (2 * k * n) ^ k ^ 2
  have ⟨C, short⟩ := exists_short (small_find (Γ := Γ) (tr := fun x => x.2.1.under) (ap := fun _ => approx)
    (un_overDegree (Γ := Γ) (·.2.1) (·.2.2) poly_modLats) (enum_overRank (Γ := Γ) (·.2.1) (·.2.2) poly_modLats)
    (poly_overO (Γ := Γ) (hx := (·.2.1)) (·.2.2) poly_modLats)
    (fun _ V _ ok => (approx_spec ok V).mono fun _ => And.left) (fun x => x.2.1.one_le_overRank x.2.2)
    (shortParts (Γ := Γ) (·.2.2) (·.2.1) (pbd_modLats.pow _)))
  ⟨C, fun x β hβ => x.2.1.plain_overText.sure_bind fun o ho => ⟨short x β hβ _ ⟨o.1, ho⟩, LatData.find_verify o ho⟩⟩

end QL
