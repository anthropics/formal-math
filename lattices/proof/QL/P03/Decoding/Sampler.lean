/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Texts.Basic
import QL.P03.Decoding.DecoderOp
import QL.P02.Q.Step
public import QL.P03.Decoding.String
public import QL.P03.Decoding.Quantum
public import QL.Quantum.Texts.Close.Written

/-! # Paper 3, Proposition 11.7: discrete Gaussian sampling -/

public section

namespace QL.P03

open P02 Matrix Real Alg

variable {n p : ℕ}

private theorem poly_stacked {Γ : Ctx} {n k l : Γ.ι → ℕ} {D : ∀ i, Matrix (Fin (n i)) (Fin (k i)) ℚ}
    {W : ∀ i, Matrix (Fin (l i)) (Fin (k i)) ℚ} (hk : PolyU Γ k) (hD : Poly Γ D) (hW : Poly Γ W) :
    Poly Γ fun i => List.ofFn fun j => Fin.append ((D i).col j) ((W i).col j) := by
  poly

private theorem Str.poly_basis {Γ : Ctx} {n p : Γ.ι → ℕ} {s : ∀ i, Str (n i) (p i)} (hs : Poly Γ s)
    (known : Known Γ s) : Poly Γ fun i => (s i).basis :=
  poly_stacked (Rep.polyU_k (poly_ψ hs)) known.D (Rep.poly_Wm (poly_ψ hs))

theorem Str.length_basis (s : Str n p) : s.basis.length = s.ψ.k := List.length_ofFn

/-- An advice string, with `n` and `p`. -/
abbrev AnyStr : Type := Σ x : UnaryNumber × UnaryNumber, Str x.1.n x.2.n

/-- The bound for the coherent calls of the sampler. -/
@[expose] noncomputable def samplerCalls (n : ℕ) (δ : ℚ) : ℕ := ⌊2 * decodeCalls n δ⌋₊

/-- The claims of Proposition 11.7 on the output, for one string. -/
structure Str.IsSampler [HMode] [Phase] [Among] [Turns] [Alphabet] (s : Str n p) (v : Alg holeSig (Fin n → ℚ)) :
    Prop where
  follows : Follows (n * p) 1 s.samplerP v
  mem : v.Sure holeAns fun d => ∃ x, d = s.pointOf x
  law (β : HBox (n * p) 1) : β.Plain → Among.ok β.env → s.Good (boxLaw p β) →
    ∃ μ, v.Dist (holeLaws β) μ ∧ μ.totalVariation s.gauss ≤ 1 / 40

/-- The claims of Proposition 11.7, of the algorithms `u n p s`. -/
structure SamplerQ [HMode] [Phase] [Among] [Turns] [Alphabet] (u : ∀ n p, Str n p → Alg holeSig (Fin n → ℚ)) :
    Prop where
  fast : HFast ((Ctx.of AnyStr).sub (·.2.Formed)) (fun x => x.1.1.1.n * x.1.1.2.n) (fun _ => 1)
    (fun x => ⌈1 / x.1.2.δ⌉₊) (fun x => samplerCalls x.1.1.1.n x.1.2.δ) fun x => u x.1.1.1.n x.1.1.2.n x.1.2
  isSampler {n p : ℕ} {s : Str n p} : s.Formed → s.IsSampler (u n p s)

private theorem gram_append {k l : ℕ} (D : Matrix (Fin n) (Fin k) ℚ) (W : Matrix (Fin l) (Fin k) ℚ) :
    gram ℝ (fun j => toSpace (Fin.append (D.col j) (W.col j))) = (Dᵀ * D + Wᵀ * W).map re := by
  ext i j
  simp [gram, toSpace, toSpace, PiLp.inner_apply, Fin.sum_univ_add, mul_apply, mul_comm]

section cast
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k k' l : ℕ} (e : k' = k) (b : Fin k' → F)

private theorem fine_cast {m r} (h : Fine (b ∘ Fin.cast e.symm) l m r) : Fine b l m r := by subst e; exact h

private theorem succProb_cast (s) (κ : Coset k l → PMF (Coefficients k)) : decodingProbability b l s
    (fun c => (κ (c ∘ Fin.cast e.symm)).map (· ∘ Fin.cast e)) = decodingProbability (b ∘ Fin.cast e.symm) l s κ := by
  subst e; exact congrArg _ (funext fun c => PMF.map_id _)

omit [InnerProductSpace ℝ F] in
private theorem xLaw_cast (r) :
    (pointGaussian b r).map (· ∘ Fin.cast e.symm) = pointGaussian (b ∘ Fin.cast e.symm) r := by
  subst e; exact PMF.map_id _

end cast

namespace Str

variable {s : Str n p}

/-- The step «The lattice»: as `τ² (DᵀD + WᵀW) = Γ`, the bases `(c_j)` of `M_ψ` and `τ (D; W)` of `τ X` have the same
Gram matrix; that is, the map that keeps the coefficients is an isometry (P03, proof of Proposition 11.7). -/
private theorem Formed.gram_basis (h : s.Formed) :
    gram ℝ (fam s.basis ∘ Fin.cast s.length_basis.symm) = (s.τ2 : ℝ)⁻¹ • s.Γ.map re := by
  have ne : (s.τ2 : ℝ) ≠ 0 := mod_cast h.data.pos.ne'
  have cols : fam s.basis ∘ Fin.cast s.length_basis.symm =
      fun j => toSpace (Fin.append ((s.ψ.D s.B).col j) (s.ψ.Wm.col j)) :=
        funext fun j => congrArg toSpace (List.getElem_ofFn ..)
  rw [cols, gram_append, Γ, Rep.gram]
  generalize (s.ψ.D s.B)ᵀ * s.ψ.D s.B + s.ψ.Wmᵀ * s.ψ.Wm = A
  ext i j
  simp [ne]

private theorem Formed.indep_basis (h : s.Formed) : Indep s.basis :=
  (linearIndependent_equiv (finCongr s.length_basis.symm)).1
    (posDef_gram_iff_linearIndependent.1 (h.gram_basis ▸ h.posDef.smul (inv_pos.2 (Rat.cast_pos.2 h.data.pos))))

private theorem Formed.fine_basis (h : s.Formed) : Fine (fam s.basis) s.lgR s.n₈ (s.κ / √s.τ2) :=
  fine_cast s.length_basis _ (h.fine h.gram_basis)

private theorem length_basis_pos : 0 < s.basis.length := s.ψ.pos.trans_eq s.length_basis.symm

private theorem length_basis_le : s.basis.length ≤ s.n₈ := s.length_basis.trans_le (le_max_of_le_left s.ψ.le)

private theorem sqrt_sq_div : √(s.κ ^ 2 / s.τ2 : ℚ) = s.κ / √s.τ2 := by
  push_cast
  rw [sqrt_div (sq_nonneg _), sqrt_sq s.κ.cast_nonneg]

private theorem sqrt_div_sq : √(s.τ2 / s.κ ^ 2 : ℚ) = √s.τ2 / s.κ := by
  push_cast
  rw [sqrt_div' _ (sq_nonneg _), sqrt_sq s.κ.cast_nonneg]

/-- `D_((L', Γ), κ)` and `D_(X, κ/τ)` give the same distribution of the coefficients. -/
private theorem Formed.xLaw_basis (h : s.Formed) :
    (pointGaussian (fam s.basis ∘ Fin.cast s.length_basis.symm) (s.κ / √s.τ2)).map s.pointOf = s.gauss := by
  have pos : (0 : ℝ) < s.τ2 := mod_cast h.data.pos
  refine congrArg (fun f => (gaussianLaw f).map _) (funext fun y => ?_)
  have cast : quad (s.Γ.map re) (fun j => y j) = (quad s.Γ fun j => y j : ℚ) :=
    (congrArg _ (by simp [funext_iff])).trans (quad_map re s.Γ fun j => y j)
  rw [latticePoint_eq_sum_cast ℝ, ← quad_gram, h.gram_basis, div_pow, sq_sqrt pos.le, map_smul, Pi.smul_apply, cast,
    smul_eq_mul]
  field

/-- The step «The samples»: Theorem 2.6 (b), for the finite-precision version of QSample. -/
private theorem Good.tv_le [Turns] {β L} (h : s.Good (boxLaw p β)) (hβ : β.Plain) (hL : s.IsCosetLaw β L) {Z : Type}
    [Fintype Z] [DecidableEq Z] {U : Decoder s.basis.length s.lgR Z}
    (hU : ∀ c, U.law c = (L (c ∘ Fin.cast s.length_basis.symm)).map (· ∘ Fin.cast s.length_basis)) {μ}
    (hμ : U.NearQ (fam s.basis) s.n₈ √(s.τ2 / s.κ ^ 2 : ℚ) √(s.κ ^ 2 / s.τ2 : ℚ) μ) :
    (μ.map fun y => s.pointOf (y ∘ Fin.cast s.length_basis.symm)).totalVariation s.gauss ≤ 1 / 40 := by
  have hτ : (0 : ℝ) < √s.τ2 := h.data.sqrt_pos
  have hκ : (0 : ℝ) < s.κ := mod_cast Nat.succ_pos _
  rw [sqrt_div_sq, sqrt_sq_div] at hμ
  have fail : 1 - U.success (fam s.basis) (√s.τ2 / s.κ) ≤ 1e-4 := by
    rw [Decoder.success, funext hU, succProb_cast]
    exact h.succProb hβ hL h.check.gram_basis
  obtain ⟨-, -, finite⟩ := U.runs_law (N := 1) (r := fun _ => s.κ / √s.τ2) ⟨h.check.indep_basis, rfl⟩
    length_basis_pos length_basis_le (le_max_right ..) (le_max_left ..) (div_pos hτ hκ) (by linarith) (fun _ => by simp)
    fun _ => h.check.fine_basis
  have near := finite (fun _ => μ) fun _ => hμ
  have small : (2⁻¹ : ℝ) ^ s.n₈ ≤ 2⁻¹ ^ 8 := half_pow_le (le_max_right ..)
  have root : √(3 * 1e-4 : ℝ) ≤ 0.02 := sqrt_le_iff.2 (by norm_num)
  rw [← h.check.xLaw_basis, ← xLaw_cast s.length_basis, PMF.map_comp]
  refine (PMF.tv_map_le ..).trans (PMF.tv_le_of_pr _ _ fun A => ?_)
  rw [← PMF.pr_pi_eval (fun _ : Fin 1 => μ) 0, ← PMF.pr_pi_eval (fun _ : Fin 1 => pointGaussian _ _) 0]
  refine (PMF.pr_le_add_tv ..).trans (add_le_add_right (near.trans ?_) _)
  rw [Nat.cast_one, mul_one, one_mul]
  calc _ ≤ √(3 * 1e-4) + 2⁻¹ ^ 8 := by gcongr
    _ ≤ (1 / 40 : ℝ) := by linarith

/-- The vectors `d_j` are read from the basis `(D; W)`. -/
private theorem pointOf_eq (y : Coefficients s.basis.length) :
    s.pointOf (y ∘ Fin.cast s.length_basis.symm) = xptQ s.basis y ∘ Fin.castAdd _ := by
  ext i
  refine (Fintype.sum_equiv (finCongr s.length_basis) _ _ fun j => ?_).symm
  have row : rowsOf s.basis j =
      Fin.append ((s.ψ.D s.B).col (j.cast s.length_basis)) (s.ψ.Wm.col (j.cast s.length_basis)) := List.getElem_ofFn ..
  exact (mul_comm ..).trans (congrArg (· * (y j : ℚ)) ((congrFun row _).trans (Fin.append_left ..)))

private theorem poly_pointOf {Γ : Ctx} {n p : Γ.ι → ℕ} {s : ∀ i, Str (n i) (p i)} (hs : Poly Γ s)
    (basis : Poly Γ fun i => (s i).basis) {y : ∀ i, Coefficients (s i).basis.length} (hy : Poly Γ y) :
    Poly Γ fun i => (s i).pointOf (y i ∘ Fin.cast (s i).length_basis.symm) := by
  have dim := Rep.poly_n (poly_ψ hs)
  have wide : PolyU Γ fun i => n i + (s i).ψ.W.length := by poly
  have first : Poly Γ fun i (j : Fin (n i)) => xptQ (s i).basis (y i) (j.castAdd _) :=
    (poly_xptQ wide basis hy).share fun sum => .lam (.fin dim.weaken) (sum.weaken.app Poly.var.fin_castAdd)
  exact first.congr fun _ => (pointOf_eq _).symm

end Str

variable [HMode] [Phase]

private theorem dist_fill {a o a' o' : ℕ} {T : HUnit a' o'} (hT : T.WF a o) (β : HBox a o) {J : HJob}
    (wf : J.WF a' o') :
    (Hole.fill T J.flat).Dist (holeLaws β) (J.law (T.box hT β)) :=
  fun f => by simp [Hole.fill, HJob.wp_run, HJob.law_fill wf.flat hT, HJob.law_flat]

variable [Among] [Fact HMode.allow] [Turns] [Turns.Built] [Alphabet] [Alphabet.Built]

/-- The decoder is written down in the record `v`, from which the unit `U` and the width `w` of the output are read. -/
private theorem exists_written {Γ : Ctx} {n p : Γ.ι → ℕ} {s : ∀ i, Str (n i) (p i)} (hΓ : (QCtx.of Γ).Ok)
    (hs : Poly Γ s) (known : Str.Known Γ s) (hR : PolyU Γ fun i => (s i).lgR) :
    ∃ (w : Γ.ι → ℕ) (v : Γ.ι → BinaryTree) (U : ∀ i, HUnit ((s i).basis.length * (s i).lgR) ((s i).basis.length * w i))
      (wf : ∀ i, (U i).WF (n i * p i) 1), let Δ := Γ.ext (fun _ => BinaryTree) fun i y => y = v i
      Poly Γ v ∧ (Poly Δ fun y => U y.1) ∧ (PolyU Δ fun y => w y.1) ∧
      (∃ m, PBd Γ m ∧ ∀ i, (U i).cost ≤ (⌈1 / (s i).δ⌉₊ + 1) * m i) ∧ ∀ i, (U i).calls ≤ ⌊decodeCalls (n i) (s i).δ⌋₊ ∧
        Builds (n i * p i) 1 (((s i).decoderOf (s i).length_basis (w i)).writtenIn (v i)) (U i) ∧
        ∀ β, Among.ok β.env → ∃ L, (s i).IsCosetLaw β L ∧ ∀ c, (boxDecoder ((U i).box (wf i) β)).law c =
          (L (c ∘ Fin.cast (s i).length_basis.symm)).map (· ∘ Fin.cast (s i).length_basis) := by
  obtain ⟨w, T, hT, hw, ⟨M, hM, cost⟩, dec⟩ := Str.exists_decoder hΓ hs known hR fun i => (s i).length_basis
  choose formed calls builds law using dec
  obtain ⟨v, U, wf, record, read, spec⟩ := exists_writtenUnits hT formed builds
  have rank : Poly Γ fun i => (s i).basis.length := (Rep.polyU_k (Str.poly_ψ hs)).toPoly.congr fun i =>
    (s i).length_basis.symm
  have outs := PolyU.toPoly read.hunit_o
  have width : Poly (Γ.ext (fun _ => BinaryTree) fun i y => y = v i) fun y =>
      (s y.1).basis.length * w y.1 / (s y.1).basis.length := outs.nat_div rank.weaken
  refine ⟨w, v, U, wf, record, read,
    .of_bd (width.congr fun _ => Nat.mul_div_cancel_left _ Str.length_basis_pos) hw.weaken,
    ⟨_, (PBd.const 6).mul hM, fun i => ?_⟩, fun i => ⟨(spec i).2.1.trans_le (calls i), (spec i).2.2.1, fun β env => ?_⟩⟩
  · grw [(spec i).1, cost i, mul_left_comm]
  · obtain ⟨_, emb⟩ := (spec i).2.2.2 β env
    refine (law i β env).imp fun L ⟨coset, same⟩ => ⟨coset, fun c => ?_⟩
    rw [← same, law_boxDecoder, law_boxDecoder, emb.law]

/-- The step «The samples», when the basis of `X` and `lg R` are at hand. -/
private theorem exists_sampler {Γ : Ctx} {n p : Γ.ι → ℕ} {s : ∀ i, Str (n i) (p i)} (hΓ : (QCtx.of Γ).Ok)
    (hs : Poly Γ s) (c : ∀ i, (s i).Formed) (known : Str.Known Γ s) (basis : Poly Γ fun i => (s i).basis)
    (hR : PolyU Γ fun i => (s i).lgR) : ∃ v : ∀ i, Alg holeSig (Fin (n i) → ℚ),
    HFast Γ (fun i => n i * p i) (fun _ => 1) (fun i => ⌈1 / (s i).δ⌉₊) (fun i => samplerCalls (n i) (s i).δ) v ∧
      ∀ i, (s i).IsSampler ((Alg.step [11, 7, 1] ((s i).basis, (s i).lgR)).bind fun _ => v i) := by
  obtain ⟨w, v, T, wf, record, read, digits, ⟨M, hM, cost⟩, dec⟩ := exists_written hΓ hs known hR
  choose calls builds law using dec
  have κ := known.κ
  have width : Poly Γ fun x => (s x).τ2 / (s x).κ ^ 2 := by poly
  have radius : Poly Γ fun x => (s x).κ ^ 2 / (s x).τ2 := by poly
  have width_pos x : 0 < (s x).τ2 / (s x).κ ^ 2 := div_pos (c x).data.pos (mod_cast pow_pos (Nat.succ_pos _) 2)
  have fine x : Fine (fam (s x).basis) (s x).lgR (s x).n₈ √((s x).κ ^ 2 / (s x).τ2 : ℚ) :=
    Str.sqrt_sq_div ▸ (c x).fine_basis
  let Δ := Γ.ext (fun _ => BinaryTree) fun x y => y = v x
  have dim : PolyU Γ fun x => (s x).n₈ := by poly
  obtain ⟨t, does⟩ := does_qsample (Γ := Δ) (hΓ.extPar ..) basis.weaken width.weaken radius.weaken
    (hn := dim.weaken) (hl := hR.weaken) digits (indep := fun x => (c x.1).indep_basis)
    (rank := fun _ => Str.length_basis_le) (n8 := fun _ => le_max_right ..)
    (fun x => width_pos x.1) (le := fun x => by simp)
    (grid := fun x => one_div_div (s x.1).τ2 _ ▸ fine x.1)
  have filled : HFast Γ (fun x => n x * p x) (fun _ => 1) (fun x => ⌈1 / (s x).δ⌉₊ + 1 + 1) (fun x => 2 * (T x).calls)
      fun x => (Alg.step [11, 7, 2] (v x)).bind fun _ =>
        (t ⟨x, _, rfl⟩).subst fun J : HJob => Hole.fill (T x) J.flat :=
    .step_share record fun held => (does.fast.fill_flat read hM.weaken (fun x => cost x.1) fun x => wf x.1).le
      (Ctx.Le.refl.ext.cut held fun _ => rfl)
  let out (x) (y : Coefficients (s x).basis.length) := (s x).pointOf (y ∘ Fin.cast (s x).length_basis.symm)
  have time := filled.bind (N' := fun _ => 0) (c' := fun _ => 0)
    (k := fun x y => .step [11, 7, 6] (out x y)) (.step _ (Str.poly_pointOf hs.weaken basis.weaken .var))
  refine ⟨_, time.mono (.const 3) (fun x => ?_) fun x => Nat.le_floor ?_, fun x =>
    { follows := ?follows
      mem := .step_bind fun _ ⟨_, _, e⟩ => ⟨_, out_step.1 e⟩
      law := fun β hβ env good => ?law }⟩
  case follows =>
    have written : Follows _ _ (Printed.afterWriting _ [11, 7, 2] _) _ :=
      ((Follows.after' (does.follows ⟨x, _, rfl⟩) (wf x) (builds x)).within
        (f := fun t => (Alg.step [11, 7, 2] (v x)).bind fun _ => t)
        fun serves => .bind (.step ..) fun _ _ => serves).mono fun _ _ h => ⟨v x, h⟩
    have filled := written.within
      (f := fun t => (Alg.step [11, 7, 1] ((s x).basis, (s x).lgR)).bind fun _ => t.bind fun y =>
        .step [11, 7, 6] (out x y)) fun serves => .bind (.step ..) fun _ _ => serves.bind fun _ _ => .step ..
    exact filled.mono fun _ _ h => ⟨_, _, h⟩
  case law =>
    obtain ⟨_, dist, near⟩ := does.exists_law ⟨x, _, rfl⟩ ((T x).box (wf x) β) env
    have filled := Law.subst (S := holeSig) dist fun J hJ =>
      dist_fill (wf x) β (does.fast.wf ⟨x, _, rfl⟩ J (hJ.mono holeAns_of_laws))
    have noted := Law.step_bind (l := [11, 7, 2]) (a := v x) (k := fun _ => _) filled
    obtain ⟨L, hL, hU⟩ := law x β env
    exact ⟨_, .step_bind (noted.map (out x)), good.tv_le hβ hL hU (Decoder.nearQ_of_le (near (fine x)))⟩
  · have : 1 ≤ ⌈1 / (s x).δ⌉₊ := Nat.ceil_pos.2 (one_div_pos.2 (c x).range.pos)
    omega
  · grw [← Nat.floor_le (c x).range.decodeCalls_nonneg, ← calls x]
    simp

/-- The objects derived from the string are formed first; then the basis of `X` and `lg R` are recorded. -/
private theorem exists_samplers {Γ : Ctx} {n p : Γ.ι → ℕ} {s : ∀ i, Str (n i) (p i)} (hΓ : (QCtx.of Γ).Ok)
    (hs : Poly Γ s) (c : ∀ i, (s i).Formed) : ∃ u : ∀ i, Alg holeSig (Fin (n i) → ℚ),
    HFast Γ (fun i => n i * p i) (fun _ => 1) (fun i => ⌈1 / (s i).δ⌉₊) (fun i => samplerCalls (n i) (s i).δ) u ∧
      ∀ i, (s i).IsSampler (u i) := by
  let both i := ((s i).derived, (s i).basis, (s i).lgR)
  let Δ := Γ.ext _ fun i y => y = both i
  have held : Poly Δ fun y => both y.1 := Poly.var.congr fun y => y.2.2
  have bound : PBd Γ fun i => (s i).lgR := (Str.poly_lgR hs (Str.known hs fun i => (c i).range)).bd
  obtain ⟨v, hv, H⟩ := exists_sampler hΓ.ofExt hs.weaken (fun y => c y.1) held.fst held.snd.fst
    (.of_bd held.snd.snd bound.weaken)
  refine ⟨_, .share (Str.known hs fun i => (c i).range) fun known => .step_share
    ((Str.poly_basis hs.weaken known).mk (Str.poly_lgR hs.weaken known).toPoly) fun recorded => ?_,
    fun i => H ⟨i, _, rfl⟩⟩
  exact hv.le (Ctx.Le.refl.ext.ext.cut (known.weaken.mk recorded) fun _ => rfl)

/-- P03 Proposition 11.7. -/
theorem exists_samplerQ : ∃ u, SamplerQ u := by
  classical
  have self : Poly (.of AnyStr) fun x => x := .self
  obtain ⟨run, time, H⟩ := exists_samplers (Γ := (Ctx.of AnyStr).sub (·.2.Formed))
    (.of self.un_leafCount.weakenSub (PBd.weakenSub .sz)) self.sigma_snd.weakenSub fun x => x.2
  have onFormed {n p} {s : Str n p} (h : s.Formed) :
      s.IsSampler (if h : s.Formed then run ⟨⟨(⟨n⟩, ⟨p⟩), s⟩, h⟩ else .pure 0) := by
    simpa only [h, dite_true] using H ⟨⟨(⟨n⟩, ⟨p⟩), s⟩, h⟩
  refine ⟨fun n p s => if h : s.Formed then run ⟨⟨(⟨n⟩, ⟨p⟩), s⟩, h⟩ else .pure 0, time.congr fun x => ?_, onFormed⟩
  simp only [show x.1.2.Formed from x.2, dite_true]

end QL.P03
