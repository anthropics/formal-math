/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Decoder.Poly
public import QL.P02.Iterate.Finite
import QL.Run.Texts.BriskCosts
import QL.Text.Alg.Value.Compute
import QL.P02.Decoder.Estimate

/-! # Paper 2, Proposition B.2: running times of the algorithms of Section 21 -/

public section

namespace QL.P02

open Alg Matrix Real

/-! ## The sizes of the points `ξᵢ` -/

private theorem subst_forEachUntil {S S' : Interface} {α β σ : Type} (h : ∀ q : S.Query, Alg S' (S.Answer q))
    (l : List β) (s : σ) (f : β → σ → Alg S (σ ⊕ α)) :
    (forEachUntil l s f).subst h = forEachUntil l s fun x s => (f x s).subst h := by
  simp only [forEachUntil, subst]
  congr 1
  funext ⟨l, s⟩
  cases l <;> rfl

/-- What a stage adds to `ξ` can also be added at the offset `0`: the possible values of a median of means do not
depend on the queries. -/
theorem out_stage {n k k' m q p : ℕ} {P : Setup ℚ n k' q} {ϱ : ℚ} {x₁ i} {ω : Mom ℚ n k m q} {ξ ξ'}
    (h : (P.stage p ϱ x₁ i ω ξ).Out ⊤ ξ') : ∃ v, (P.stage p ϱ 0 i ω 0).Out ⊤ v ∧ ξ' = ξ + v := by
  obtain ⟨y, out, last⟩ := h
  obtain rfl := out_step.1 last
  refine ⟨_, ⟨y, ?_, out_step.2 rfl⟩, by split <;> simp⟩
  have blind {α} (t : Alg (testSig k m q p) α) a := @out_subst _ ⟨Unit, fun _ => Bool⟩ _ t a ⊤ fun _ => ask ()
  refine (blind ..).1 (cast ?_ ((blind ..).2 out))
  simp only [estimate, batchMean, batchScores, firstAccepting, subst, subst_mapA, subst_forEachUntil, Fam.ray]

/-- `z` is a sum of at most `N` terms with the property `Q`. -/
private def SumOf {V : Type} [AddMonoid V] (Q : V → Prop) (N : ℕ) (z : V) : Prop :=
  ∃ w : List V, (w.length ≤ N ∧ ∀ v ∈ w, Q v) ∧ z = w.sum

private theorem SumOf.mono {V : Type} [AddMonoid V] {Q : V → Prop} {N N' : ℕ} {z : V} (h : SumOf Q N z) (le : N ≤ N') :
    SumOf Q N' z :=
  h.imp fun _ hw => ⟨⟨hw.1.1.trans le, hw.1.2⟩, hw.2⟩

private theorem SumOf.add {V : Type} [AddMonoid V] {Q : V → Prop} {N : ℕ} {z y : V} (h : SumOf Q N z) (hy : Q y) :
    SumOf Q (N + 1) (z + y) := by
  obtain ⟨w, ⟨length_le, terms⟩, rfl⟩ := h
  refine ⟨w ++ [y], ⟨by simpa using length_le, fun v hv => ?_⟩, by simp⟩
  rcases List.mem_append.1 hv with hv | hv
  exacts [terms v hv, List.mem_singleton.1 hv ▸ hy]

/-! ## Repetitions, experiments and medians of means -/

variable {Γ : Ctx} {n k m q p l N c : Γ.ι → ℕ} {B : ∀ i, List (QVec (n i))}

derive_poly rep as Brisk given (ht : Brisk Γ ans t)

@[poly] theorem poly_toK {x : ∀ i, QVec (n i)} (hx : Poly Γ x) : Poly Γ fun i => (toK (x i) : Fin (n i) → ℚ) := hx

/-- The basis is given together with its dual basis. -/
structure Duals (Γ : Ctx) {n : Γ.ι → ℕ} (B : ∀ i, List (QVec (n i))) : Prop where
  dim : PolyU Γ n
  basis : Poly Γ B
  dual : Poly Γ fun i => dualL (B i)
  indep : ∀ i, Indep (B i)

local_rules Duals

/-- The label is read off the inner products with the members of the dual basis. -/
@[poly] theorem poly_labQ {z : ∀ i, QVec (n i)} (hB : Duals Γ B) (hq : Poly Γ q) (hz : Poly Γ z) :
    Poly Γ fun i => labQ (B i) (q i) (z i) :=
  Poly.fun_map (φ := fun i (y : ℚ) => ((q i * y).num : ZMod (q i)))
    (Common.poly_coords_of_dual hB.basis.un_length.bd (poly_dualOf_of_dualL hB.dim hB.basis hB.dual) hz) (by poly)

derive_poly expScore [expPoint] given (K := ℚ), unary n

variable {τ σ χ e : Γ.ι → ℚ} {u : ∀ i, Fin (n i) → ℚ}

@[poly] theorem poly_expQuery {y : ∀ i, Fin (m i) → QVec (n i) × ℚ} {r : ∀ i, Rerand (k i) (m i) (q i)} (hB : Duals Γ B)
    (hq : Poly Γ q) (hp : PolyU Γ p) (hu : Poly Γ u) (hy : Poly Γ y) (hr : Poly Γ r) :
    Poly Γ fun i => expQuery (labQ (B i) (q i)) (p i) (u i) (y i) (r i) := by
  poly [expQuery]

@[poly] theorem swift_test {y : ∀ i, Query (k i) (m i) (q i) (p i)} (hy : Poly Γ y) {ans} :
    Brisk Γ ans fun i => ask (S := testSig (k i) (m i) (q i) (p i)) (y i) :=
  .ask hy (.of_le (.const 9) fun _ (a : Bool) _ => (show ∀ a : Bool, leafCount a ≤ 9 by decide) a)

@[poly] theorem swift_firstAccepting {xs : ∀ i, List (Exp ℚ (n i) (k i) (m i) (q i))} (hn : PolyU Γ n) (hB : Duals Γ B)
    (hq : Poly Γ q) (hp : PolyU Γ p) (hτ : Poly Γ τ) (hσ : Poly Γ σ) (hχ : Poly Γ χ) (hu : Poly Γ u)
    (hx : Poly Γ xs) {ans} :
    Brisk Γ ans fun i => firstAccepting (labQ (B i) (q i)) (τ i) (p i) (σ i) (χ i) (u i) (xs i) := by
  poly [firstAccepting]
  exact .unit

theorem poly_median {W : Γ.ι → Type} [∀ i, Enc (W i)] [∀ i, Zero (W i)] {near : ∀ i, W i → W i → Prop}
    {l : ∀ i, List (W i)} (hl : Poly Γ l) (h0 : Poly Γ fun i => (0 : W i))
    (h : Poly (Γ.all fun i => W i × W i) fun x => near x.1 x.2.1.1 x.2.1.2) :
    Poly Γ fun i => median (near i) (l i) := by poly [median]

theorem poly_medianOf {a b : Γ.ι → Type} [∀ i, Fintype (a i)] [∀ i, Fintype (b i)] [∀ i, Enumeration (a i)]
    [∀ i, Enumeration (b i)] [∀ i, Enc (a i)] [∀ i, Enc (b i)] [∀ i, Enc.Injective (a i)] [∀ i, Enc.Injective (b i)]
    {l : ∀ i, List (Matrix (a i) (b i) ℚ)} (ha : PolyEnum Γ a) (hb : PolyEnum Γ b) (he : Poly Γ e) (hl : Poly Γ l) :
    Poly Γ fun i => medianOf (e i) (l i) :=
  poly_median hl (by poly) (by poly)

/-- The family of parameter triples is given, and its length is polynomially bounded. -/
structure Fam.Given (Γ : Ctx) {n : Γ.ι → ℕ} (F : ∀ i, Fam ℚ (n i)) : Prop where
  len : Poly Γ fun i => (F i).h
  bd : PBdR Γ fun i => (F i).h
  width : Poly Γ fun i => (F i).σ₀
  noise : Poly (Γ.all fun _ => ℚ) fun x => (F x.1).χ x.2.1
  offset : Poly (Γ.all fun _ => ℚ) fun x => (F x.1).offset x.2.1

section
variable {h : Γ.ι → ℚ} (hh : Poly Γ h) (bd : PBdR Γ fun i => h i) (hσ : Poly Γ σ) (hχ : Poly Γ χ) (hu : Poly Γ u)
include hh bd hσ hχ hu

@[poly] theorem Fam.Given.ray : Fam.Given Γ fun i => .ray (h i) (σ i) (χ i) (u i) where
  len := hh
  bd := bd
  width := hσ
  noise := by dsimp only [Fam.ray]; poly
  offset := hu.weaken

@[poly] theorem Fam.Given.path : Fam.Given Γ fun i => .path (h i) (σ i) (χ i) (u i) where
  len := hh
  bd := bd
  width := hσ
  noise := hχ.weaken
  offset := by dsimp only [Fam.path]; poly

end

@[poly] theorem Fam.Given.estimate {a b : Γ.ι → Type} [∀ i, Fintype (a i)] [∀ i, Fintype (b i)] [∀ i, Enumeration (a i)]
    [∀ i, Enumeration (b i)] [∀ i, Enc (a i)] [∀ i, Enc (b i)] [∀ i, Enc.Injective (a i)] [∀ i, Enc.Injective (b i)]
    {F : ∀ i, Fam ℚ (n i)} {stat : ∀ i, List (KMat ℚ (n i)) → Matrix (a i) (b i) ℚ}
    {ω : ∀ i, Mom ℚ (n i) (k i) (m i) (q i)} (hF : Fam.Given Γ F) (hn : PolyU Γ n) (hB : Duals Γ B) (hq : Poly Γ q)
    (hp : PolyU Γ p) (hτ : Poly Γ τ) (ha : PolyEnum Γ a) (hb : PolyEnum Γ b)
    (hs : Poly (Γ.all fun i => List (KMat ℚ (n i))) fun x => stat x.1 x.2.1)
    (he : Poly Γ e) (hω : Poly Γ ω) {ans} :
    Brisk Γ ans fun i => estimate (labQ (B i) (q i)) (τ i) (p i) (F i) (stat i) (e i) (ω i) := by
  poly [poly_medianOf, P02.estimate, batchMean, meanOf, batchScores]

/-- The Gram matrix of the reversed dual basis and its Gram-Schmidt coefficients, for the map `NP*`. -/
@[expose] noncomputable def planeFrame {n : ℕ} (B : List (QVec n)) :
    Matrix (Fin B.length) (Fin B.length) ℚ × Matrix (Fin B.length) (Fin B.length) ℚ :=
  let G := ((gramL B)⁻¹.map (↑) : Matrix _ _ ℚ).submatrix Fin.rev Fin.rev
  (G, of (gsMu G))

theorem poly_planeFrame (hB : Poly Γ B) (inverse : Poly Γ fun i => (gramL (B i))⁻¹) (h : ∀ i, Indep (B i)) :
    Poly Γ fun i => planeFrame (B i) :=
  have reversed : Poly Γ fun i => of fun j l : Fin (B i).length => (gramL (B i))⁻¹ j.rev l.rev := by poly
  Poly.share (a := fun i => (planeFrame (B i)).1) reversed fun gram =>
    gram.mk (gram.gsMu_fun fun x => gsSq_ne_zero ((h x.1).posDef.inv.submatrix Fin.rev_injective))

theorem brisk_planeDual {t : ∀ i, Fin (n i) → ℚ} (hB : Poly Γ B) (plane : Poly Γ fun i => planeFrame (B i))
    (ht : Poly Γ t) (h : ∀ i, Indep (B i)) : Brisk Γ (fun _ => ⊤) fun i => planeDual (B i) (t i) := by
  have target : Poly Γ fun i (j : Fin (B i).length) => -(toK (B i)[j.rev] ⬝ᵥ t i) := by poly
  exact .bind (feas_planeText_of_gsMu plane.fst
    (fun i => gsSq_ne_zero ((h i).posDef.inv.submatrix Fin.rev_injective)) target plane.snd) (.pure (by poly))

/-- What depends on the basis alone, and the precision `j`, which may be computed from `‖B̃‖²`. -/
@[expose] noncomputable def Job.basisData {n : ℕ} (J : Job n) :=
  (dualL J.B, basisFrame J.B, planeFrame J.B, gsMaxSq J.B, UnaryNumber.mk J.j)

/-- Each part is computed once, from the earlier ones. -/
theorem Job.poly_basisData {J : ∀ i, Job (n i)} (hn : PolyU Γ n) (hB : Poly Γ fun i => (J i).B)
    (indep : ∀ i, Indep (J i).B) (hj : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι}, Δ.Le Γ φ →
      (Poly Δ fun x => gsMaxSq (J (φ x)).B) → PolyU Δ fun x => (J (φ x)).j) : Poly Γ fun i => (J i).basisData :=
  (poly_dualL hn hB).share fun dual =>
    (poly_basisFrame hn.weaken hB.weaken dual fun _ => indep _).share fun frame =>
      (poly_gsMaxSq_of_table frame.fst.snd).share fun longest =>
        dual.weaken.weaken.mk (frame.weaken.mk ((poly_planeFrame hB.weaken⁺ frame.snd.fst.weaken fun _ => indep _).mk
          (longest.mk (hj Ctx.Le.refl.ext.ext.ext longest))))

@[poly] theorem poly_bestCol {M : ∀ i, Matrix (Fin (n i)) (Fin (c i)) ℚ} {f : ∀ i, Fin (c i) → ℚ}
    (hc : PolyU Γ c) (hM : Poly Γ M) (hf : Poly Γ f) : Poly Γ fun i => bestCol (M i) (f i) := by poly [bestCol]

/-! ## The numbers -/

variable {ϱ h v p₀ : Γ.ι → ℚ}

/-- The numbers are given, they satisfy the hypotheses of Proposition 22.2, and `1/ε` is polynomially bounded. -/
structure Par.Given (Γ : Ctx) (n : Γ.ι → ℕ) (P : Γ.ι → Par) : Prop where
  hn : PolyU Γ n
  hk : PolyU Γ fun i => (P i).k
  hm : PolyU Γ fun i => (P i).m
  hq : Poly Γ fun i => (P i).q
  hp : PolyU Γ fun i => (P i).p
  hα : Poly Γ fun i => (P i).α
  hδ : Poly Γ fun i => (P i).δ
  hε : Poly Γ fun i => (P i).ε
  hε₁ : Poly Γ fun i => (P i).ε₁
  inv : PBd Γ fun i => ⌈(P i).ε⁻¹⌉₊
  nums : ∀ i, Nums (n i) (P i).m (P i).q (P i).α (P i).δ (P i).ε (P i).ε₁

/-- So are the basis, `ϱ`, and each part of `basisData`. The field `data` computes the parts together, for a caller that
keeps them. -/
structure Job.Given (Γ : Ctx) {n : Γ.ι → ℕ} (J : ∀ i, Job (n i)) : Prop extends Par.Given Γ n fun i => (J i).toPar where
  hB : Poly Γ fun i => (J i).B
  hϱ : Poly Γ fun i => (J i).ϱ
  dual : Poly Γ fun i => dualL (J i).B
  frame : Poly Γ fun i => basisFrame (J i).B
  plane : Poly Γ fun i => planeFrame (J i).B
  longest : Poly Γ fun i => gsMaxSq (J i).B
  hj : PolyU Γ fun i => (J i).j
  data : Poly Γ fun i => (J i).basisData
  ok : ∀ i, (J i).Ok

local_rules Par.Given Job.Given

/-- Nothing is kept yet: a part that is asked for is computed. -/
theorem Par.Given.withBasis {J : ∀ i, Job (n i)} (h : Par.Given Γ n fun i => (J i).toPar)
    (hB : Poly Γ fun i => (J i).B) (hϱ : Poly Γ fun i => (J i).ϱ) (ok : ∀ i, (J i).Ok)
    (hj : PolyU Γ fun i => (J i).j) (fromLongest : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι}, Δ.Le Γ φ →
      (Poly Δ fun x => gsMaxSq (J (φ x)).B) → PolyU Δ fun x => (J (φ x)).j) : Job.Given Γ J :=
  have indep i := (ok i).indep
  have dual := poly_dualL h.hn hB
  { h with
    hB, hϱ, dual, hj, ok
    frame := dual.share fun dual => poly_basisFrame h.hn.weaken hB.weaken dual fun _ => indep _
    plane := (poly_gramL hB).matrix_inv.share fun inverse => poly_planeFrame hB.weaken inverse fun _ => indep _
    longest := poly_gsMaxSq hB indep
    data := Job.poly_basisData h.hn hB indep fromLongest }

/-- The parts are read from the place where they were written. -/
theorem Job.Given.of_data {J : ∀ i, Job (n i)} (hJ : Job.Given Γ J) (kept : Poly Γ fun i => (J i).basisData) :
    Job.Given Γ J :=
  { hJ with
    dual := kept.fst.resize hJ.dual.leafCount
    frame := kept.snd.fst.resize hJ.frame.leafCount
    plane := kept.snd.snd.fst.resize hJ.plane.leafCount
    longest := kept.snd.snd.snd.fst.resize hJ.longest.leafCount
    hj := kept.snd.snd.snd.snd.resize (Poly.leafCount hJ.hj)
    data := kept }

theorem Par.Given.inv_ε {P : Γ.ι → Par} (h : Par.Given Γ n P) : PBdR Γ fun i => ((P i).ε : ℝ)⁻¹ := by
  refine ⟨_, h.inv, fun i => ?_⟩
  rw [abs_of_pos (inv_pos.2 (h.nums i).ε_pos)]
  exact_mod_cast Nat.le_ceil (P i).ε⁻¹

@[poly] theorem Par.Given.inv_varpi {P : Γ.ι → Par} (h : Par.Given Γ n P) :
    PBdR Γ fun i => ((varpi (P i).δ : ℚ) : ℝ)⁻¹ := by
  refine h.inv_ε.of_le fun i => ?_
  have nums := h.nums i
  have cast_eq : ((varpi (P i).δ : ℚ) : ℝ) = varpi ((P i).δ : ℝ) := by simp [varpi]
  have varpi_pos : 0 < (varpi ((P i).δ : ℝ))⁻¹ := by simpa [varpi] using nums.δ_pos
  rw [cast_eq, abs_of_pos (inv_pos.2 nums.ε_pos), abs_of_pos varpi_pos]
  linarith [nums.len_div.2, nums.small, nums.n2, nums.m1]

/-- The choices are computed in polynomial time; the numbers of batches and experiments, and the length `h` of the
interval of a factor, count in unary. Numbers without argument come as lists; the counts may read the real numbers. -/
structure Job.Computed [Rounding] (Γ : Ctx) {n : Γ.ι → ℕ} (J : ∀ i, Job (n i)) : Prop where
  reals : Poly Γ fun i => let c := (J i).choices; [c.A.χ₀, c.A.h, c.A.τ, c.A.top, c.floor, c.sigmaUp, c.rhoUp]
  counts : (Poly Γ fun i => let c := (J i).choices; [c.A.χ₀, c.A.h, c.A.τ, c.A.top, c.floor, c.sigmaUp, c.rhoUp]) →
    Poly Γ fun i => let c := (J i).choices; [c.count, c.tests, c.runs]
  s : ∀ {x}, Poly Γ x → Poly Γ fun i => (J i).choices.A.s (x i)
  start : ∀ {x}, Poly Γ x → Poly Γ fun i => (J i).choices.A.start (x i)
  path : ∀ {x}, Poly Γ x → Poly Γ fun i => (J i).choices.A.path (x i)
  batches : ∀ {x}, Poly Γ x → PolyU Γ fun i => (J i).choices.A.batches (x i)
  size : ∀ {x y}, Poly Γ x → Poly Γ y → Poly Γ fun i => (J i).choices.A.size (x i) (y i)
  tries : ∀ {N}, Poly Γ N → PolyU Γ fun i => (J i).choices.A.tries (N i)
  factor : ∀ {h : Γ.ι → ℚ}, Poly Γ h → (PBd Γ fun i => ⌈h i⌉₊) →
    Brisk Γ (fun _ => ⊤) fun i => (J i).choices.factor (h i)
  noise : ∀ {x}, Poly Γ x → Brisk Γ (fun _ => ⊤) fun i => (J i).choices.noise (x i)
  bit : Brisk Γ (fun _ => ⊤) fun i => (J i).choices.bit
  rerand : Brisk Γ (fun _ => ⊤) fun i => (J i).choices.rerand
  onX : ∀ {x}, Poly Γ x → Brisk Γ (fun _ => ⊤) fun i => (J i).choices.onX (x i)
  onG : ∀ {l x}, PolyU Γ l → Poly Γ x → Brisk Γ (fun _ => ⊤) fun i => (J i).choices.onG (l i) (x i)

/-- The choices are allowed and are computed in polynomial time. -/
class Rounding.Fast [Rounding] : Prop extends Rounding.Allowed where
  computed : ∀ {Γ : Ctx} {n : Γ.ι → ℕ} {J : ∀ i, Job (n i)}, Job.Given Γ J → Job.Computed Γ J

/-- Moreover the numbers without argument are at hand. -/
structure Job.Known [Rounding] (Γ : Ctx) {n : Γ.ι → ℕ} (J : ∀ i, Job (n i)) : Prop extends given : Job.Given Γ J where
  reals : Poly Γ fun i => let c := (J i).choices; [c.A.χ₀, c.A.h, c.A.τ, c.A.top, c.floor, c.sigmaUp, c.rhoUp]
  counts : Poly Γ fun i => let c := (J i).choices; [c.count, c.tests, c.runs]

local_rules Job.Known

namespace Job.Given

variable {J : ∀ i, Job (n i)} {β : Γ.ι → Type} [∀ i, Enc (β i)]

theorem coins {t : ∀ i, Alg coinSig (β i)} (h : Brisk Γ (fun _ => ⊤) t) :
    Brisk Γ (fun i => (finAns : AllowedAnswers (J i).Sig)) fun i => (t i).inl.inl :=
  (h.mono fun _ _ _ _ => trivial).inl.inl

/-- The runs of the test are calls. -/
theorem run [Rounding] {t : ∀ i, Alg (testSig (J i).k (J i).m (J i).q (J i).p) (β i)} (h : Brisk Γ (fun _ => ⊤) t) :
    Brisk Γ (fun _ => finAns) fun i => (t i).subst (J i).draws.run :=
  h.subst (swift_test (Γ := Γ.query _ _) .var).inr.inl (fun _ _ _ _ _ => trivial) fun _ _ => trivial

@[poly] theorem runOnce [Rounding] {y : ∀ i, Query (J i).k (J i).m (J i).q (J i).p} (hy : Poly Γ y) :
    Brisk Γ (fun _ => finAns) fun i => (J i).draws.run (y i) := (swift_test hy).inr.inl

variable [Rounding] [Rounding.Fast] {J : ∀ i, Job (n i)} (hJ : Job.Given Γ J)
include hJ

theorem computed : Job.Computed Γ J := Rounding.Fast.computed hJ

/-- The numbers are computed. -/
theorem known : Job.Known Γ J := ⟨hJ, hJ.computed.reals, hJ.computed.counts hJ.computed.reals⟩

omit [Rounding] [Rounding.Fast] in
@[poly] theorem duals : Duals Γ fun i => (J i).B := ⟨hJ.hn, hJ.hB, hJ.dual, fun i => (hJ.ok i).indep⟩

omit [Rounding] [Rounding.Fast] in
@[poly high] theorem point {y : ∀ i, Coefficients (J i).B.length} (hl : PolyU Γ l) (hy : Poly Γ y) :
    Poly Γ fun i => gptQ (J i).B (l i) (y i) := poly_gptQ_of_dual hJ.dual hJ.hn hJ.hB hl hy

@[poly] theorem s (hϱ : Poly Γ ϱ) : Poly Γ fun i => (J i).setup.s (ϱ i) := hJ.computed.s hϱ

@[poly] theorem start (hv : Poly Γ v) : Poly Γ fun i => (J i).setup.A.start (v i) := hJ.computed.start hv

@[poly] theorem path (hv : Poly Γ v) : Poly Γ fun i => (J i).setup.A.path (v i) := hJ.computed.path hv

end Job.Given

namespace Job.Known

variable [Rounding] {J : ∀ i, Job (n i)} (hJ : Job.Known Γ J)
include hJ

@[poly] theorem χ₀ : Poly Γ fun i => (J i).setup.χ₀ :=
  (hJ.reals.list_getD (.const 0) (.const 0)).congr fun _ => rfl

@[poly] theorem len : Poly Γ fun i => (J i).setup.h :=
  (hJ.reals.list_getD (.const 1) (.const 0)).congr fun _ => rfl

@[poly] theorem twoPi : Poly Γ fun i => (J i).setup.τ :=
  (hJ.reals.list_getD (.const 2) (.const 0)).congr fun _ => rfl

@[poly] theorem top : Poly Γ fun i => (J i).setup.A.top :=
  (hJ.reals.list_getD (.const 3) (.const 0)).congr fun _ => rfl

@[poly] theorem d (hϱ : Poly Γ ϱ) (hc : PolyU Γ c) : Poly Γ fun i => (J i).setup.d (ϱ i) (c i) := by
  poly [Setup.d]

@[poly] theorem stages (hϱ : Poly Γ ϱ) : PolyU Γ fun i => (J i).setup.stages (ϱ i) := by poly [Setup.stages]

@[poly] theorem momentBound_bd : PBdR Γ fun i => (K0 (J i).m (n i) : ℝ) := .natCast (by poly [K0])

variable [Rounding.Fast]

@[poly] theorem len_bd : PBdR Γ fun i => ((J i).setup.h : ℚ) := by
  refine (hJ.inv_ε.add .one).of_le fun i => ?_
  have good := (hJ.ok i).good
  have len_le : ((J i).setup.h : ℝ) ≤ ((J i).ε : ℝ)⁻¹ + 1 := by
    have nums := hJ.nums i
    linarith [show ((J i).setup.h : ℝ) ≤ lenH (J i).m (J i).δ (J i).α + (J i).ε from good.len_mem.2, nums.small,
      nums.len_div.1,
      nums.one_le_len_div, nums.n2, nums.m1, nums.ε_lt]
  exact (abs_of_pos good.len_pos).trans_le (len_le.trans (le_abs_self _))

theorem path_bd (hv : Poly Γ v) (long : ∀ i, 1 < v i) : PBdR Γ fun i => ((J i).setup.A.path (v i) : ℚ) := by
  refine ((PBdR.ofNat 2).mul (PLog.ratCast hv)).of_le fun i => ?_
  obtain ⟨lower, upper⟩ := (hJ.ok i).good.arith.path _ (long i)
  have log_pos : 0 < log (v i) := log_pos (mod_cast long i)
  rw [re_rat, re_rat] at lower upper
  rw [abs_of_pos (log_pos.trans_le lower), abs_of_pos (by positivity)]
  exact upper.trans (by gcongr; linarith [(hJ.nums i).ε_lt])

theorem size (hv : Poly Γ v) (he : Poly Γ e) (nonneg : ∀ i, 0 ≤ v i) (bv : PBdR Γ fun i => (v i : ℝ))
    (be : PBdR Γ fun i => (e i : ℝ)⁻¹) : PolyU Γ fun i => (J i).setup.A.size (v i) (e i) := by
  have bound : PBdR Γ fun i => 5 * (v i : ℝ) * (e i : ℝ)⁻¹ ^ 2 := by poly
  refine .of_bd (hJ.computed.size hv he) (((PBd.const 2).mul bound.ceil).of_le fun i => ?_)
  simpa only [re_rat, div_eq_mul_inv, inv_pow] using ((hJ.ok i).good.arith.size _ (e i) (nonneg i)).2

/-- The numbers of vectors of the batches for a segment. -/
theorem size_ray (hv : Poly Γ v) (bv : PBdR Γ fun i => (v i : ℝ)) :
    PolyU Γ fun i => (J i).setup.A.size (K0 (J i).m (n i) ^ 2 : ℚ) ((J i).setup.θ₀ / v i) := by
  have error : PBdR Γ fun i => v i * (2 * ((J i).setup.h : ℚ) * ((varpi (J i).δ : ℚ) : ℝ)⁻¹) ^ 2 := by
    poly
  refine hJ.size (by poly) (by poly) (fun _ => sq_nonneg _) ((hJ.momentBound_bd.pow 2).congr fun _ => by push_cast; rfl)
    (error.congr fun _ => ?_)
  simp only [Setup.θ₀, theta0]
  push_cast
  field_simp

/-- The same for a path. -/
theorem size_path (hh : Poly Γ h) (bh : PBdR Γ fun i => (h i : ℝ)) :
    PolyU Γ fun i => (J i).setup.A.size (2 * h i ^ 2 * K0 (J i).m (n i)) (varpi (J i).δ / (300 * n i ^ 2)) := by
  have moment : PBdR Γ fun i => 2 * (h i : ℝ) ^ 2 * K0 (J i).m (n i) := by poly
  have error : PBdR Γ fun i => 300 * (n i : ℝ) ^ 2 * ((varpi (J i).δ : ℚ) : ℝ)⁻¹ := by poly
  exact hJ.size (by poly) (by poly) (fun _ => by positivity) (moment.congr fun _ => by push_cast; rfl)
    (error.congr fun _ => by push_cast; rw [inv_div, div_eq_mul_inv])

/-! ### The decoder -/

@[poly] theorem stage {ω : ∀ i, Mom ℚ (n i) (J i).k (J i).m (J i).q} {ξ : ∀ i, Fin (n i) → ℚ} (hϱ : Poly Γ ϱ)
    (hu : Poly Γ u) (hc : PolyU Γ c) (hω : Poly Γ ω) (hξ : Poly Γ ξ) {ans} :
    Brisk Γ ans fun i => (J i).setup.stage (J i).p (ϱ i) (u i) (c i) (ω i) (ξ i) := by
  have width : Poly Γ fun i => 4 ^ c i * ϱ i := by poly
  have offset : Poly Γ fun i => u i - ξ i := by poly
  have radius : Poly Γ fun i => (J i).setup.d (ϱ i) (c i) := by poly
  poly [Setup.stage]

section
variable {ω : ∀ i, Omega ℚ (n i) (J i).k (J i).m (J i).q} (hϱ : Poly Γ ϱ) (hω : Poly Γ ω)
include hϱ hω

/-- What the stages add to `ξ` is small. -/
private theorem small_step :
    Small Γ _ fun i v => ∃ x ∈ (ω i).zipIdx, ((J i).setup.stage (J i).p (ϱ i) 0 x.2 x.1 0).Out ⊤ v := by
  have index : PolyU (Γ.ext _ fun i x => x ∈ (ω i).zipIdx) fun x => x.2.1.2 :=
    .of_bd Poly.var.snd ((PBd.length hω).weaken.of_le fun x => (List.snd_lt_of_mem_zipIdx x.2.2).le)
  have step : Brisk (Γ.ext _ fun i x => x ∈ (ω i).zipIdx) (fun _ => ⊤) fun x =>
      (J x.1).setup.stage (J x.1).p (ϱ x.1) 0 x.2.1.2 x.2.1.1 0 := by poly
  exact ((Small.mem (hω.list_zipIdx (.const 0))).bind step.feas.small).mono fun i v ⟨x, hx, out⟩ => ⟨x, hx, out⟩

private theorem allStages (hu : Poly Γ u) : Brisk Γ (fun _ => ⊤) fun i => forEach (ω i).zipIdx [0] fun x ξ =>
    ((J i).setup.stage (J i).p (ϱ i) (u i) x.2 x.1 (ξ.getLastD 0)).bind fun ξ' => .pure (ξ ++ [ξ']) := by
  have stages : Poly Γ fun i => (ω i).zipIdx := hω.list_zipIdx (.const 0)
  let Step i v := ∃ x ∈ (ω i).zipIdx, ((J i).setup.stage (J i).p (ϱ i) 0 x.2 x.1 0).Out ⊤ v
  have sums : Small Γ _ fun i => SumOf (Step i) (ω i).zipIdx.length :=
    ((hJ.small_step hϱ hω).list (.length stages)).image (f := fun i w => w.sum) (by poly)
  refine .forEach (fun i done ξ => ξ.length = done.length + 1 ∧ ∀ z ∈ ξ, SumOf (Step i) done.length z)
    (fun _ => ⟨rfl, fun z hz => ⟨[], by simpa using hz⟩⟩) ?_ ?_ stages (by poly) ?_
  · rintro i done x rest ξ split ⟨length_eq, all⟩ _ ⟨ξ', out, rfl⟩
    obtain ⟨y, step, rfl⟩ := out_stage out
    have last : SumOf (Step i) done.length (ξ.getLastD 0) := all _ (by cases ξ using List.reverseRecOn <;> simp_all)
    refine ⟨by simp [length_eq], List.forall_mem_append.2 ⟨fun z hz => (all z hz).mono (by simp), ?_⟩⟩
    simpa using last.add ⟨x, by simp [split], step⟩
  · refine (sums.list ((PBd.length stages).add (.const 1))).mono fun i ξ ⟨done, rest, split, length_eq, all⟩ => ?_
    exact ⟨by simp [length_eq, split], fun z hz => (all z hz).mono (by simp [split])⟩
  · refine .bind (hJ.weaken.stage (by poly) (by poly) (.of_bd (by poly) ?_) (by poly) (by poly)) (by poly)
    refine (PBd.length hω).weaken.of_le fun x => ?_
    obtain ⟨_, _, split, _⟩ := x.2.2
    exact (List.snd_lt_of_mem_zipIdx (l := ω x.1) (k := 0) (by simp [split])).le

/-- `Dec_ω`, for any `ω`. -/
@[poly] theorem decode {c : ∀ i, Coset (J i).B.length (l i)} (hl : PolyU Γ l) (hc : Poly Γ c) :
    Brisk Γ (fun _ => ⊤) fun i => (J i).setup.decode (J i).p (l i) (ϱ i) (ω i) (c i) := by
  refine .step_let (by poly) (.bind (hJ.weaken.allStages hϱ.weaken hω.weaken .var) ?_)
  exact .bind (brisk_planeDual hJ.hB.weaken⁺ hJ.plane.weaken⁺ (by poly) fun _ => (hJ.ok _).indep).compute
    (.step _ (by poly))

end

omit [Rounding.Fast] in
@[poly] theorem segment {x : ∀ i, Fin (n i) → ℚ} {ξ : ∀ i, List (Fin (n i) → ℚ)} (hϱ : Poly Γ ϱ) (hx : Poly Γ x)
    (hξ : Poly Γ ξ) : Poly Γ fun i => (J i).setup.segment (ϱ i) (x i) (ξ i) := by
  classical
  have stages : PolyU Γ fun i => (J i).setup.stages (ϱ i) := hJ.stages hϱ
  have first : PolyU Γ fun i => ((List.range ((J i).setup.stages (ϱ i))).find? fun t =>
      decide ((J i).setup.Far (ϱ i) (x i) (ξ i) t)).getD 0 := by
    refine .of_bd (by poly [Setup.Far]) (stages.bd.of_le fun i => ?_)
    cases found : List.find? _ _ with
    | none => exact Nat.zero_le _
    | some t => exact (List.mem_range.1 (List.mem_of_find?_eq_some found)).le
  exact .let_ (f := fun i (c : UnaryNumber) => (4 ^ c.n * ϱ i, ((J i).setup.d (ϱ i) c.n)⁻¹ • (x i - (ξ i).getD c.n 0)))
    first
    (by poly)

/-! ### The random choices -/

@[poly] theorem factor (hh : Poly Γ h) (bd : PBdR Γ fun i => h i) :
    Brisk Γ (fun _ => finAns) fun i => (J i).draws.factor (h i) :=
  Given.coins (hJ.computed.factor hh (polyU_ceil hh bd).bd)

@[poly] theorem noise (hχ : Poly Γ χ) : Brisk Γ (fun _ => finAns) fun i => (J i).draws.noise (χ i) :=
  Given.coins (hJ.computed.noise hχ)

@[poly] theorem bit : Brisk Γ (fun _ => finAns) fun i => (J i).draws.bit := Given.coins hJ.computed.bit

@[poly] theorem rerand : Brisk Γ (fun _ => finAns) fun i => (J i).draws.rerand := Given.coins hJ.computed.rerand

variable {samp : ∀ i, ℚ → Alg (J i).Sig (QVec (n i))}
  (hs : Brisk (Γ.all fun _ => ℚ) (fun _ => finAns) fun x => samp x.1 x.2.1)
include hs

@[poly] theorem drawPoints (hσ : Poly Γ σ) (hχ : Poly Γ χ) :
    Brisk Γ (fun _ => finAns) fun i => drawPoints (J i).draws (samp i) (σ i) (χ i) := by
  poly [P02.drawPoints]

@[poly] theorem acceptedScore (hc : PolyU Γ c) (hσ : Poly Γ σ) (hχ : Poly Γ χ) (hu : Poly Γ u) :
    Brisk Γ (fun _ => finAns) fun i =>
      acceptedScore (J i).draws (samp i) (J i).setup.lab (J i).setup.τ (c i) (σ i) (χ i) (u i) := by
  poly [P02.acceptedScore, experiment]

@[poly] theorem drawMom {χ : Γ.ι → ℚ → ℚ} (hN : PolyU Γ fun i => (J i).setup.A.size (v i) (e i)) (hp₀ : Poly Γ p₀)
    (hc : PolyU Γ c) (hh : Poly Γ h) (bd : PBdR Γ fun i => h i) (hσ : Poly Γ σ)
    (hχ : Poly (Γ.all fun _ => ℚ) fun x => χ x.1 x.2.1) :
    Brisk Γ (fun _ => finAns) fun i =>
      drawMom (J i).setup.A (J i).draws (samp i) (v i) (e i) (p₀ i) (c i) (h i) (σ i) (χ i) := by
  have numbers : Poly Γ fun i => (UnaryNumber.mk ((J i).setup.A.size (v i) (e i)),
      UnaryNumber.mk ((J i).setup.A.tries ((J i).setup.A.size (v i) (e i) * c i))) :=
    Poly.share hN fun size => Poly.mk size (hJ.weaken.computed.tries (size.un_mul hc.weaken).toPoly)
  replace hN : PolyU Γ fun i => (J i).setup.A.size (v i) (e i) := numbers.fst
  have tries : PolyU Γ fun i => (J i).setup.A.tries ((J i).setup.A.size (v i) (e i) * c i) := numbers.snd
  refine rep.brisk (hJ.computed.batches hp₀) ?_
  poly [drawBatch, drawExp]

@[poly] theorem drawOmega (hϱ : Poly Γ ϱ) (hp₀ : Poly Γ p₀) :
    Brisk Γ (fun _ => finAns) fun i => (J i).setup.drawOmega (J i).draws (samp i) (ϱ i) (p₀ i) := by
  have numbers :
      Poly Γ fun i => (UnaryNumber.mk ((J i).setup.A.size (K0 (J i).m (n i) ^ 2 : ℚ) ((J i).setup.θ₀ / 240)), p₀ i) :=
    Poly.mk (hJ.size_ray (.const 240) (.ofNat 240)) hp₀
  replace hp₀ : Poly Γ p₀ := numbers.snd
  have size : PolyU Γ fun i => (J i).setup.A.size (K0 (J i).m (n i) ^ 2 : ℚ) ((J i).setup.θ₀ / 240) := numbers.fst
  poly [Setup.drawOmega]

/-! ### TestDecoder and NearOrthogonal -/

@[poly] theorem round {err : ∀ i, Alg (J i).Sig (Coefficients (J i).B.length)} (herr : Brisk Γ (fun _ => finAns) err)
    (hl : PolyU Γ l) (hϱ : Poly Γ ϱ) (he : Poly Γ e) (hN : PolyU Γ N) : Brisk Γ (fun _ => finAns) fun i =>
      (J i).setup.round (J i).draws (samp i) (err i) (l i) (ϱ i) (e i) (N i) := by
  unfold Setup.round
  refine .bind (hJ.drawOmega hs hϱ (by poly)) ?_
  refine .bind (.forEachUntil (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial) .unit
    (by poly) .unit ?_) (by poly)
  refine .bind (by poly) (.step_let (by poly) (Feas.whether (by poly) (.bind (Given.run ?_) ?_) (by poly)))
  · poly [Ket.residueOf]
  · poly

@[poly] theorem estimateNow {a : Γ.ι → ℕ} {F : ∀ i, Fam ℚ (n i)}
    {stat : ∀ i, List (KMat ℚ (n i)) → Matrix (Fin (a i)) (Fin (a i)) ℚ} (hF : Fam.Given Γ F) (ha : PolyU Γ a)
    (hc : PolyU Γ c) (hstat : Poly (Γ.all fun i => List (KMat ℚ (n i))) fun x => stat x.1 x.2.1) (he : Poly Γ e)
    (hN : PolyU Γ fun i => (J i).setup.A.size (v i) (e i)) (hp₀ : Poly Γ p₀) : Brisk Γ (fun _ => finAns) fun i =>
      (J i).setup.estimateNow (J i).draws (samp i) (F i) (c i) (stat i) (v i) (e i) (p₀ i) := by
  have numbers : Poly Γ fun i => (UnaryNumber.mk ((J i).setup.A.size (v i) (e i)),
      UnaryNumber.mk ((J i).setup.A.tries ((J i).setup.A.size (v i) (e i) * c i))) :=
    Poly.share hN fun size => Poly.mk size (hJ.weaken.computed.tries (size.un_mul hc.weaken).toPoly)
  replace hN : PolyU Γ fun i => (J i).setup.A.size (v i) (e i) := numbers.fst
  have tries : PolyU Γ fun i => (J i).setup.A.tries ((J i).setup.A.size (v i) (e i) * c i) := numbers.snd
  have batch : Brisk Γ (fun _ => finAns) fun i => runBatch (J i).draws (samp i) (J i).setup.lab (J i).setup.τ
      ((J i).setup.A.size (v i) (e i)) (c i) ((J i).setup.A.tries ((J i).setup.A.size (v i) (e i) * c i)) (F i) := by
    poly [runBatch]
  exact .bind (rep.brisk (hJ.computed.batches hp₀) (batch.bind (by poly [meanOf]))) (by poly [poly_medianOf])

@[poly] theorem pathEstimate {φ : Γ.ι → ℚ} (hσ : Poly Γ σ) (hu : Poly Γ u) (hv : Poly Γ v) (he : Poly Γ e)
    (hφ : Poly Γ φ) :
    Brisk Γ (fun _ => finAns) fun i =>
      (J i).setup.pathEstimate (J i).draws (samp i) (σ i) (u i) (v i) (e i) (φ i) := by
  have ratio : Poly Γ fun i => v i / (φ i * σ i) := by poly
  let Δ := Γ.sub fun i => ¬v i / (φ i * σ i) ≤ 1
  have len_bd : PBdR Δ fun x => ((J x.1).setup.A.path (v x.1 / (φ x.1 * σ x.1)) : ℚ) :=
    hJ.weakenSub.path_bd ratio.weakenSub fun x => not_le.1 x.2
  simp only [Setup.pathEstimate]
  refine .ite (by poly) (by poly) ?_
  refine .share (hJ.path ratio).weakenSub fun len => ?_
  have known := hJ.weakenSub.weaken (Γ := Δ) (P := fun x y => y = (J x.1).setup.A.path (v x.1 / (φ x.1 * σ x.1)))
  exact known.estimateNow (by poly) (.path len len_bd.weaken (by poly) (by poly) (by poly)) known.hn
    (.const (UnaryNumber.mk 1)) (by poly) (by poly) (known.size_path len len_bd.weaken) (by poly)

@[poly] theorem direction (hσ : Poly Γ σ) (hu : Poly Γ u) (hv : Poly Γ v) (he : Poly Γ e) :
    Brisk Γ (fun _ => finAns) fun i => (J i).setup.direction (J i).draws (samp i) (σ i) (u i) (v i) (e i) := by
  have size : PolyU Γ fun i => (J i).setup.A.size (K0 (J i).m (n i) ^ 2 : ℚ) ((J i).setup.θ₀ / (24000 * n i ^ 2)) :=
    hJ.size_ray (by poly) (by push_cast; poly)
  have offset : Poly Γ fun i => ((J i).setup.χ₀ / σ i) • u i := by poly
  poly [Setup.direction]

end Job.Known

namespace Job

variable [Rounding] {J : ∀ i, Job (n i)}

/-- The type of `fixed`. -/
abbrev Fixed {n : ℕ} (J : Job n) : Type := (List (QVec n) × Matrix (Fin J.B.length) (Fin J.B.length) ℚ ×
  Matrix (Fin J.B.length) (Fin J.B.length) ℚ) × List ℚ × UnaryNumber

/-- What `Dec_ω` needs beyond the input: the dual basis, the table for `NP*`, the real numbers and the precision of the
test. -/
@[expose] noncomputable def fixed {n : ℕ} (J : Job n) : J.Fixed :=
  let c := J.choices
  ((dualL J.B, planeFrame J.B), [c.A.χ₀, c.A.h, c.A.τ, c.A.top, c.floor, c.sigmaUp, c.rhoUp], ⟨J.p⟩)

theorem Known.fixed (hJ : Job.Known Γ J) : Poly Γ fun i => (J i).fixed :=
  (hJ.dual.mk hJ.plane).mk (hJ.reals.mk hJ.hp)

variable [Rounding.Fast] (hJ : Job.Given Γ J)
include hJ

theorem Given.fixed : Poly Γ fun i => (J i).fixed := hJ.known.fixed

/-- These values are read from the place where they were written. -/
theorem Given.known_fixed (kept : Poly Γ fun i => (J i).fixed) : Job.Known Γ J :=
  { hJ.known with
    dual := kept.fst.fst.resize hJ.dual.leafCount
    plane := kept.fst.snd.resize hJ.plane.leafCount
    reals := kept.snd.fst.resize hJ.computed.reals.leafCount
    hp := kept.snd.snd.resize (Poly.leafCount hJ.hp) }

end Job

end QL.P02
