/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Numbers
public import QLStatement.P01.Three.Forms

/-! TRUSTED. No machine here. Normalizations, rank-two oracles and the forms of the improvement procedure
(paper 1, Lemma 17.4, Definition 17.7, Section 22). -/

public section

namespace QL

/-! ## Normalization (Lemma 17.4, Definition 17.5) -/

section

variable {S : Interface} {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι]

/-- Lemma C.4 (b): `τ₀` from the rational matrix `Q` of `tr ∘ T` and the bound of Lemma C.1 (b) for its least
eigenvalue. Appendix C has the number 103 in the marks. -/
@[expose] noncomputable def tauText (T : Matrix ι ι (EN k)) : Alg S ℚ := do
  let Q ← Alg.step [103, 4, 2, 1] (trMat T)
  let least ← Alg.step [103, 4, 2, 2] (Q.det / Q.trace ^ (Fintype.card (ι × Fin (2 ^ k)) - 1))
  Alg.step [103, 4, 2, 3] (2 ^ Int.log 2 (least / 2))

/-- Lemma 17.4: the algorithm of the proof, for the bound `s'`. It returns `P01.normalize` of `PaperDetails`
(`MForm.plain_normalText`, `P01.normalize_eq`). -/
@[expose]
noncomputable def MForm.normalText (c : MForm (EN k) ι) (T : Matrix ι ι (EN k)) (s' : ℚ) : Alg S (MForm (EN k) ι) := do
  let G₁ ← Alg.step [17, 4, 1] (c.G + (c.s : EN k) • T)
  let τ₀ ← tauText T
  let ε ← Alg.step [17, 4, 3] ((2 : ℚ) ^ Int.log 2 (c.s * τ₀ / (4 * (Fintype.card ι * 2 ^ k))))
  let G₂ ← Alg.step [17, 4, 4] (G₁.map (roundTo ε))
  Alg.step [17, 4, 5] ⟨c.φ, (4 / 3 : EN k) • G₂, s'⟩

/-- Definition 17.5: the normalization. -/
@[expose]
noncomputable def MForm.normalizationText (c : MForm (EN k) ι) (T : Matrix ι ι (EN k)) : Alg S (MForm (EN k) ι) := do
  c.normalText T (← Alg.step [17, 5] (leastPow2 (4 * c.s)))

/-- Definition 17.5: `c` is normalized, that is, computed by the algorithm in the proof of Lemma 17.4; on the `L_ν` this
is `P01.IsNormalized` of `PaperDetails` (`P01.Codes.isNormalized_iff`). -/
@[expose] def Normalized (L : NLat (EN k) ι) (c : MForm (EN k) ι) : Prop :=
  ∃ c₀, L.IsMajorized c₀ ∧ IsPow2 c.s ∧ 4 * c₀.s ≤ c.s ∧ (c₀.normalText (S := noInterface) L.T c.s).Out ⊤ c

end

/-! ## Rank-two oracles (Definition 17.7) -/

namespace RankTwo

open Matrix NumberField Module

variable {E : Type} [Field E] [NumberField E]

theorem dot_gram_map (r : ℚ) (t : E) (v : Place E) (y z : Fin 2 → ℝ) :
    y ⬝ᵥ (gram r t).map v *ᵥ z = r * ((y 0 - v t * y 1) * (z 0 - v t * z 1)) + y 1 * z 1 / r := by
  simp [gram, dotProduct, mulVec, Fin.sum_univ_two]
  ring

omit [NumberField E] in
theorem isSymm_gram (r : ℚ) (t : E) : (gram r t).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

variable {r : ℚ} (hr : 0 < r) (t : E)

include hr

theorem totPos_gram : TotPos (gram r t) := fun v => by
  refine .of_dotProduct_mulVec_pos ((isSymm_gram r t).map v) fun z hz => ?_
  have h0 : (0 : ℝ) < r := Rat.cast_pos.2 hr
  rw [star_trivial, dot_gram_map, ← sq, ← sq]
  rcases eq_or_ne (z 1) 0 with h | h
  · have : z 0 ≠ 0 := fun e => hz (funext (Fin.forall_fin_two.2 ⟨e, h⟩))
    simp only [h, mul_zero, sub_zero]
    positivity
  · positivity

/-- The lattice (𝓞², 𝔤_{r,t}). -/
@[expose] noncomputable def plane : HermitianLattice E (Fin 2) := .free (.ofE (gram r t) (totPos_gram hr t))

omit hr

variable (E) in
/-- An input of a rank-two oracle (Definition 17.7): a power of two r, an element t of E, and a number ϰ ≥ 0 that is
given by the power of two x = e^{2ϰ}. -/
structure Query where
  /-- the number r of 𝔤_{r,t} -/
  r : ℚ
  /-- the element t of 𝔤_{r,t} -/
  t : E
  /-- the number e^{2ϰ} -/
  x : ℚ
  r_pow : IsPow2 r
  x_pow : IsPow2 x
  one_le_x : 1 ≤ x

variable (E) in
/-- The module 𝓞², with the metric 𝔤_{1,0}; the HNF bases of its submodules do not depend on the metric. -/
@[expose] noncomputable def standard : LatData E (Fin 2) := .free (gram 1 0) (totPos_gram one_pos 0)

variable (E) in
/-- An answer of a rank-two oracle: a form on E², or a saturated submodule of 𝓞². Whether the form is symmetric and the
submodule has rank one is part of `Query.Correct`. -/
abbrev Answer : Type := Matrix (Fin 2) (Fin 2) E ⊕ (standard E).Sub

namespace Query

variable (q : Query E)

omit [Field E] [NumberField E] in
theorem r_pos : 0 < q.r := by exact_mod_cast q.r_pow.pos

/-- The metric 𝔤 of the input. -/
@[expose] def gram : Matrix (Fin 2) (Fin 2) E := RankTwo.gram q.r q.t

/-- The lattice (𝓞², 𝔤) of the input. -/
@[expose] noncomputable def lat : HermitianLattice E (Fin 2) := plane q.r_pos q.t

/-- The number ϰ of the input. -/
@[expose] noncomputable def kappa : ℝ := Real.log q.x / 2

/-- (Form) of Definition 17.7: an integral form 𝔥 on 𝓞² with 𝔤 / 3 ≤ 𝔥 ≤ a₀ e^{2ϰ} 𝔤. -/
structure IsForm (a₀ : ℚ) (H : Matrix (Fin 2) (Fin 2) E) : Prop where
  integral : q.lat.IsIntegralForm H
  lower : TotLe (((1 / 3 : ℚ) : E) • q.gram) H
  upper : TotLe H (((a₀ * q.x : ℚ) : E) • q.gram)

/-- (Line) of Definition 17.7: 𝓞² ∩ S is a line of degree greater than ϰ. -/
structure IsLine (S : Submodule E (Fin 2 → E)) : Prop where
  finrank_eq : finrank E S = 1
  lt_deg : q.kappa < q.lat.metric.degree (q.lat.intersection S)

/-- A correct answer (Definition 17.7), for the number a₀. -/
@[expose] def Correct (a₀ : ℚ) : Answer E → Prop := Sum.elim (q.IsForm a₀) q.IsLine

/-- The encoding of the lattice Π = (𝓞², 𝔤): two unit ideals and the Gram matrix. -/
@[expose] noncomputable def data : LatData E (Fin 2) := .free q.gram (totPos_gram q.r_pos q.t)

/-- An input is given by the encoding of the lattice Π and by the rational number e^(2ϰ). -/
noncomputable instance instEncEN {k : ℕ} : Enc (Query (EN k)) := ⟨fun q => enc (q.data, q.x)⟩

end Query

end RankTwo

section

variable (E : Type) [Field E] [NumberField E]

/-- The rank-two oracle over the integers of `E`. -/
@[expose, reducible] def planeSig : Interface := ⟨RankTwo.Query E, fun _ => RankTwo.Answer E⟩

/-- The oracles of the improvement procedure and of `Approx`. An `Alg SamplingAndCoins` is lifted to an `Alg (Two E)` by
`←`. -/
abbrev Two : Interface := SamplingAndCoins ⊞ planeSig E

variable {E}

/-- A call to the rank-two oracle. -/
@[expose] def askPlane (q : RankTwo.Query E) : Alg (Two E) (RankTwo.Answer E) := .ask (S := Two E) (.inr q)

end

/-! ## Forms (Sections 22.3, 22.6) -/

namespace Descent

open Matrix

section Axis

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

/-- The square `y²` of a functional, the form `y(x) y(x')`. -/
abbrev sqf (y : ι → F) : Matrix ι ι F := vecMulVec y y

/-- The vector `u` of Definition 22.7. -/
@[expose] noncomputable def axis (P : Matrix ι ι F) (χ : ι → F) : ι → F := (χ ⬝ᵥ P⁻¹ *ᵥ χ)⁻¹ • P⁻¹ *ᵥ χ

/-- The number `P(u, u)`. -/
@[expose] noncomputable def axisVal (P : Matrix ι ι F) (χ : ι → F) : F := axis P χ ⬝ᵥ P *ᵥ axis P χ

/-- The form `P + (σ - P(u, u)) χ²`. -/
@[expose]
noncomputable def stretch (P : Matrix ι ι F) (χ : ι → F) (σ : F) : Matrix ι ι F := P + (σ - axisVal P χ) • sqf χ

/-- The functional `ξ° = ξ - ξ(u) χ`. -/
@[expose] noncomputable def circ (P : Matrix ι ι F) (χ ξ : ι → F) : ι → F := ξ - (ξ ⬝ᵥ axis P χ) • χ

end Axis

variable {ι F : Type} [Field F]

/-- The diagonalization `B = ∑ h_l u_l²` in Step 1 of the proof of Lemma 22.18. One step of the elimination: the row and
the column `a` are cleared. -/
@[expose] def elim (B : Matrix ι ι F) (a : ι) : Matrix ι ι F := B - (B a a)⁻¹ • sqf (B a)

/-- The form after `j` steps along the list `l`. -/
@[expose] def elimStage (l : List ι) (B : Matrix ι ι F) (j : ℕ) : Matrix ι ι F := (l.take j).foldl elim B

/-- The functionals `u_l`. -/
@[expose] def diagFun (l : List ι) (B : Matrix ι ι F) (j : Fin l.length) : ι → F := elimStage l B j l[j]

open Classical in
/-- The coefficients `h_l`. -/
@[expose] noncomputable def diagCoef (l : List ι) (B : Matrix ι ι F) (j : Fin l.length) : F :=
  if diagFun l B j l[j] = 0 then 1 else (diagFun l B j l[j])⁻¹

end Descent

/-! ## The objects of Definition 22.7 -/

namespace Descent

open Matrix NumberField RankTwo
open scoped MatrixOrder

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The number `2⁻⁴/(N r)`. -/
@[expose] def mesh (k : ℕ) (r : ℚ) : ℚ := 1 / (2 ^ 4 * (2 ^ k * r))

/-- `t̃`: the coordinates of `t` rounded to nearest multiples of `2⁻⁴/(N r)` (Lemma 22.1). -/
@[expose] noncomputable def roundParam (r : ℚ) (t : EN k) : EN k := roundTo (mesh k r) t

/-- The integral element whose subtraction brings the coordinates of `t` into `(-1/2, 1/2]` (Construction 22.10, 2
(a)). -/
@[expose] noncomputable def nearestInt (t : EN k) : EN k := -roundInt (-t)

/-- The objects `(q, χ, 𝗄, r, Φ')` of Definition 22.7. -/
structure Pair (k : ℕ) (ι : Type) where
  /-- the symmetric form `q` -/
  q : Matrix ι ι (EN k)
  /-- the functional `χ` -/
  χ : ι → EN k
  /-- the number `𝗄` -/
  kk : ℚ
  /-- the number `r` -/
  r : ℚ
  /-- the metric `Φ'` -/
  Φ' : Matrix ι ι (EN k)

namespace Pair

variable (d : Pair k ι)

/-- The vector `u` with `χ(u) = 1` that is `Φ'`-orthogonal to the kernel `Γ` of `χ` (`Pair.Valid.eq_u_iff`). -/
@[expose] noncomputable def u : ι → EN k := axis d.Φ' d.χ

/-- `Φ = Φ' + (2⁸ N - Φ'(u, u)) χ²`. -/
@[expose] noncomputable def Φ : Matrix ι ι (EN k) := stretch d.Φ' d.χ (2 ^ 8 * 2 ^ k)

/-- `t(ξ) = ξ(u)`. -/
@[expose] noncomputable def t (ξ : ι → EN k) : EN k := ξ ⬝ᵥ d.u

/-- `ξ° = ξ - t(ξ) χ`. -/
@[expose] noncomputable def circ (ξ : ι → EN k) : ι → EN k := Descent.circ d.Φ' d.χ ξ

/-- `f = (ξ, χ) : Σ → 𝓞²`. -/
@[expose] def f (ξ : ι → EN k) : Matrix (Fin 2) ι (EN k) := .of ![ξ, d.χ]

/-- `𝔥 ∘ f`. -/
@[expose]
noncomputable def pull (ξ : ι → EN k) (H : Matrix (Fin 2) (Fin 2) (EN k)) : Matrix ι ι (EN k) := (d.f ξ)ᵀ * H * d.f ξ

/-- The triple of Proposition 22.8 (a), for `ξ° = η` and `Υ'' = y`. -/
@[expose] noncomputable def pullback (η : ι → EN k) (F G : Matrix ι ι (EN k)) (s a y : ℚ) : MForm (EN k) ι :=
  ⟨d.q + F, (3 : EN k) • G + ((3 * a * d.r : ℚ) : EN k) • sqf η + ((3 * a / d.r : ℚ) : EN k) • sqf d.χ,
    3 * s + 3 * a * y⟩

end Pair

noncomputable instance instEncPairOfEnum {k : ℕ} {ι : Type} [Enumeration ι] [Enc ι] : Enc (Pair k ι) :=
  ⟨fun d => enc (d.q, d.χ, d.kk, d.r, d.Φ')⟩

end Descent

/-! ## Trials (Construction 22.10) -/

namespace Descent

open Matrix NumberField Module RankTwo
open scoped MatrixOrder

variable {k : ℕ} {ι ι' υ 𝒜 : Type} {κ : 𝒜 → Type} [Fintype ι] [Fintype ι'] [Fintype υ] [∀ α, Fintype (κ α)]
  [Fintype 𝒜] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [DecidableEq ι']

/-- The numbers `Θ` (Definition 22.2), a power of two that is at least one, and `a_0` (Definition 17.7). -/
structure Par where
  Θ : ℚ
  a₀ : ℚ
  pow : IsPow2 Θ
  one_le : 1 ≤ Θ

instance instEncPar : Enc Par := ⟨fun P => enc (P.Θ, P.a₀)⟩

theorem _root_.QL.IsPow2.pow {x : ℝ} (h : IsPow2 x) (n : ℕ) : IsPow2 (x ^ n) := by
  obtain ⟨m, rfl⟩ := h
  exact ⟨m * n, by rw [_root_.zpow_mul, _root_.zpow_natCast]⟩

/-- The input `(𝓞², 𝔤_{r, t})` and `ϰ` of the rank-two oracle, where `r = Θ¹¹` and `e^{2ϰ} = Θ⁴`. -/
@[expose] def Par.exactQuery (P : Par) (t : EN k) : Query (EN k) :=
  ⟨P.Θ ^ 11, t, P.Θ ^ 4, by exact_mod_cast P.pow.pow 11, by exact_mod_cast P.pow.pow 4, one_le_pow₀ P.one_le⟩

/-- The input of the rank-two oracle in 2 (c): `t` is replaced by `t̃`. -/
@[expose] noncomputable def Par.query (P : Par) (t : EN k) : Query (EN k) := P.exactQuery (roundParam (P.Θ ^ 11) t)

/-- `(q, χ, 𝗄, r, Φ')` with `𝗄 = r Θ`, `r = Θ¹¹` and `Φ' = 2⁷ N G` (part 1). -/
@[expose] noncomputable def pairOf (Θ : ℚ) (q : Matrix ι ι (EN k)) (χ : ι → EN k) (G : Matrix ι ι (EN k)) : Pair k ι :=
  ⟨q, χ, Θ ^ 12, Θ ^ 11, (2 ^ 7 * 2 ^ k : EN k) • G⟩

/-- The sampling instance of 2 (a): the integral form `q + χ²`, the metric `Φ`, the center `0` and `ε = 1/8`. -/
@[expose] noncomputable def Pair.inst [Enumeration ι] [QCoord (EN k)] (d : Pair k ι) (M : HermitianLattice (EN k) ι) :
    SamplingInstance :=
  M.inst (d.q + sqf d.χ) d.Φ 0 true

/-- The element of `ξ + 𝓞 χ` for which the coordinates of `t` lie in `(-1/2, 1/2]` (2 (a)). -/
@[expose] noncomputable def Pair.reduce (d : Pair k ι) (ξ : ι → EN k) : ι → EN k := ξ - nearestInt (d.t ξ) • d.χ

/-- The number `z_ℓ` with `(z_ℓ, 1) ∈ ℓ_E` (2 (e)). -/
@[expose] noncomputable def slope (S : Submodule (EN k) (Fin 2 → EN k)) : EN k := projOf S 0 1 / projOf S 1 1

/-- `J ∩ ker(ξ - z χ)` (2 (e)). -/
@[expose] noncomputable def Pair.cut (d : Pair k ι) (J : Submodule (EN k) (ι → EN k)) (ξ : ι → EN k) (z : EN k) :
    Submodule (EN k) (ι → EN k) := J ⊓ LinearMap.ker (dotProductBilin (EN k) (EN k) (ξ - z • d.χ))

/-- The majorized form of Proposition 22.8 (a) in 2 (d), with `a = 3/2 a_0 Θ⁴` and `Υ'' = 3 r Θ² λ`, `λ = μ²`, for
`ξ° = η`. -/
@[expose] noncomputable def Par.pullback (P : Par) (μ : ℚ) (d : Pair k ι) (G : Matrix ι ι (EN k)) (ξ η : ι → EN k)
    (H : Matrix (Fin 2) (Fin 2) (EN k)) : MForm (EN k) ι :=
  d.pullback η (d.pull ξ H) G (P.Θ * μ ^ 2) (3 / 2 * P.a₀ * P.Θ ^ 4) (3 * P.Θ ^ 11 * P.Θ ^ 2 * μ ^ 2)

end Descent

/-! ## The forms of the proof of Proposition 22.19 -/

namespace Descent.Calculus

open Matrix NumberField
open scoped MatrixOrder

variable {k : ℕ} {ι ι' υ 𝒜 : Type} {κ : 𝒜 → Type} [Fintype ι] [Fintype ι'] [Fintype υ] [∀ α, Fintype (κ α)]
  [Fintype 𝒜] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [∀ α, DecidableEq (κ α)]
  (C : Calculus (EN k) ι ι' υ 𝒜 κ)

/-- `λ_0 = 2⁻⁴ λ / rk Σ`. -/
@[expose] def lam₀ (_ : Calculus (EN k) ι ι' υ 𝒜 κ) (lam : ℚ) : ℚ := lam / (2 ^ 4 * Fintype.card ι)

/-- The `α` with `|α| ≥ e_*`; they lie in `𝒫_j`. -/
@[expose] def highSet : Finset 𝒜 := {α | eStar C.t ≤ C.size α}

/-- `K_1 = K_0 - 3 λ_0 T`. -/
@[expose] noncomputable def K₁ (lam : ℚ) (K₀ : Matrix ι ι (EN k)) : Matrix ι ι (EN k) :=
  K₀ - ((3 * C.lam₀ lam : ℚ) : EN k) • C.L.T

/-- Proof of 22.19, Step 2: `K^* + W^* + 3 λ_0 T`, with `W^* = pr_*(K_1 - K^*)`; read by the text for rank two
(`Side/RankTwo/Text`). -/
@[expose] noncomputable def target (lam : ℚ) (K₀ Ks : Matrix ι ι (EN k)) : Matrix ι ι (EN k) :=
  Ks + C.proj (C.K₁ lam K₀ - Ks) + ((3 * C.lam₀ lam : ℚ) : EN k) • C.L.T

/-- `G = 2 i_0 n_s K^* + 2 R K_2`, with `K_2 = K - K^*`. -/
@[expose] noncomputable def majorant (_ : Calculus (EN k) ι ι' υ 𝒜 κ) (n i₀ : ℕ) (Ks K : Matrix ι ι (EN k)) :
    Matrix ι ι (EN k) :=
  (2 * i₀ * n : EN k) • Ks + (2 * Fintype.card ι : EN k) • (K - Ks)

end Descent.Calculus

end QL
