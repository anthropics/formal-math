/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Text.One.Reduction
public import QLStatement.Base.Routines.CoinMap
public import QLStatement.Base.Tie.Run.Trace

/-! TRUSTED; no machine here. Paper 3: the finite-precision versions of the estimators (Lemma A.2), the estimation of
expectations (Proposition 11.4), and the choice of `ζ` (proof of Theorem 5.1). In the marks of paper 3, Appendix A is
the section `22` and Appendix B the section `23`. -/

public section

namespace QL.P03

open QL.Common Matrix Real Alg

variable {n m len : ℕ} {G : Type}

/-! ## Lemma A.2 -/

/-- The variables `ϱ, y, ς₁`; `ξ`; `ϱ', ς₂`; `ς₃, j` of Definition 11.2, or approximations of them. -/
abbrev Vars (R V I : Type) : Type := ((R × R) × Bool) × V × (R × Bool) × Bool × I

/-- A bit as a sign. -/
@[expose] def sgnB (b : Bool) : ℤ := bif b then 1 else -1

namespace Vars

variable {R V I : Type} (d : Vars R V I)

/-- The Rayleigh variable `ϱ`. -/
abbrev ϱ : R := d.1.1.1

/-- The uniform variable `y`. -/
abbrev y : R := d.1.1.2

/-- The sign `ς₁`. -/
abbrev s₁ : Bool := d.1.2

/-- The Gaussian vector `ξ`. -/
abbrev ξ : V := d.2.1

/-- The Rayleigh variable `ϱ'`. -/
abbrev ϱ' : R := d.2.2.1.1

/-- The sign `ς₂`. -/
abbrev s₂ : Bool := d.2.2.1.2

/-- The sign `ς₃`. -/
abbrev s₃ : Bool := d.2.2.2.1

/-- The index `j`. -/
abbrev j : I := d.2.2.2.2

end Vars

/-- The objects that are listed in Definition A.1, other than `p`: `kind` is `μ₀` for (Gradient), and for
(Extrapolation) the choice between the `ϑ_j` (`true`) and `1`, with the approximations of the coordinates of `t`. -/
structure Est (n : ℕ) : Type where
  B : Matrix (Fin n) (Fin n) ℚ
  τ2 : ℚ
  (J h hψ : ℕ)
  ψ : Rep ℚ n
  w : Fin ψ.k → ℚ
  kind : (Fin ψ.k → ℚ) ⊕ Bool × (Fin ψ.k → ℚ)

instance encEst : Enc (Est n) :=
  ⟨fun e => enc (e.B, e.τ2, UnaryNumber.mk e.J, UnaryNumber.mk e.h, UnaryNumber.mk e.hψ, e.ψ, e.w, e.kind)⟩

/-- `h₁ = h + p + 2 h_ψ + ⌈lg (n J)⌉ + 6` -/
@[expose] def hOne (n p J h hψ : ℕ) : ℕ := h + p + 2 * hψ + Nat.clog 2 (n * J) + 6

/-- The integer `h'` of the proof of Lemma A.2. -/
@[expose] def hFine (p J h hψ : ℕ) : ℕ := 2 * (h + p + 6 * hψ + J.size + 20)

/-- The precision with which Gaussian variables are drawn for an additive error of `2^(-h)`. -/
@[expose] def hNoise (h hψ : ℕ) : ℕ := h + 2 * hψ + 30

/-- The probability `|α_j| / (j C_J)` of the index `j` (from 0). -/
@[expose] def indexProb (J : ℕ) (j : Fin J) : ℚ := |alpha J j| / (((j : ℕ) + 1) * cJ J)

/-- The index that is found by comparing `y'` with the partial sums of the probabilities. -/
@[expose] def indexOf (J : ℕ) (y : ℚ) : Option (Fin J) :=
  (List.finRange J).find? fun j => y < ∑ i ∈ Finset.Iic j, indexProb J i

/-- Approximations of the variables of Definition 11.2, with `ϱ²`, `ϱ'²`, `ξ/τ` in place of `ϱ`, `ϱ'`, `ξ`. -/
abbrev Apx (k J : ℕ) : Type := Vars ℚ (Fin k → ℚ) (Option (Fin J))

/-- A point, the sign for the answer `0`, the sign for the answer `1`. -/
abbrev Shot (G : Type) : Type := G × Bool × Bool

/-- The sign for the answer `χ`. -/
@[expose] def Shot.sign (s : Shot G) (χ : Bool) : Bool := bif χ then s.2.2 else s.2.1

/-- P03 Definition A.1, last sentence: the law of the value of `F`; the answer at the point `y` has the law `a y`. -/
@[expose] noncomputable def valueLaw {len : ℕ} (a : G → PMF Bool) (F : (Fin len → Bool) → Shot G) : PMF Bool :=
  (PMF.uniformOfFintype (Fin len → Bool)).bind fun ω => (a (F ω).1).map (F ω).sign

attribute [local instance] Reals.cdf

section
variable [Reals]

/-- `q √r` with additive error at most `2^(-c)`. -/
@[expose] noncomputable def rootMul (q r : ℚ) (c : ℕ) : ℚ := app _ (h := Reals.rootMul q r) c

/-- The random bits for one run of the algorithm of Lemma 1.8 (b). -/
@[expose] def bitsFor (c : ℕ) : CoinMap (Fin (5 * c) → Bool) := ⟨5 * c, id⟩

/-- The algorithm of Lemma 1.8 (b) is run on each block of random bits. -/
@[expose] noncomputable def normals {S : Interface} {r : ℕ} (c : ℕ) (ω : Fin r → Fin (5 * c) → Bool) :
    Alg S (Fin r → ℚ) :=
  .tab fun i => Draw.contFrom c (ω i)

/-- The vectors `x'` and `x''`, whose entries are given by `normal`. -/
@[expose] def Rep.pair {γ : Type} (ψ : Rep ℚ n) (normal : CoinMap γ) : CoinMap ((Fin n → γ) × (Fin ψ.W.length → γ)) :=
  (normal.pi n).prod (normal.pi ψ.W.length)

/-- The variables that `normal` gives, the numbers in `[0, 1)` and the bits, for the precision `c = h'`. -/
@[expose] def Rep.raw {γ : Type} (ψ : Rep ℚ n) (c : ℕ) (normal : CoinMap γ) : CoinMap (((((Fin 2 → γ) × ℚ) × Bool) ×
    ((Fin n → γ) × (Fin ψ.W.length → γ)) × ((Fin 2 → γ) × Bool) × Bool × ℚ) × (Fin (n - ψ.k) → ℚ)) :=
  ((((normal.pi 2).prod (.unif c)).prod .bit).prod ((ψ.pair normal).prod
    (((normal.pi 2).prod .bit).prod (CoinMap.bit.prod (.unif c))))).prod ((CoinMap.unif c).pi (n - ψ.k))

/-- The step «The random variables»; the second part is `z'`. -/
@[expose]
noncomputable def Rep.variables (B : Matrix (Fin n) (Fin n) ℚ) (ψ : Rep ℚ n) (J : ℕ) (x : ((((Fin 2 → ℚ) × ℚ) × Bool) ×
    ((Fin n → ℚ) × (Fin ψ.W.length → ℚ)) × ((Fin 2 → ℚ) × Bool) × Bool × ℚ) × (Fin (n - ψ.k) → ℚ)) :
    Apx ψ.k J × (Fin (n - ψ.k) → ℚ) :=
  let (((g, y), s₁), (x', x''), (g', s₂), s₃, y') := x.1
  ((((g 0 ^ 2 + g 1 ^ 2, y), s₁), (ψ.D B)ᵀ *ᵥ x' + ψ.Wmᵀ *ᵥ x'', (g' 0 ^ 2 + g' 1 ^ 2, s₂), s₃, indexOf J y'), x.2)

section
variable (B : Matrix (Fin n) (Fin n) ℚ) (τ2 : ℚ) (ψ : Rep ℚ n) (c₁ c₂ : ℚ) (h hψ : ℕ)

/-- `(c₁ τ²)^(1/2) Dᵀ x' + (c₂ τ²)^(1/2) Wᵀ x''` -/
@[expose] noncomputable def Rep.mix (x : (Fin n → ℚ) × (Fin ψ.W.length → ℚ)) (i : Fin ψ.k) : ℚ :=
  rootMul (((ψ.D B)ᵀ *ᵥ x.1) i) (c₁ * τ2) (h + 2) + rootMul ((ψ.Wmᵀ *ᵥ x.2) i) (c₂ * τ2) (h + 2)

/-- An approximation of this vector for vectors `x'`, `x''` with distribution `ν_1`, with additive error at most
`2^(-h)` except with probability `10^(-6)`, if `c₁, c₂ ∈ [0, 1]`. -/
@[expose]
noncomputable def Rep.noise : CoinMap (Fin ψ.k → ℚ) := (ψ.pair (.gauss (hNoise h hψ))).map (ψ.mix B τ2 c₁ c₂ h)

/-- Its computation from the bits `ω`; a standard normal vector of the text is `√(2π)` times `x'` or `x''`, so that the
factors `√(2π)` cancel. -/
@[expose] noncomputable def Rep.noiseText {S : Interface} (line : List ℕ)
    (ω : Fin (ψ.noise B τ2 c₁ c₂ h hψ).len → Bool) :
    Alg S (Fin ψ.k → ℚ) := do
  let x := (ψ.pair (bitsFor (hNoise h hψ))).run ω
  let x' ← normals _ x.1
  let x'' ← normals _ x.2
  .step line (ψ.mix B τ2 c₁ c₂ h (x', x''))

end

namespace Est

variable (e : Est n)

/-- The integer `h'`. -/
abbrev fine (p : ℕ) : ℕ := hFine p e.J e.h e.hψ

/-- The approximation of the query point, and the product of the signs other than `2χ - 1`. -/
@[expose] noncomputable def query (c : ℕ) (a : Apx e.ψ.k e.J) : (Fin e.ψ.k → ℚ) × Bool :=
  let σζ i := rootMul (sgnB a.s₁ * a.y * e.w i) (e.τ2 * a.ϱ) c
  match e.kind with
  | .inl μ =>
    let G := (e.ψ.gram e.B e.τ2)⁻¹
    (fun i => σζ i + rootMul (a.ξ i - G.bilin a.ξ μ / quad G μ * μ i) e.τ2 c +
      rootMul (sgnB a.s₂ * μ i) (a.ϱ' / quad G μ) c, a.s₁ == a.s₂)
  | .inr (g, t) =>
    match a.j with
    | none => (0, true)
    | some j => (fun i => sgnB a.s₃ * ((j : ℕ) + 1) * t i + σζ i + rootMul (a.ξ i) (vth g e.J j * e.τ2) c,
        (a.s₃ == a.s₁) == decide (0 < alpha e.J j))

/-- The grid point for the query point `q.1`, and the signs for the answers `0` and `1`. -/
@[expose] noncomputable def place (p : ℕ) (q : (Fin e.ψ.k → ℚ) × Bool) (z : Fin (n - e.ψ.k) → ℚ) : Shot (Grid p n) :=
  (roundP p (e.ψ.invT *ᵥ glue e.ψ.k q.1 z), !q.2, q.2)

/-- The value of the algorithm of Lemma A.2. -/
@[expose] noncomputable def finite (p : ℕ) : CoinMap (Shot (Grid p n)) :=
  ((e.ψ.raw (e.fine p) (.gauss (e.fine p + 2))).map (e.ψ.variables e.B e.J)).map fun a =>
    e.place p (e.query (e.fine p + 2) a.1) a.2

/-- The algorithm, on the bits `ω`. -/
@[expose]
noncomputable def finiteText {S : Interface} (p : ℕ) (ω : Fin (e.finite p).len → Bool) : Alg S (Shot (Grid p n)) := do
  let ((((ωg, y), s₁), (ωx', ωx''), (ωg', s₂), s₃, y'), z') := (e.ψ.raw (e.fine p) (bitsFor (e.fine p + 2))).run ω
  let g ← normals _ ωg
  let x' ← normals _ ωx'
  let x'' ← normals _ ωx''
  let g' ← normals _ ωg'
  let a ← .step [22, 2, 1] (e.ψ.variables e.B e.J ((((g, y), s₁), (x', x''), (g', s₂), s₃, y'), z'))
  let q ← .step [22, 2, 2] (e.query (e.fine p + 2) a.1)
  .step [22, 2, 3] (e.place p q a.2)

end Est

end

/-! ## Proof of Proposition 11.4: the expectation of a random sign -/

/-- Random bits and runs of a circuit with one output bit on points of `G`. -/
abbrev RunSig (G : Type) : Interface := Ask G fun _ => Bool

/-- One copy of `Z`; the text `F ω` computes the point and the signs. -/
@[expose] def shoot (F : (Fin len → Bool) → Alg (RunSig G) (Shot G)) : Alg (RunSig G) Bool := do
  let z ← F (← Common.toss len)
  let χ ← Common.query z.1
  return z.sign (χ.getD false)

/-- The number of copies, `O(ε₀⁻² log(2/ε₀'))`. -/
@[expose] def copies (ε ε' : ℚ) : ℕ := ⌈8 / ε ^ 2⌉₊ * ceilLog (2 / ε')

/-- One more run, if one is left. The state: the runs that are left and the ones so far, both in binary. -/
@[expose] def tally {S : Interface} (t : Alg S Bool) (s : ℕ × ℕ) : Alg S ((ℕ × ℕ) ⊕ ℕ) :=
  if s.1 = 0 then .pure (.inr s.2)
  else t.bind fun z => .step [11, 4, 1] (.inl (s.1 - 1, bif z then s.2 + 1 else s.2))

/-- The empirical mean of independent copies of `Z`. -/
@[expose] def meanRuns (F : (Fin len → Bool) → Alg (RunSig G) (Shot G)) (ε ε' : ℚ) : Alg (RunSig G) ℚ := do
  let c ← loop (tally (shoot F)) (copies ε ε', 0)
  .step [11, 4, 2] (2 * (c : ℚ) / copies ε ε' - 1)

/-- `lg T` for the power of two `T` with `16/ε₀ ≤ T < 32/ε₀`. -/
@[expose] def lgT (ε : ℚ) : ℕ := ceilLog (16 / ε)

/-- A multiple of `2^(-m-1)` within `2^(-m)` of `x`. -/
@[expose] def dyad (x : ℝ) [h : HasApp x] (m : ℕ) : ℚ := ⌊app x (m + 1) * 2 ^ (m + 1)⌋ / 2 ^ (m + 1)

section
variable [Reals]

/-- An integer `l` with `0 ≤ l - 5.2 ln(2/ε₀') ≤ 2`. -/
@[expose] noncomputable def reps (ε' : ℚ) : ℕ := ⌈app _ (h := Reals.reps (2 / ε')) 1 + 1 / 2⌉₊

/-- The precision of the phase shifts: their errors in the `l` runs add up to at most `ε₀'/2`. -/
@[expose] noncomputable def phaseBits (ε ε' : ℚ) : ℕ := ceilLog (2 * reps ε' * lgT ε ^ 2 / ε' : ℚ)

/-- `sin²(π y/T)` with additive error at most `ε₀/100`, a multiple of `2^(-lg T - 5)`. -/
@[expose] noncomputable def sinSq {l : ℕ} (y : ZMod (2 ^ l)) : ℚ := dyad _ (h := Reals.sinSq (y.val / 2 ^ l)) (l + 4)

/-- The estimate `2 ã₀ - 1` from the outcomes. -/
@[expose]
noncomputable def readMean {r l : ℕ} (y : Fin r → ZMod (2 ^ l)) : ℚ := 2 * median (List.ofFn fun i => sinSq (y i)) - 1

end

/-! ## Proposition 11.4 -/

/-- A call `(e, ε₀, ε₀')`. -/
@[expose, reducible] def meanSig (n : ℕ) : Interface := ⟨Est n × ℚ × ℚ, fun _ => ℚ⟩

/-- `h = ⌈lg (n m J / ε)⌉ + 4` -/
@[expose] def hEst (n m J : ℕ) (ε : ℚ) : ℕ := ceilLog (n * m * J / ε) + 4

/-- The integer `h₁` of P03 (Precision). -/
@[expose] def hTarget (n p m J hψ : ℕ) (ε : ℚ) : ℕ := hOne n p J (hEst n m J ε) hψ

/-- `k` calls, with the error bound `ε₀` and the error probability `ε'/k` each. -/
@[expose] def askAll {k : ℕ} (e : Fin k → Est n) (ε₀ ε' : ℚ) : Alg (meanSig n) (Fin k → ℚ) :=
  tab fun i => ask (S := meanSig n) (e i, ε₀, ε' / k)

/-- Part (a): the error bound `ε₀` of one call. -/
@[expose] def rowErr (k : ℕ) (ε : ℚ) : ℚ := ε / sqrtUp k

/-- Part (b): the error bound `ε₀` of one call. -/
@[expose] def tiltErr (m J : ℕ) (ε : ℚ) : ℚ := min 1 (6 * ε / (sqrtUp m * cJ J))

section
variable [Reals] (B : Matrix (Fin n) (Fin n) ℚ) (τ2 : ℚ) (J hψ : ℕ) (ψ : Rep ℚ n)

/-- Part (a): the estimator for `μ_i = c̃_i / ‖c̃_i‖`; `μ₀ i` are the coordinates of `c̃_i`. -/
abbrev rowQuery (w : Fin ψ.k → ℚ) (ε : ℚ) (μ₀ : Fin ψ.k → Fin ψ.k → ℚ) (i : Fin ψ.k) : Est n :=
  ⟨B, τ2, J, hEst n 1 J ε, hψ, ψ, w, .inl (μ₀ i)⟩

/-- Part (a): the vector `ǧ` for `g = ∑ y_i x_i c̃_i`, from the coefficients `a i` of `c̃_i`, the numbers `s i =
‖c̃_i‖²` and the estimates `y i`, which are divided by `π` and cut off at `±1`; `c` is the precision. -/
@[expose] noncomputable def rowRead {k : ℕ} (c : ℕ) (a : Fin k → Fin k → ℚ) (s y : Fin k → ℚ) : Fin k → ℚ :=
  ∑ i, (max (-1) (min 1 (y i / dyad _ (h := Reals.pi) c)) * dyad _ (h := Reals.root (s i)⁻¹) c) • a i

/-- Part (a): an estimate of `g_f(ζ)`, `ζ = τ 𝐰`. -/
@[expose] noncomputable def rowEst (w : Fin ψ.k → ℚ) (ε ε' : ℚ) : Alg (meanSig n) (Fin ψ.k → ℚ) := do
  let Γ ← .step [11, 4, 4] (ψ.gram B τ2)
  let (a, s) ← .step [11, 4, 5] (gsCoef Γ, gsSq Γ)
  let μ₀ ← .step [11, 4, 6] fun i => Γ *ᵥ a i
  let y ← askAll (rowQuery B τ2 J hψ ψ w ε μ₀) (rowErr ψ.k ε) ε'
  .step [11, 4, 7] (rowRead (hEst n 1 J ε + 1 + hψ) a s y)

/-- Part (b): the estimator for `ζ_i`. -/
noncomputable abbrev tiltQuery (w : Fin m → Fin ψ.k → ℚ) (g : Bool) (t : Fin ψ.k → ℚ) (ε : ℚ) (i : Fin m) : Est n :=
  ⟨B, τ2, J, hEst n m J ε, hψ, ψ, w i, .inr (g, t)⟩

/-- Part (b): the estimates are multiplied by a rational number near `C_J / 2π`. -/
@[expose] noncomputable def tiltRead (ε : ℚ) (y : Fin m → ℚ) : Fin m → ℚ :=
  fun i => y i * dyad _ (h := Reals.overTwoPi (cJ J)) (ceilLog (m / ε) + 4)

/-- Part (b): an estimate of `Y^g(t)` (`g = true`) or `Y^w(t)`. -/
@[expose] noncomputable def tiltEst (w : Fin m → Fin ψ.k → ℚ) (g : Bool) (t : Fin ψ.k → ℚ) (ε ε' : ℚ) :
    Alg (meanSig n) (Fin m → ℚ) := do
  let y ← askAll (tiltQuery B τ2 J hψ ψ w g t ε) (tiltErr m J ε) ε'
  .step [11, 4, 8] (tiltRead J ε y)

/-- The calls are answered by runs of `𝒟`. -/
@[expose] noncomputable def meanC (p : ℕ) (q : (meanSig n).Query) : Alg (RunSig (Grid p n)) ℚ :=
  meanRuns (q.1.finiteText p) q.2.1 q.2.2

end

/-! ## The choice of `ζ` -/

section
variable {k : ℕ} (A : Matrix (Fin k) (Fin k) ℚ)

/-- The elimination with the pivot `a` in the basis `v`; nothing changes if the pivot is zero. -/
@[expose] def elimStep (v : Fin k → Fin k → ℚ) (a : Fin k) : Fin k → Fin k → ℚ :=
  fun j => v j - (A.bilin (v a) (v j) / quad A (v a)) • v a

/-- A negative pivot, or a zero pivot with a nonzero entry in its row, gives a vector at which the form is negative. -/
@[expose] def negAt (v : Fin k → Fin k → ℚ) (a : Fin k) : Option (Fin k → ℚ) :=
  if quad A (v a) < 0 then some (v a) else
    ((List.finRange k).find? fun j => quad A (v a) = 0 ∧ A.bilin (v a) (v j) ≠ 0).map fun j =>
      v j - ((quad A (v j) + 1) / (2 * A.bilin (v a) (v j))) • v a

/-- Symmetric Gaussian elimination, until a vector is found at which the form is negative. -/
@[expose] def eliminate {S : Interface} : Alg S (Fin k → ℚ) := do
  let r ← forEachUntil (List.finRange k) (fun j => Pi.single j 1) fun a v =>
    .step [5, 1, 1, 3] ((negAt A v a).elim (.inl (elimStep A v a)) .inr)
  return r.getRight?.getD 0

end

variable (n) (τ2 δ : ℚ) {k : ℕ} (G : Matrix (Fin k) (Fin k) ℚ) (g : List (Fin k → ℚ))

/-- `Š - 0.81 θ² Γ⁻¹`, for `G = Γ⁻¹`. -/
@[expose] def testForm : Matrix (Fin k) (Fin k) ℚ := checkS g - (0.81 * theta n δ ^ 2) • G

variable [Reals]

/-- A rational number `s` with `0.46 ≤ s² c ≤ 0.49`. -/
@[expose] noncomputable def scaleFor (c : ℚ) : ℚ := rootMul 1 (0.475 / c) (⌈c⌉₊.size + 8)
open _root_.Classical in
/-- The choice of `ζ` in step 5: «verified», or a vector `𝐰`. -/
@[expose] noncomputable def choose {S : Interface} : Alg S (Option (Fin k → ℚ)) := do
  let A ← .step [5, 1, 1, 1] (testForm n δ G g)
  let verified ← .step [5, 1, 1, 2] (decide A.PosSemidef)
  if verified then return none else
  let x₀ ← eliminate A
  let s ← .step [5, 1, 1, 4] (scaleFor (τ2 * quad G x₀))
  let w ← .step [5, 1, 1, 5] (roundVec (hZero n τ2 δ) (s • x₀))
  return some w

end QL.P03
