/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Three.Descent

/-! TRUSTED. The algorithm Approx of paper 1 (Constructions 17.12, 17.13 and 17.15) as a text.

Products of forms, the improvement procedure and the square-root steps are given the printed inputs (Lemma D.1,
Construction 22.16); so each execution of Lemma D.1 begins with the basis of flag vectors of Lemma C.8 (a), as in the
proof of D.1. The rounds of the two stages begin with a line that records their index, (g, m) or ν. -/

public section

namespace QL

/-! ## Tables of majorized forms -/

namespace Approx

open Finset Shape

/-- The data: forms on the L_ν, saturated submodules, and the computations that call no oracle. -/
structure Kit (δ : ℕ) : Type 1 where
  /-- Triples (φ, G, s) on L_ν. -/
  Form : Shape δ → Type
  /-- Saturated submodules of U, as they are returned. -/
  Sub : Type
  /-- The rank of a saturated submodule. -/
  rank : Sub → ℕ
  /-- The index set of the shapes λ ≤ 2ν of (Square root). -/
  Ix : Shape δ → Type
  /-- The shapes λ ≤ 2ν of (Square root). -/
  lam : ∀ ν, Ix ν → Shape δ
  /-- The entry of a table that has not been filled. -/
  blank : ∀ ν, Form ν
  /-- The form (1, 1, 1) on L_0 = 𝒪, the empty product. -/
  unit : Form 0
  /-- The computation of the products on the L_{ν j} of lists of forms (Lemma D.1 (c)). -/
  prodText : ∀ {S} {J : Type} [Enumeration J] [Enc J] (ν : J → Shape δ), (J → List (Σ μ, Form μ)) →
    Alg S (∀ j, Form (ν j))
  /-- The normalization (Definition 17.5) of the product on L_ν of a list of forms. -/
  normalText : ∀ {S} ν, List (Σ μ, Form μ) → Alg S (Form ν)
  /-- The computation of the polygon p_𝒲, which is given by the points of its vertices (Lemma C.4 (c)). -/
  polygonText : ∀ {S}, List Sub → Alg S (List (ℕ × ℚ))
  /-- The number e^{Ω_sum} of Construction 17.12, part 3, for p, A, g and m. -/
  sum : List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ
  /-- A list of the shapes with at most D columns. -/
  shapes : ℕ → List (Shape δ)

namespace Kit

variable {δ : ℕ} (R : Kit δ) {D : ℕ} {ν ν' : Shape δ}

/-- The same form, on an equal shape. -/
@[expose] def cast (h : ν = ν') (c : R.Form ν) : R.Form ν' := h ▸ c

/-- The chain 𝒲, which is listed by increasing rank, with the further member Y. -/
@[expose] def adjoin (Y : R.Sub) (W : List R.Sub) : List R.Sub := W.orderedInsert (R.rank · ≤ R.rank ·) Y

/-- A table of forms on the L_ν, for shapes with at most D columns. -/
@[expose] def Tab (D : ℕ) : Type := ∀ ν : upTo δ D, R.Form ν

/-- Encodings of the data. -/
class Coded where
  form : ∀ ν, Enc (R.Form ν)
  sub : Enc R.Sub
  ix : ∀ ν, Enc (R.Ix ν)
  enum : ∀ ν, Enumeration (R.Ix ν)

attribute [instance_reducible, instance] Coded.form Coded.sub Coded.ix Coded.enum

noncomputable instance [R.Coded] {D : ℕ} : Enc (R.Tab D) := inferInstanceAs (Enc (∀ ν : upTo δ D, R.Form ν))

variable {R}

/-- The entry at ν; at the shape 0 it is the unit. -/
@[expose] def Tab.get (C : R.Tab D) (ν : Shape δ) : R.Form ν :=
  if h : ν = 0 then R.cast h.symm R.unit else if h : ν.cols ≤ D then C ⟨ν, mem_upTo.2 h⟩ else R.blank ν

/-- The table with the entry c at ν. -/
@[expose] def Tab.set (C : R.Tab D) (ν : Shape δ) (c : R.Form ν) : R.Tab D :=
  fun μ => if h : ν = μ then R.cast h c else C μ

/-- The entry at ν as a factor of a product; a factor of shape 0 is omitted. -/
@[expose] def Tab.factor (C : R.Tab D) (ν : Shape δ) : List (Σ μ, R.Form μ) := if ν = 0 then [] else [⟨ν, C.get ν⟩]

/-- Definition 17.11: the factors of 𝒞(λ) for λ = λ° + k ω_δ; the table O holds the forms of (Rank one). -/
@[expose] def Tab.factors (O C : R.Tab D) (μ : Shape δ) : List (Σ μ, R.Form μ) :=
  if μ.IsReduced then C.factor μ else C.factor μ.reduced ++ O.factor (μ.mult δ • ω δ δ)

variable (R)

/-- The square-root step: from one form on each L_λ, a form on L_ν. -/
@[expose, reducible] def rootSig : Interface := ⟨Σ ν, ∀ a : R.Ix ν, R.Form (R.lam ν a), fun q => R.Form q.1⟩

/-- The improvement procedure for (g, j): from a form on L_{m,g}, forms on the L_{ν(α)} and e^{Ω_sum}, a form on L_{m,g}
or a saturated submodule. -/
@[expose, reducible] def descSig : Interface :=
  ⟨Σ p : ℕ × ℕ, R.Form ((2 * p.2) • ω δ p.1) × (∀ α : Pset δ p.1 p.2, R.Form (nuOf p.1 (2 * p.2) α)) × ℚ,
    fun q => R.Form ((2 * q.1.2) • ω δ q.1.1) ⊕ R.Sub⟩

end Kit

end Approx

/-! ## The first stage (Construction 17.12) -/

namespace Approx

open Finset Shape Alg

variable {δ : ℕ} {R : Kit δ} {D : ℕ}

variable [R.Coded]

/-- Construction 17.12 for g and m = 2i + 2: the table with 𝒢_g(m - 1), the product of 𝒢_g(m - 2) and 𝒞(ω_g); then parts
1 to 3: the product of 𝒢_g(m - 2) and 𝒞(2 ω_g), the forms (17.4), and e^{Ω_sum}. -/
@[expose] noncomputable def ascentData (O C : R.Tab D) (p : List (ℕ × ℚ)) (A : ℚ) (g i : ℕ) (G : R.Tab D) :
    Alg R.descSig (R.Tab D × R.Form ((2 * (i + 1)) • ω δ g) ×
      (∀ a : Pset δ g (i + 1), R.Form (nuOf g (2 * (i + 1)) a)) × ℚ) := do
  let _ ← Alg.step [17, 12] (g, 2 * (i + 1))
  let c ← R.prodText (fun _ : Unit => (2 * i + 1) • ω δ g) fun _ => G.factor ((2 * i) • ω δ g) ++ O.factors C (ω δ g)
  let G ← Alg.step [17, 12, 0] (G.set _ (c ()))
  let c ← R.prodText (fun _ : Unit => (2 * (i + 1)) • ω δ g) fun _ =>
    G.factor ((2 * i) • ω δ g) ++ O.factors C (2 • ω δ g)
  let cs ← R.prodText (fun a : Pset δ g (i + 1) => nuOf g (2 * (i + 1)) a) fun a =>
    G.factor ((2 * (i + 1) - a.1.cols) • ω δ g) ++ G.factor ((2 * (i + 1) - a.1.cols) • ω δ g) ++
      O.factors C (lamMinus g a) ++ O.factors C (lamPlus g a)
  let x ← Alg.step [17, 12, 3] (R.sum p A g (2 * (i + 1)))
  return (G, c (), cs, x)

/-- Construction 17.12: the round for g and m = 2i + 2. -/
@[expose] noncomputable def ascentStep (O C : R.Tab D) (p : List (ℕ × ℚ)) (A : ℚ) (g i : ℕ) (G : R.Tab D) :
    Alg R.descSig (R.Tab D ⊕ R.Sub) := do
  let d ← ascentData O C p A g i G
  match ← ask (S := R.descSig) ⟨(g, i + 1), d.2⟩ with
  | .inl c => return .inl (d.1.set ((2 * (i + 1)) • ω δ g) c)
  | .inr Y => return .inr Y

/-- Construction 17.12: p = p_𝒲 is computed from the given chain 𝒲. The table of the 𝒢_g(i) starts as 𝒞, so that 𝒢_g(i)
= 𝒞(i ω_g) for i ≤ M; then g = 1, …, δ - 1 and m = M + 2, M + 4, …, D. -/
@[expose] noncomputable def firstStage (M : ℕ) (O C : R.Tab D) (W : List R.Sub) (A : ℚ) :
    Alg R.descSig (R.Tab D ⊕ R.Sub) := do
  let p ← R.polygonText W
  forEachUntil (List.range' 1 (δ - 1)) C fun g G =>
    forEachUntil (List.range' (M / 2) (D / 2 - M / 2)) G (ascentStep O C p A g)

end Approx

/-! ## The second stage (Construction 17.13) -/

namespace Approx

open Finset Shape Alg

variable {δ : ℕ} {R : Kit δ} {D : ℕ}

variable [R.Coded]

/-- Construction 17.13, part 1: the normalization of the product of the 𝒢_g(a_g), for ν = ∑ a_g ω_g. -/
@[expose] noncomputable def topStep (G : R.Tab D) (ν : Shape δ) (C' : R.Tab D) : Alg R.rootSig (R.Tab D) := do
  let _ ← Alg.step [17, 13, 1] ν
  return C'.set ν (← R.normalText ν ((List.range' 1 δ).flatMap fun g => G.factor (ν.mult g • ω δ g)))

/-- Construction 17.13, part 1: the shapes with a_δ = 0 and more than D/2 and at most D columns. -/
@[expose] noncomputable def topRows (G : R.Tab D) : Alg R.rootSig (R.Tab D) :=
  forEach ((R.shapes D).filter fun ν => (ν.IsReduced ∧ D < 2 * ν.cols) ∧ ν.cols ≤ D) (fun ν => R.blank ν) (topStep G)

/-- Construction 17.13, part 2: the square-root step for ν. The given form on L_λ is 𝒞'(λ) if λ° has more columns than
ν, and 𝒞(λ) otherwise. -/
@[expose] noncomputable def rootStep (O C : R.Tab D) (ν : Shape δ) (C' : R.Tab D) : Alg R.rootSig (R.Tab D) := do
  let _ ← Alg.step [17, 13, 2] ν
  let cs ← R.prodText (R.lam ν) fun a => O.factors (if ν.cols < (R.lam ν a).reduced.cols then C' else C) (R.lam ν a)
  let c ← ask (S := R.rootSig) ⟨ν, cs⟩
  return C'.set ν c

/-- Construction 17.13, part 2: the shapes with a_δ = 0 and l columns. -/
@[expose] noncomputable def rootRow (O C : R.Tab D) (l : ℕ) (C' : R.Tab D) : Alg R.rootSig (R.Tab D) :=
  forEach ((R.shapes D).filter fun ν => ν.IsReduced ∧ ν.cols = l) C' (rootStep O C)

/-- Construction 17.13: part 1, then l = D/2, D/2 - 1, …, 1. -/
@[expose] noncomputable def secondStage (O C G : R.Tab D) : Alg R.rootSig (R.Tab D) := do
  forEach (List.range' 1 (D / 2)).reverse (← topRows G) (rootRow O C)

end Approx

/-! ## The cycles (Construction 17.15, part 2) -/

namespace Approx

open Finset Shape Alg

variable {δ : ℕ} {R : Kit δ} [R.Coded] {D : ℕ}

/-- Construction 17.15, part 2: one execution of the first stage; a saturated submodule is added to 𝒲. -/
@[expose] noncomputable def stageRound (M : ℕ) (O C : R.Tab D) (A : ℚ) (W : List R.Sub) :
    Alg R.descSig (List R.Sub ⊕ List R.Sub × R.Tab D) := do
  match ← firstStage M O C W A with
  | .inl G => return .inr (W, G)
  | .inr Y => return .inl (← Alg.step [17, 15, 2, 2] (R.adjoin Y W))

/-- Construction 17.15, part 2: the test A > A_* and an outer iteration; the state is (𝒲, A, 𝒞). -/
@[expose] noncomputable def outerRound (M : ℕ) (η : ℚ) (O : R.Tab D) (s : List R.Sub × ℚ × R.Tab D) :
    Alg (R.descSig ⊞ R.rootSig) ((List R.Sub × ℚ × R.Tab D) ⊕ List R.Sub × R.Tab D) := do
  if ← Alg.step [17, 15, 2, 1] (decide (η / (4 * tau δ) < s.2.1)) then
    let r ← (loop (stageRound M O s.2.2 s.2.1) s.1).inl
    let C' ← (secondStage O s.2.2 r.2).inr
    let A ← Alg.step [17, 15, 2, 3] (max (η / (4 * tau δ)) ((1 - 1 / (4 * tau δ)) * s.2.1))
    return .inl (r.1, A, C')
  else return .inr (s.1, s.2.2)

/-- Construction 17.15, part 2. -/
@[expose] noncomputable def cycles (M : ℕ) (η : ℚ) (O C : R.Tab D) (W : List R.Sub) (A : ℚ) :
    Alg (R.descSig ⊞ R.rootSig) (List R.Sub × R.Tab D) := loop (outerRound M η O) (W, A, C)

end Approx

/-! ## Outputs -/

section

open Shape

/-- The numbers g with 0 < g < δ. -/
abbrev Inner (δ : ℕ) : Type := {g : Fin δ // 0 < g.1}

/-- Theorem 14.1: the objects that Approx returns for a lattice U of rank δ. -/
structure Approx.Output {E : Type} [Field E] {δ : ℕ} (U : LatData E (Fin δ)) where
  /-- the spans over E of the members of the chain 𝒲 -/
  𝒲 : List (Submodule E (Fin δ → E))
  /-- the exponent of the certificate -/
  m : ℕ
  /-- the forms φ_g on the L_{m,g}, in the coordinates `x_Q` -/
  φ : ∀ g : Inner δ, Matrix (SST (m • ω δ g.1)) (SST (m • ω δ g.1)) E
  /-- the integral form on U -/
  F : Matrix (Fin δ) (Fin δ) E
  /-- the number a -/
  a : ℚ

namespace Approx.Output

variable {E : Type} [Field E] {δ : ℕ} {U : LatData E (Fin δ)} (o : Output U)

/-- The members of the chain, as they are written. -/
abbrev held : List U.Sub := o.𝒲

open Classical in
/-- The span of the first nonzero member Y₁ of the chain. -/
@[expose] noncomputable def first : Submodule E (Fin δ → E) := (o.𝒲.find? (· ≠ ⊥)).getD ⊤

end Approx.Output

/-- Algorithms of the type of Approx. -/
abbrev ApproxText : Type 1 := ∀ k δ (U : LatData (EN k) (Fin δ)), ℚ → Alg SamplingAndCoins (Approx.Output U)

noncomputable instance instEncOutput {k δ : ℕ} {U : LatData (EN k) (Fin δ)} : Enc (Approx.Output U) :=
  ⟨fun o => enc (o.held, o.m, o.φ, o.F, o.a)⟩

end

/-! ## The data of the two stages -/

namespace Approx

open Shape

variable [WeylFacts] [DegreeFacts] {k δ : ℕ} (U : LatData (EN k) (Fin δ))

/-- Construction 17.13, part 1: the product on L_ν of the forms in l and the metric of L_ν, from one basis of flag
vectors, and the normalization of the product. -/
@[expose] noncomputable def normalProduct {S : Interface} (ν : Shape δ)
    (l : List (Σ μ : Shape δ, MForm (EN k) (SST μ))) :
    Alg S (MForm (EN k) (SST ν)) := do
  let F ← Weyl.flagText fun _ : Unit => ν
  let c ← Weyl.productOn F fun _ => l
  let T ← Weyl.restrictText F U.T
  (c ()).normalizationText (T ())

/-- The data of the two stages for the lattice U; sb gives the numbers e^{Ω_sum} from the vertices of p_𝒲. -/
@[expose, reducible] noncomputable def kit (sb : List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ) : Kit δ where
  Form ν := MForm (EN k) (SST ν)
  Sub := U.Sub
  rank Y := Module.finrank (EN k) Y.span
  Ix ν := rootShapes ν
  lam _ a := a.1
  blank _ := ⟨0, 0, 0⟩
  unit := ⟨1, 1, 1⟩
  prodText ν c := Weyl.productText ν c
  normalText ν l := normalProduct U ν l
  polygonText W := (Test.vertices U (W.map fun Y => U.basisOf Y.span)).bind fun P => .pure (P.map Prod.snd)
  sum := sb
  shapes := Shape.list δ

@[instance_reducible] noncomputable instance {sb} : (kit U sb).Coded where
  form ν := inferInstanceAs (Enc (MForm (EN k) (SST ν)))
  sub := inferInstanceAs (Enc U.Sub)
  ix ν := inferInstanceAs (Enc (rootShapes ν))
  enum ν := inferInstanceAs (Enumeration (rootShapes ν))

/-- Construction 17.15, part 1: 𝒲 = {0, U}. -/
noncomputable abbrev ends : List U.Sub := [U.hold ⊥, U.hold ⊤]

variable {sb : List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ}

/-- The shapes ν ≠ 0 with a_δ = 0 and at most D columns (Definition 17.11). -/
abbrev Member (δ D : ℕ) : Type := {ν : upTo δ D // ν.1.IsReduced ∧ ν.1 ≠ 0}

/-- Construction 17.15, part 1: 𝒞(ν) = (φ_ν, s T, s), where φ_ν is the restriction of ⨂_i ∧^{c_i} (b h). -/
@[expose] noncomputable def initText {S : Interface} (D b : ℕ) (s : Shape δ → ℚ) : Alg S ((kit U sb).Tab D) := do
  let F ← Weyl.flagText fun ν : Member δ D => ν.1.1
  let φ ← Weyl.restrictText F ((b : EN k) • U.T)
  let T ← Weyl.restrictText F U.T
  Alg.step [17, 15, 1, 4] fun ν =>
    if h : ν.1.IsReduced ∧ ν.1 ≠ 0 then .ofForm (φ ⟨ν, h⟩) (T ⟨ν, h⟩) (s ν) else (kit U sb).blank ν

/-- Construction 17.15, part 3. -/
@[expose] noncomputable def output {D : ℕ} (mc : ℕ) (W : List U.Sub) (C : (kit U sb).Tab D) : Output U where
  𝒲 := W
  m := mc
  φ g := (C.get (mc • ω δ g.1)).φ
  F := (C.get (ω δ 1)).φ.submatrix (fun a => (SST.oneEquiv a.pos).symm a) fun a => (SST.oneEquiv a.pos).symm a
  a := (C.get (ω δ 1)).s

end Approx

/-! ## Approx (Construction 17.15) -/

namespace Approx

open Shape Alg

variable [DegreeFacts] [WeylFacts] [FlagFacts] [SphereFacts] [Part3.Apps] [Pow2Rule]

/-- The numbers Θ and a₀ of the improvement procedure; they depend on N = 2^k, δ and η only. -/
@[expose] noncomputable def par (k δ : ℕ) (η : ℚ) : Descent.Par where
  Θ := thetaOf (2 ^ k) δ (DOf (2 ^ k) δ η)
  a₀ := RankTwo.a0 (2 ^ k)
  pow := by
    simp only [thetaOf, simNat]
    push_cast
    exact ⟨_, (zpow_natCast _ _).symm⟩
  one_le := by
    simp only [thetaOf, simNat]
    exact_mod_cast Nat.one_le_two_pow

variable {k δ : ℕ} (U : LatData (EN k) (Fin δ)) (η : ℚ)

/-- The data of the two stages for the input (U, η). -/
noncomputable abbrev kitOf : Kit δ := kit U (sumOf (2 ^ k) δ (MOf (2 ^ k) δ η) (par k δ η).Θ)

/-- An execution of the improvement procedure (Construction 22.16), with the numbers that D determines. -/
@[expose] noncomputable def descentCall (q : (kitOf U η).descSig.Query) :
    Alg (Two (EN k)) ((kitOf U η).descSig.Answer q) :=
  Descent.descentOn U (par k δ η) q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2

/-- A square-root step (Proposition 21.14): the form for α is the given form on L_λ(α). -/
@[expose] noncomputable def rootCall (q : (kitOf U η).rootSig.Query) :
    Alg SamplingAndCoins ((kitOf U η).rootSig.Answer q) :=
  Square.root U q.1 fun α => q.2 ⟨α.shape, shape_mem_rootShapes α⟩

/-- The calls of the two stages are executed. -/
@[expose] noncomputable def calls : ∀ q : ((kitOf U η).descSig ⊞ (kitOf U η).rootSig).Query,
    Alg (Two (EN k)) (((kitOf U η).descSig ⊞ (kitOf U η).rootSig).Answer q)
  | .inl q => tick.bind fun _ => descentCall U η q
  | .inr q => tick.bind fun _ => (rootCall U η q).inl

/-- Construction 17.15, part 1: the majorized form of (Rank one) for one number l. -/
@[expose] noncomputable def oneStep {D : ℕ} (l : ℕ) (O : (kitOf U η).Tab D) :
    Alg SamplingAndCoins ((kitOf U η).Tab D) := do
  let L ← Weyl.latText (fun _ : Unit => l • ω δ δ) U
  let c ← (L ()).rankOne
  return O.set (l • ω δ δ) c

/-- Construction 17.15, part 1: the majorized forms of (Rank one) for 1 ≤ l ≤ D. -/
@[expose] noncomputable def ones (D : ℕ) : Alg SamplingAndCoins ((kitOf U η).Tab D) :=
  forEach (List.range' 1 D) (fun ν => (kitOf U η).blank ν) (oneStep U η)

/-- Construction 17.15, part 1: the number exp(-2N deg U), from the given pseudo-basis (Lemma C.4 (c)), and A₀. -/
@[expose] noncomputable def slackText {S : Interface} (b : ℕ) : Alg S (ℚ × ℚ) := do
  let r ← Alg.step [103, 4, 3, 8] (normDet U.T U.ideal fun i => Pi.single i 1)
  return (r, ← Alg.step [17, 15, 1, 2] (slackOf (2 ^ k) δ b r))

/-- Construction 17.15: the algorithm Approx. For `δ ≥ 2` and `0 < η ≤ 1` its calls and outputs are those of executions
of `P01.approx` of `PaperDetails` (`P01.approx_refines`). -/
@[expose] noncomputable def approx : Alg (Two (EN k)) (Output U) := do
  let D := DOf (2 ^ k) δ η
  let n ← Alg.step [17, 15, 0] (mcOf (2 ^ k) δ η, MOf (2 ^ k) δ η, D, par k δ η)
  let b ← Test.scale U U.T
  let a ← slackText U b
  let O ← (ones U η D).inl
  let C ← initText U D b (scaleOf (2 ^ k) a.1 a.2)
  let r ← (cycles n.2.1 η O C (ends U) a.2).subst (calls U η)
  Alg.step [17, 15, 3] (output U n.1 r.1 r.2)

end Approx

end QL
