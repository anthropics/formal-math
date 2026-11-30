/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Apply.Eight

/-! TRUSTED; no machine here. Section 40 of paper 1: Lemma 40.2 and the algorithms of Theorems 40.3 and 31.5. Here
`Λ ⊆ ι → ℚ` and `Λ' ⊆ ι' → ℚ`; their orthogonal sum lies in `ι ⊕ ι' → ℚ`. -/

public section

namespace QL.Exchange

open Matrix QL.Pair QL.Eight Alg
open scoped Pointwise

/-- The index `[A : A ∩ B]`; it is `0` if infinite. -/
scoped notation "[" A " ∶ " B "]" => AddSubgroup.relIndex (Submodule.toAddSubgroup B) (Submodule.toAddSubgroup A)

/-! ## Definition 40.1 and Lemma 40.2 -/

section
variable {ι ι' : Type}

/-- `A ⊕ A'` -/
@[expose] def osum (A : Submodule ℤ (ι → ℚ)) (A' : Submodule ℤ (ι' → ℚ)) : Submodule ℤ (ι ⊕ ι' → ℚ) where
  carrier := {y | y ∘ .inl ∈ A ∧ y ∘ .inr ∈ A'}
  zero_mem' := ⟨A.zero_mem, A'.zero_mem⟩
  add_mem' ha hb := ⟨A.add_mem ha.1 hb.1, A'.add_mem ha.2 hb.2⟩
  smul_mem' c _ ha := ⟨A.smul_mem c ha.1, A'.smul_mem c ha.2⟩

/-- `X ⊕ X'` -/
abbrev diag (X : Matrix ι ι ℚ) (X' : Matrix ι' ι' ℚ) : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ := fromBlocks X 0 0 X'

/-- `(x, x') ↦ (ψ x', φ x)` -/
abbrev cross (φ : Matrix ι' ι ℚ) (ψ : Matrix ι ι' ℚ) : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ := fromBlocks 0 ψ φ 0

/-- `A / B` -/
abbrev Layer (A B : Submodule ℤ (ι → ℚ)) : Type := A ⧸ B.submoduleOf A

/-- `{(x, x') ∈ A ⊕ A' : θ (x + B) = x' + B'}` -/
@[expose] def link {A B : Submodule ℤ (ι → ℚ)} {A' B' : Submodule ℤ (ι' → ℚ)} (θ : Layer A B ≃+ Layer A' B') :
    Submodule ℤ (ι ⊕ ι' → ℚ) where
  carrier := {y | ∃ (h : y ∘ .inl ∈ A) (h' : y ∘ .inr ∈ A'),
    θ (Submodule.Quotient.mk ⟨_, h⟩) = Submodule.Quotient.mk ⟨_, h'⟩}
  zero_mem' := ⟨A.zero_mem, A'.zero_mem, map_zero θ⟩
  add_mem' := fun ⟨h₁, h₁', e₁⟩ ⟨h₂, h₂', e₂⟩ => ⟨A.add_mem h₁ h₂, A'.add_mem h₁' h₂',
    (map_add θ _ _).trans (congrArg₂ (· + ·) e₁ e₂)⟩
  smul_mem' c _ := fun ⟨h, h', e⟩ => ⟨A.smul_mem c h, A'.smul_mem c h', (map_zsmul θ c _).trans (congrArg (c • ·) e)⟩

/-- The members `V_0, V_1, …` of a list. -/
@[expose] def nth (l : List (Submodule ℤ (ι → ℚ))) (i : ℕ) : Submodule ℤ (ι → ℚ) := l.getD i ⊥

/-- `g` induces `θ : A / B → A' / B'`. -/
@[expose] def Induces [Fintype ι] (g : Matrix ι' ι ℚ) {A B : Submodule ℤ (ι → ℚ)} {A' B' : Submodule ℤ (ι' → ℚ)}
    (θ : Layer A B ≃+ Layer A' B') : Prop :=
  ∀ x : A, ∃ h : g *ᵥ x ∈ A', θ (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨_, h⟩

/-- `F_(2i+1)` for two complete flags: `θ(x + V_(i+1)) = x' + V'_(i+1)` says that both classes or none are zero. -/
@[expose]
def flagLink (l : List (Submodule ℤ (ι → ℚ))) (l' : List (Submodule ℤ (ι' → ℚ))) (i : ℕ) : Submodule ℤ (ι ⊕ ι' → ℚ) :=
  .span ℤ {y ∈ osum (nth l i) (nth l' i) | y ∘ .inl ∈ nth l (i + 1) ↔ y ∘ .inr ∈ nth l' (i + 1)}

variable [Fintype ι] [Fintype ι']

/-- `Λ = V_0 ⊃ V_1 ⊃ … ⊃ V_s = π Λ` -/
structure IsSeq (Λ : Submodule ℤ (ι → ℚ)) (π : Matrix ι ι ℚ) (s : ℕ) (V : ℕ → Submodule ℤ (ι → ℚ)) : Prop where
  zero : V 0 = Λ
  lt : ∀ i < s, V (i + 1) < V i
  last : V s = act π Λ

/-- `u = dim Λ / π Λ` -/
@[expose] noncomputable def corank (Λ : Submodule ℤ (ι → ℚ)) (π : Matrix ι ι ℚ) : ℕ :=
  dimTwo Λ (act π Λ)

/-- Definition 40.1: a complete flag of `Λ / π Λ`, as the list `V_0, …, V_u`. For a `π`-lattice the last condition
follows from the others (`IsSeq.index_eq_two`). -/
structure IsFlag (Λ : Submodule ℤ (ι → ℚ)) (π : Matrix ι ι ℚ) (l : List (Submodule ℤ (ι → ℚ))) : Prop where
  length : l.length = corank Λ π + 1
  seq : IsSeq Λ π (corank Λ π) (nth l)
  index : ∀ i < corank Λ π, [nth l i ∶ nth l (i + 1)] = 2

/-- Definition 40.1: `Isom_π(Λ, Λ')` -/
@[expose] def IsomPi (S : Matrix ι ι ℚ) (Λ : Submodule ℤ (ι → ℚ)) (π : Matrix ι ι ℚ) (S' : Matrix ι' ι' ℚ)
    (Λ' : Submodule ℤ (ι' → ℚ)) (π' : Matrix ι' ι' ℚ) : Set (Matrix ι' ι ℚ) :=
  {φ | IsIsometry S Λ S' Λ' φ ∧ φ * π = π' * φ}

/-- `h` interchanges `Λ` and `Λ'`. -/
@[expose] def Swaps (Λ : Submodule ℤ (ι → ℚ)) (Λ' : Submodule ℤ (ι' → ℚ)) (h : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ) : Prop :=
  act h (osum Λ ⊥) = osum ⊥ Λ' ∧ act h (osum ⊥ Λ') = osum Λ ⊥

/-- `h` maps `Λ` onto itself. -/
@[expose] def Keeps (Λ : Submodule ℤ (ι → ℚ)) (h : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ) : Prop := act h (osum Λ ⊥) = osum Λ ⊥

/-- `𝔭_a = {X ∈ 𝔯 : X F_i ⊆ F_(i+a) for all i}` -/
@[expose]
def shift (r : Submodule ℤ (Matrix ι ι ℚ)) (F : ℕ → Submodule ℤ (ι → ℚ)) (a : ℕ) : Submodule ℤ (Matrix ι ι ℚ) :=
  r ⊓ ⨅ i, nn (F i) (F (i + a))

/-- `𝔮_j = 𝔭_(2^j) + 2 𝔯` -/
@[expose]
def chain (r : Submodule ℤ (Matrix ι ι ℚ)) (F : ℕ → Submodule ℤ (ι → ℚ)) (j : ℕ) : Submodule ℤ (Matrix ι ι ℚ) :=
  shift r F (2 ^ j) ⊔ (2 : ℤ) • r

variable [DecidableEq ι] [DecidableEq ι']

/-- Definition 40.1: a `π`-lattice. -/
structure IsPi (S : Matrix ι ι ℚ) (Λ : Submodule ℤ (ι → ℚ)) (π : Matrix ι ι ℚ) (e : ℕ) : Prop where
  posDef : S.PosDef
  lat : Λ.IsLattice ℚ
  integral : Λ ≤ sharp S Λ
  endo : π ∈ nn Λ Λ
  one_le : 1 ≤ e
  two_le : (2 : ℤ) • Λ ≤ act π Λ
  pow_le : act (π ^ e) Λ ≤ (2 : ℤ) • Λ

section
variable (S π : Matrix ι ι ℚ) (S' π' : Matrix ι' ι' ℚ) (Λ : Submodule ℤ (ι → ℚ)) (Λ' : Submodule ℤ (ι' → ℚ))

/-- The `φ ∈ Isom_π(Λ, Λ')` with `φ V_i = V'_i` for all `i`. -/
@[expose] def flagIsoms (l : List (Submodule ℤ (ι → ℚ))) (l' : List (Submodule ℤ (ι' → ℚ))) : Set (Matrix ι' ι ℚ) :=
  {φ ∈ IsomPi S Λ π S' Λ' π' | l.map (act φ) = l'}

/-- The `φ ∈ Isom_π(Λ, Λ')` that induce `θ`. -/
@[expose] def residueIsoms (θ : Layer Λ (act π Λ) ≃+ Layer Λ' (act π' Λ')) : Set (Matrix ι' ι ℚ) :=
  {φ ∈ IsomPi S Λ π S' Λ' π' | Induces φ θ}

end

/-- The group `P` of Theorem 40.3 (a): the invertible maps in `flagIsoms` for `Λ' = Λ` and the same flag. -/
@[expose]
def FlagGroup (S : Matrix ι ι ℚ) (Λ : Submodule ℤ (ι → ℚ)) (π : Matrix ι ι ℚ) (l : List (Submodule ℤ (ι → ℚ))) :
    Set (GL ι ℚ) := {α | α.1 ∈ IsomPi S Λ π S Λ π ∧ ∀ V ∈ l, act α.1 V = V}

/-- The group `P₁` of Theorem 40.3 (c): the invertible maps in `residueIsoms` for `Λ' = Λ` and the identity. -/
@[expose] def ResidueGroup (S : Matrix ι ι ℚ) (Λ : Submodule ℤ (ι → ℚ)) (π : Matrix ι ι ℚ) : Set (GL ι ℚ) :=
  {α | α.1 ∈ residueIsoms S π S π Λ Λ (.refl _)}

/-- `Ω = ({π_L}, {p, p'})`, as a list of lists. -/
@[expose] def omegaList {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] (π : Matrix ι ι ℚ) (π' : Matrix ι' ι' ℚ) :
    List (List (Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ)) := [[diag π π'], [diag 1 0, diag 0 1]]

/-- The endomorphism structure `Ω`. -/
@[expose] def omega (π : Matrix ι ι ℚ) (π' : Matrix ι' ι' ℚ) : EndStr (ι ⊕ ι') := endStr (omegaList π π')

/-- `𝔯 = (End L)_Ω` for `L = Λ ⊥ Λ'`. -/
@[expose] def ring (Λ : Submodule ℤ (ι → ℚ)) (π : Matrix ι ι ℚ) (Λ' : Submodule ℤ (ι' → ℚ)) (π' : Matrix ι' ι' ℚ) :
    Submodule ℤ (Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ) := rr (osum Λ Λ') (osum Λ Λ') (omega π π')

/-- `F_(2i) = V_i ⊕ V'_i` and `F_(2i+1) = G_i` for `i < s`, and `F_(i+2s) = π_L F_i`. -/
@[expose]
def filt (π : Matrix ι ι ℚ) (π' : Matrix ι' ι' ℚ) (s : ℕ) (V : ℕ → Submodule ℤ (ι → ℚ)) (V' : ℕ → Submodule ℤ (ι' → ℚ))
    (G : ℕ → Submodule ℤ (ι ⊕ ι' → ℚ)) (n : ℕ) : Submodule ℤ (ι ⊕ ι' → ℚ) :=
  act (diag π π' ^ (n / (2 * s))) (if n % 2 = 0 then osum (V (n % (2 * s) / 2)) (V' (n % (2 * s) / 2))
    else G (n % (2 * s) / 2))

/-- `F_1` for the isomorphism `θ` that `T` induces. -/
@[expose]
def residueLink (Λ : Submodule ℤ (ι → ℚ)) (Λ' : Submodule ℤ (ι' → ℚ)) (π' : Matrix ι' ι' ℚ) (T : Matrix ι' ι ℚ) :
    Submodule ℤ (ι ⊕ ι' → ℚ) :=
  osum Λ Λ' ⊓ (act π' Λ').comap ((fromCols T (-1)).mulVecLin.restrictScalars ℤ)

open Classical in
/-- Step 1: `φ` or "none", and the components `α`, for a member `g₁` of `l` that interchanges `Λ` and `Λ'`, if any. -/
@[expose] noncomputable def components (Λ : Submodule ℤ (ι → ℚ)) (l : List (Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ)) :
    Option (Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ) → Option (Matrix ι' ι ℚ) × List (Matrix ι ι ℚ)
  | none => (none, l.map toBlocks₁₁)
  | some g₁ => (some g₁.toBlocks₂₁,
      (l.flatMap fun g => if Keeps Λ g then [g, g₁ * g * g₁⁻¹] else [g * g₁⁻¹, g₁ * g]).map toBlocks₁₁)

variable (π : Matrix ι ι ℚ) (Λ : Submodule ℤ (ι → ℚ)) in
/-- `V_0 = Λ`, `V_1 = π Λ` -/
@[expose] def short (i : ℕ) : Submodule ℤ (ι → ℚ) := if i = 0 then Λ else act π Λ

end

/-! ## Theorem 40.3 -/

/-- The number `2^(u(u+1)/2)`. -/
@[expose] def flagBound (u : ℕ) : ℕ := 2 ^ (u * (u + 1) / 2)

/-- The number `∏_(i ≤ u) (2^i - 1)`. -/
@[expose] def flagCount (u : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 u, (2 ^ i - 1)

/-- A method that lists the complete flags of `Λ / π Λ`, each one once. -/
class Numbering where
  /-- the flag with a given number -/
  flag : ∀ {m : ℕ}, Submodule ℤ (Fin m → ℚ) → Matrix (Fin m) (Fin m) ℚ → ℕ → List (Submodule ℤ (Fin m → ℚ))
  bijOn : ∀ {m : ℕ} {S Λ π e}, 1 ≤ m → IsPi (ι := Fin m) S Λ π e →
    Set.BijOn (flag Λ π) (Set.Iio (flagCount (corank Λ π))) {l | IsFlag Λ π l}

/-- Two `π`-lattices of rank `m`, a complete flag of `Λ / π Λ`, and `ε`. -/
structure PiQuery where
  m : ℕ
  S : Matrix (Fin m) (Fin m) ℚ
  Λ : Submodule ℤ (Fin m → ℚ)
  π : Matrix (Fin m) (Fin m) ℚ
  S' : Matrix (Fin m) (Fin m) ℚ
  Λ' : Submodule ℤ (Fin m → ℚ)
  π' : Matrix (Fin m) (Fin m) ℚ
  e : ℕ
  flag : List (Submodule ℤ (Fin m → ℚ))
  ε : ℚ

/-- In addition a complete flag of `Λ' / π' Λ'`. -/
structure FlagQuery extends PiQuery where
  flag' : List (Submodule ℤ (Fin m → ℚ))

/-- In addition an isomorphism `θ`, given by a matrix that induces it. -/
structure ResidueQuery extends PiQuery where
  T : Matrix (Fin m) (Fin m) ℚ

/-- `φ` or "none", and a list of `α`. -/
abbrev One (m : ℕ) : Type := Option (Matrix (Fin m) (Fin m) ℚ) × List (Matrix (Fin m) (Fin m) ℚ)

/-- A list of `φ` and a list of `α`. -/
abbrev All (m : ℕ) : Type := List (Matrix (Fin m) (Fin m) ℚ) × List (Matrix (Fin m) (Fin m) ℚ)

/-- The oracles for parts (a) and (c). -/
@[expose, reducible] def flagSig : Interface := ⟨FlagQuery, fun q => One q.m⟩
@[expose, inherit_doc flagSig, reducible] def residueSig : Interface := ⟨ResidueQuery, fun q => One q.m⟩

/-- The data of Lemma 40.2: the sequences `V_i`, `V'_i` of length `s` and the odd terms `G_i = F_(2i+1)`. -/
structure Ladder (m : ℕ) where
  s : ℕ
  (V V' : ℕ → Submodule ℤ (Fin m → ℚ))
  G : ℕ → Submodule ℤ (Fin m ⊕ Fin m → ℚ)

namespace PiQuery

variable (q : PiQuery)

/-- The Gram matrix of `L = Λ ⊥ Λ'`. -/
abbrev gram : Matrix (Fin q.m ⊕ Fin q.m) (Fin q.m ⊕ Fin q.m) ℚ := diag q.S q.S'

/-- A lattice in the space of `Λ ⊥ Λ'`. -/
abbrev Lat : Type := Submodule ℤ (Fin q.m ⊕ Fin q.m → ℚ)

/-- `L = Λ ⊥ Λ'` -/
abbrev sum : q.Lat := osum q.Λ q.Λ'

/-- `u` -/
noncomputable abbrev u : ℕ := corank q.Λ q.π

/-- A group of endomorphisms of `L`. -/
abbrev Group : Type := Submodule ℤ (Matrix (Fin q.m ⊕ Fin q.m) (Fin q.m ⊕ Fin q.m) ℚ)

/-- The ring of the endomorphisms of `Λ ⊥ Λ'` that commute with `π ⊕ π'` (`mem_ring`). -/
abbrev ring : q.Group := Exchange.ring q.Λ q.π q.Λ' q.π'

/-- The same ring, from `L`. -/
abbrev ringOf (L : q.Lat) : q.Group := rr L L (omega q.π q.π')

/-- `D` -/
noncomputable abbrev D : ℕ := Module.finrank ℤ q.ring

/-- `W` -/
@[expose] noncomputable def W : ℝ :=
  (q.D : ℝ) ^ (2 * Real.logb 2 q.m) * ∏ j ∈ Finset.range (Nat.clog 2 (2 * q.u * q.e)), (min q.D (2 ^ (j + 2) * q.u) : ℕ)

/-- The name of the type of coordinates of `Λ ⊥ Λ'`. -/
abbrev ix : Ix := .sum (.fin q.m) (.fin q.m)

/-- An output of the algorithm of Proposition 39.3 for `N = L`. -/
abbrev Hull : Type := HullOut (Fin q.m ⊕ Fin q.m)

/-- A list of groups of endomorphisms of `L`. -/
abbrev Chain : Type := List q.Group

/-- The call to the algorithm of Proposition 39.3, for `N = L`. -/
abbrev hullCall (L : q.Lat) : HullQuery := ⟨q.ix, q.gram, L, L, q.ε / 2⟩

/-- Parts (a) and (b): two complete flags. -/
@[expose, reducible] noncomputable def flagLadder (l' : List (Submodule ℤ (Fin q.m → ℚ))) : Ladder q.m :=
  ⟨q.u, nth q.flag, nth l', flagLink q.flag l'⟩

/-- Part (c): `Λ ⊇ πΛ`, `Λ' ⊇ π'Λ'` and the isomorphism that `T` induces. -/
@[expose, reducible] def residueLadder (T : Matrix (Fin q.m) (Fin q.m) ℚ) : Ladder q.m :=
  ⟨1, short q.π q.Λ, short q.π' q.Λ', fun _ => residueLink q.Λ q.Λ' q.π' T⟩

/-- `F_0, …, F_(2s-1)` -/
abbrev period (d : Ladder q.m) : List q.Lat :=
  (List.range (2 * d.s)).map (filt q.π q.π' d.s d.V d.V' d.G)

/-- The chain `𝔮_0, …, 𝔮_(j₀)`, from the ring `r` and the list `F` of `F_0, …, F_(2s-1)`: here `j₀ = ⌈lg (2 s e)⌉`
and `F_(i+2s) = π_L F_i`. -/
abbrev chainFrom (r : q.Group) (F : List q.Lat) : q.Chain :=
  (List.range (Nat.clog 2 (F.length * q.e) + 1)).map
    (chain r fun n => act (diag q.π q.π' ^ (n / F.length)) (nth F (n % F.length)))

/-- The call to the algorithm of Theorem 39.6, after that of Proposition 39.3 has returned `x`. -/
abbrev anyCall (L : q.Lat) (c : q.Chain) (x : q.Hull) (ε : ℚ) : AnyQuery :=
  ⟨q.ix, q.gram, L, omegaList q.π q.π', c, x.1, x.2.2, ε⟩

/-- The list of elements of `G`, after the algorithm of Proposition 39.3 has returned `o`; empty for "failure". -/
@[expose] def elements (L : q.Lat) (c : q.Chain) (o : Option q.Hull) (ε : ℚ) :
    Alg anySig (List (Matrix (Fin q.m ⊕ Fin q.m) (Fin q.m ⊕ Fin q.m) ℚ)) :=
  o.elim (.pure []) fun x => ask (S := anySig) (q.anyCall L c x ε)

open Classical in
/-- The rest of Step 1. -/
@[expose] noncomputable def stage (L : q.Lat) (c : q.Chain) (o : Option q.Hull) (ε : ℚ) : Alg anySig (One q.m) := do
  let g ← q.elements L c o ε
  let g₁ ← .step [40, 3, 1, 4] (g.find? (Swaps q.Λ q.Λ' ·))
  .step [40, 3, 1, 5] (components q.Λ g g₁)

/-- Step 1. -/
@[expose] noncomputable def single (d : Ladder q.m) : Alg Gen (One q.m) := do
  let L ← .step [40, 3, 1, 0] q.sum
  let r ← .step [40, 3, 1, 1] (q.ringOf L)
  let F ← .step [40, 3, 1, 2] (q.period d)
  let c ← .step [40, 3, 1, 3] (q.chainFrom r F)
  let o ← (ask (S := hullSig) (q.hullCall L)).inl
  (q.stage L c o (q.ε / 2)).inr

/-- The number of executions in Step 4: one for each complete flag, none if the first algorithm returns "failure". -/
@[expose] noncomputable def count (o : Option q.Hull) : ℕ := if o.isSome then flagCount q.u else 0

/-- Step 4: what does not depend on the flag. -/
@[expose] noncomputable def common : Alg hullSig ((q.Lat × q.Group) × Option q.Hull) := do
  let L ← .step [40, 3, 1, 0] q.sum
  let r ← .step [40, 3, 1, 1] (q.ringOf L)
  let o ← ask (S := hullSig) (q.hullCall L)
  return ((L, r), o)

variable [Numbering]

/-- Step 4 for the complete flag with the number `n`; `p` holds `L` and the ring. -/
@[expose] noncomputable def round (p : q.Lat × q.Group) (o : Option q.Hull) (n : ℕ) : Alg anySig (One q.m) := do
  let l' ← .step [40, 3, 4, 2] (Numbering.flag q.Λ' q.π' n)
  let F ← .step [40, 3, 1, 2] (q.period (q.flagLadder l'))
  let c ← .step [40, 3, 1, 3] (q.chainFrom p.2 F)
  q.stage p.1 c o (q.ε / (2 * flagBound q.u))

/-- Step 4: the results for all complete flags. -/
@[expose] noncomputable def rounds : Alg Gen (List (One q.m)) := do
  let p ← q.common.inl
  (collect (q.count p.2) (q.round p.1 p.2)).inr

end PiQuery

/-- The isometries `φ` and the elements of `P` that are obtained. -/
@[expose] def gather {m : ℕ} (r : List (One m)) : All m := (r.filterMap (·.1), r.flatMap (·.2))

/-- Both lists are written as one, in which the `α` are marked as left and the `φ` as right. -/
@[expose] def unmark {m : ℕ} (l : List (Matrix (Fin m) (Fin m) ℚ ⊕ Matrix (Fin m) (Fin m) ℚ)) : All m :=
  (l.filterMap Sum.getRight?, l.filterMap Sum.getLeft?)

/-- The algorithm of Theorem 40.3 (a). -/
@[expose] noncomputable def reduction (q : FlagQuery) : Alg Gen (One q.m) := q.single (q.flagLadder q.flag')

/-- The algorithm of Theorem 40.3 (c). -/
@[expose] noncomputable def residue (q : ResidueQuery) : Alg Gen (One q.m) := q.single (q.residueLadder q.T)

variable [Numbering]

/-- The algorithm of Theorem 40.3 (b). -/
@[expose] noncomputable def isometries (q : PiQuery) : Alg Gen (All q.m) := gather <$> q.rounds

/-! ## Theorem 31.5 -/

/-- The input of Theorem 31.5: the Gram matrices, the matrices of `ζ`, and `ε`. -/
structure OrdersQuery where
  m : ℕ
  G : Matrix (Fin m) (Fin m) ℤ
  G' : Matrix (Fin m) (Fin m) ℤ
  Z : Matrix (Fin m) (Fin m) ℤ
  Z' : Matrix (Fin m) (Fin m) ℤ
  ε : ℚ

instance encOrdersQuery : Enc OrdersQuery := ⟨fun q => enc (UnaryNumber.mk q.m, q.G, q.G', q.Z, q.Z', q.ε)⟩

namespace OrdersQuery

variable (q : OrdersQuery)

/-- The number `e`, computed from the matrix of `ζ`. -/
@[expose] def e : ℕ := 2 ^ ((List.range q.m.size).find? fun a => q.Z ^ 2 ^ a = -1).getD 0

/-- The input of Theorem 40.3 for `π = 1 - ζ`, the number `e` and the flag `l`. -/
abbrev call (e : ℕ) (l : List (Submodule ℤ (Fin q.m → ℚ))) : PiQuery :=
  ⟨q.m, ratM q.G, integerVectors _, 1 - ratM q.Z, ratM q.G', integerVectors _, 1 - ratM q.Z', e, l, q.ε⟩

/-- A complete flag of `Λ / π Λ`. -/
@[expose] noncomputable def flag : List (Submodule ℤ (Fin q.m → ℚ)) :=
  Numbering.flag (integerVectors _) (1 - ratM q.Z) 0

end OrdersQuery

/-- The algorithm of Theorem 31.5. -/
@[expose] noncomputable def orders (q : OrdersQuery) : Alg Gen (All q.m) := do
  let e ← .step [31, 5, 1] q.e
  let l ← .step [31, 5, 2] q.flag
  isometries (q.call e l)

end QL.Exchange
