/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Part1.Written.Adjoined
public import QL.P01.Part1.Written.Basic
public import QLStatement.P01.Lemmas.SignGroup
import QL.P01.Part1.Written.PrepState
import QL.P01.LongCircuits.SieveStages
import QL.Quantum.Listing.Written.Counted
import QL.P01.Stab.GivenPair
import QL.Quantum.Staged.Written.Applied
import QL.P01.LongCircuits.Bridge
import QL.Data.Sizes.Rules
import QL.Quantum.Listing.Trusted.Given
import QL.Quantum.Staged.Long.CTrial
import QL.Quantum.Stages.Rules.Forms

/-! # The circuits of Corollary 4.6 and Theorem 4.11 are written out, for circuits `Prep` that are given as data

The labeled theorems are applied to the family of all parameters; so the polynomial in `Q` is the same for all. -/

namespace QL

open Crypto Staged IntLat

/-! ## The action on the register -/

/-- Only some basis states occur at the beginning, and those that they reach at the end. -/
theorem QStg.settledOn [Extra] {Q : QCtx} {A B : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc (B j)]
    {P : ∀ j, A j → Prop} {P' : ∀ j, B j → Prop} {E : ∀ j, Staged (A j) (B j)} (h : QStg Q False ⊤ ⊤ E)
    (reach : ∀ j a b, P j a → (E j).mat b a ≠ 0 → P' j b) : QStg Q False P P' fun j => .settled (E j) := by
  refine ⟨h.ok, h.src.mono fun _ _ _ => trivial, h.tgt.mono fun _ _ _ => trivial,
    h.built.imp (fun _ => id) fun _ _ _ _ h _ _ ψ τ inj => .settled id (h _ _ ψ τ inj) (fun a => ?_) (fun b => ?_)
      fun x a b ne => ?_⟩
  · by_cases occurs : P _ a.2 <;> simp [Seats.places, Taped.seats, Contents.when, occurs]
  · by_cases occurs : P' _ b.2 <;> simp [Seats.places, Taped.seats, Contents.when, occurs]
  · simpa [Seats.places, Taped.seats, Contents.isSome_when] using fun occurs => reach _ a b occurs ne

namespace Sieve

open F2

section
variable {𝔤 : Type} [Gates 𝔤] [Gates.Matrices 𝔤]

namespace Circuits

section
variable {n : ℕ} {Γ : Type} {D : Circuits n 𝔤} {x : Fin D.a → Bool} {code : Γ → Fin n → Bool}

theorem count_onRegister (g : Γ) : (D.onRegister x code g).count 0 = 0 :=
  (count_through ..).trans (count_action g 0)

theorem Source.is [Group Γ] {U H ε₁} (h : D.Source x code U H ε₁) : (D.onRegister x code).Is id U :=
  fun g => by
  ext y y'
  rw [onRegister, mat_through]
  exact (h.acts g y _ y').trans (ite_eq_left rfl)

end

/-- The ancillas are returned, since the other basis states have amplitude zero. -/
theorem qstg_onRegister [Extra] [Gates.Lawful 𝔤] [Enc 𝔤] {Q : QCtx} {n : Q.par.ι → ℕ}
    {D : ∀ i, Circuits (n i) 𝔤} {x : ∀ j, Fin (D (Q.π j)).a → Bool} (hQ : Q.Ok)
    (hD : Poly Q.par D) (wf : ∀ i, (D i).WF) (hx : Poly Q.all x)
    {Γ : Q.all.ι → Type} [∀ j, Enc (Γ j)] [∀ j, Group (Γ j)] {code : ∀ j, Γ j → Fin (n (Q.π j)) → Bool} (hΓ : Q.Reg Γ)
    (hc : Poly (Q.on Γ) fun p => code p.1 p.2.1) (source : ∀ j, ∃ U H ε₁, (D (Q.π j)).Source (x j) (code j) U H ε₁)
    {good : 𝔤 → Prop} (native : Gates.Native good) (uses : ∀ i, ∀ p ∈ (D i).actGates, good p.gate) :
    QStg (Q.reg Γ) False ⊤ ⊤ fun p => (D (Q.π p.1)).onRegister (x p.1) (code p.1) p.2.1 := by
  have gates := (actingOn (rev := False) hQ hD wf hx hΓ hc native uses).stg
  have returned := gates.settledOn (P := fun _ y => y.2 = fun _ => false) (P' := fun _ y => y.2 = fun _ => false)
    fun p ⟨y, _⟩ ⟨y', z⟩ clear ne => by_contra fun used => ne <| by
      obtain ⟨U, H, ε₁, h⟩ := source p.1
      obtain rfl := clear
      exact (h.acts p.2.1 y' z y).trans (ite_eq_right used)
  have second : Poly (Q.reg Γ).all fun p => (D (Q.π p.1)).actCircuit := (hQ.poly (PolyT.tl hD)).weaken
  have register : (Q.reg Γ).Reg fun p => Fin (D (Q.π p.1)).m → Bool := .pi (.fin second.circuit_o) .bool
  exact .through (.map gates.ok (.of_small register) returned.src (fun _ => Prod.fst)
    (Poly.var.mk second.circuit_clear.snd.weaken) Poly.var.fst (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    fun _ _ y clear => ⟨y.1, trivial, fun _ => ⟨congrArg Prod.fst, fun e => Prod.ext e clear.symm⟩⟩) returned

end Circuits

end

theorem poly_bits {Γ : Ctx} {r k : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}
    {x : ∀ i, Gamma (G i) (k i)} (hr : PolyU Γ r) (hk : PolyU Γ k) (hx : Poly Γ x) : Poly Γ fun i => (x i).bits := by
  have entries : Poly Γ fun i => (x i).mat := hx.of_enc fun _ => rfl
  have index : Poly (Γ.all fun i => Fin (r i * r i * k i)) fun p => p.2.1 := .var
  have entry := hk.toPoly.weaken.fin_divNat index
  exact .lam (.fin ((hr.un_mul hr).un_mul hk)) (((entries.weaken.app (hr.toPoly.weaken.fin_divNat entry)).app
    (hr.toPoly.weaken.fin_modNat entry)).zmod_val.nat_testBit (hk.toPoly.weaken.fin_modNat index).fin_val)

/-! ## The class state in a register of qubits -/

section
open Matrix Ket
variable {Γ Λ T Z : Type} [Group Γ] [Fintype Λ] [DecidableEq Λ] [Fintype Z] [DecidableEq Z] {str : Λ ↪ T} {S : Set T}
  {word : T → Z} (inj : S.InjOn word)

open Classical in
/-- The basis state `a` is written as `word (str a)`, if `str a` lies in `S`. -/
private noncomputable def writing (str : Λ ↪ T) (S : Set T) (word : T → Z) : Matrix Z Λ ℂ :=
  of fun z a => if str a ∈ S ∧ z = word (str a) then 1 else 0

include inj in
private theorem braket_writing {φ : Λ → ℂ} (off : ∀ a, str a ∉ S → φ a = 0) (φ' : Λ → ℂ) :
    braket (writing str S word *ᵥ φ) (writing str S word *ᵥ φ') = braket φ φ' := by
  have back : (writing str S word)ᴴ *ᵥ writing str S word *ᵥ φ = φ := by
    ext a
    by_cases inside : str a ∈ S
    · have same b : (str b ∈ S ∧ word (str a) = word (str b)) ↔ a = b :=
        ⟨fun h => str.injective (inj inside h.1 h.2), fun e => e ▸ ⟨inside, rfl⟩⟩
      simp [writing, mulVec, dotProduct, apply_ite star, inside, same]
    · simp [writing, mulVec, dotProduct, inside, off a inside]
  rw [braket_mulVec, back]

include inj in
open Classical in
/-- A state on strings that the group permutes hides the same subgroup when the strings are written as words. -/
private theorem Hides.written [DecidableEq T] {Δ₀ : Representation Γ Λ} {Δ : Representation Γ Z} {K : Subgroup Γ}
    {Θ : T → ℂ} {Ψ : Z → ℂ} {move : Γ → T → T} (hides : Hides Δ₀ K (Θ ∘ str))
    (permutes : ∀ g a b, Δ₀.act g b a = if str b = move g (str a) then 1 else 0)
    (unlisted : ∀ t ∉ Set.range str, Θ t = 0) (off : ∀ t ∉ S, Θ t = 0)
    (moves : ∀ g, ∀ t ∈ S, move g t ∈ S ∧ Δ.act g *ᵥ ket (word t) = ket (word (move g t)))
    (on : ∀ t ∈ S, Ψ (word t) = Θ t) (elsewhere : ∀ z ∉ word '' S, Ψ z = 0) : Hides Δ K Ψ := by
  have column a (inside : str a ∈ S) : writing str S word *ᵥ ket a = ket (word (str a)) := by
    ext z
    simp [writing, inside, Pi.single_apply]
  have image g a : ∃ b, str b = move g (str a) ∧ Δ₀.act g *ᵥ ket a = ket b := by
    obtain ⟨b, hb⟩ : ∃ b, str b = move g (str a) := by_contra fun no => by
      simpa [mul_apply, permutes, not_exists.1 no] using congrFun₂ (Δ₀.unitary g) a a
    refine ⟨b, hb, funext fun c => ?_⟩
    simp [permutes, ← hb, Pi.single_apply]
  have sum : Θ ∘ str = ∑ a with str a ∈ S, Θ (str a) • ket a := by
    ext a
    by_cases inside : str a ∈ S <;> simp [Finset.sum_apply, Pi.single_apply, inside, off]
  have state : Ψ = writing str S word *ᵥ (Θ ∘ str) := by
    ext z
    by_cases mem : z ∈ word '' S
    · obtain ⟨t, ht, rfl⟩ := mem
      have same a : (str a ∈ S ∧ word t = word (str a)) ↔ t = str a :=
        ⟨fun h => inj ht h.1 h.2, fun e => e ▸ ⟨ht, rfl⟩⟩
      by_cases listed : t ∈ Set.range str
      · obtain ⟨a, rfl⟩ := listed
        simp [on _ ht, writing, mulVec, dotProduct, same]
      · simp [on _ ht, writing, mulVec, dotProduct, same, unlisted t listed, fun a => mt (⟨a, Eq.symm ·⟩) listed]
    · have other a : ¬(str a ∈ S ∧ z = word (str a)) := fun h => mem ⟨_, h.1, h.2.symm⟩
      simp [elsewhere z mem, writing, mulVec, dotProduct, other]
  have comm g : Δ.act g *ᵥ writing str S word *ᵥ (Θ ∘ str) = writing str S word *ᵥ Δ₀.act g *ᵥ (Θ ∘ str) := by
    simp only [sum, mulVec_sum, mulVec_smul]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨b, hb, moved⟩ := image g a
    have inside := (Finset.mem_filter.1 ha).2
    rw [column a inside, (moves g _ inside).2, moved, column b (hb ▸ (moves g _ inside).1), hb]
  have coeff g : braket Ψ (Δ.act g *ᵥ Ψ) = braket (Θ ∘ str) (Δ₀.act g *ᵥ (Θ ∘ str)) := by
    rw [state, comm]
    exact braket_writing inj (fun a => off _) _
  exact ⟨fun g hg => (coeff g).trans (hides.one g hg), fun g hg => (coeff g).trans (hides.zero g hg)⟩

end

open Matrix Ket Pair Gamma in
/-- PAPER. Corollary 4.6 and Theorem 4.11 are printed for the class state `Θ`; by Theorem 3.5 this is a case of
`Source`. The strings `t` of a set `S`, outside which `Θ` vanishes, are written as `word t` on the qubits of `Prep`,
where `Γ` permutes them; `Ψ` is `Θ ⊗ |0⟩` on these qubits. -/
public theorem source_of_classState {𝔤 : Type} [Gates 𝔤] [Gates.Matrices 𝔤] {r ν k : ℕ} {G : Matrix (Fin r) (Fin r) ℤ}
    {s sStar ε₁ : ℝ} (form : Matrix.PosDef G) (level : 1 ≤ k) (le : r ≤ ν) (s_pos : 0 < s)
    (sStar_pos : 0 < sStar)
    (span : Submodule.span ℚ {y | y ∈ dualLat G ∧ len (ratM G) y ≤ sStar} = ⊤) {D : Circuits (r * r * k) 𝔤}
    {x : Fin D.a → Bool} {Δ : Representation (Gamma G k) (Fin D.m → Bool)} {S : Set (Option (Str r ν))}
    {word : Option (Str r ν) → Fin D.m → Bool} {Ψ : (Fin D.m → Bool) → ℂ} (inj : S.InjOn word)
    (off : ∀ t ∉ S, classVector G (k + 1) s sStar ν t = 0)
    (moves : ∀ g, ∀ t ∈ S, onStr G g t ∈ S ∧ Δ.act g *ᵥ ket (word t) = ket (word (onStr G g t)))
    (on : ∀ t ∈ S, Ψ (word t) = classVector G (k + 1) s sStar ν t) (elsewhere : ∀ z ∉ word '' S, Ψ z = 0)
    (acts : ∀ g y z y', (D.action x Gamma.bits g).mat (y, z) (y', fun _ => false) =
      if z = fun _ => false then Δ.act g y y' else 0)
    (near : √(∑ y, ‖(D.prepare x).mat y () - Ψ y‖ ^ 2) ≤ ε₁) :
    D.Source x Gamma.bits Δ (.closure (signs G k)) ε₁ :=
  have ⟨_, _, _, _, _, _, _, _, _, permutes, unlisted, hides⟩ := class_hides form level le s_pos sStar_pos span
  ⟨acts, Ψ, open Classical in hides.written inj permutes unlisted off moves on elsewhere, near⟩

/-! ## The family of all parameters -/

section
variable {𝔤 : Type} [Gates 𝔤] [Gates.Matrices 𝔤] [Enc 𝔤] {first second : 𝔤 → Prop}

variable (first second) in
/-- The parameters of Corollary 4.6, and a set of situations that are told apart by their inputs. The gates of `Prep`
satisfy `first`, those of the action `second`. -/
structure Given : Type where
  (r k Q : ℕ)
  D : Circuits (r * r * k) 𝔤
  ok : LiftPar r k Q D
  uses : (∀ p ∈ D.prepGates, first p.gate) ∧ ∀ p ∈ D.actGates, second p.gate
  X : Set (LiftData r k D)
  inj : X.InjOn (·.input)

namespace Given

/-- What the program is given. -/
abbrev data (i : Given first second) : UnaryNumber × UnaryNumber × BinaryTree :=
  (.mk i.r, .mk i.Q, enc (UnaryNumber.mk i.k, i.D))

/-- The inputs. -/
abbrev Input (i : Given first second) : Type := i.X

instance (i : Given first second) : Enc.Injective i.Input :=
  ⟨fun a b e => Subtype.ext (i.inj a.2 b.2 (Enc.Injective.inj e))⟩

theorem short {m : ℕ} (names : ∀ g : 𝔤, leafCount g ≤ m) :
    PBd (Tape.bare (Given.Q (first := first) (second := second))) fun i => leafCount i.data := by
  refine ((Circuits.short names (D := Given.D) .sz fun i : Given first second => i.ok.size).add
    ((PBd.const 3).mul (PBd.sz.add (.const 1)))).of_le fun i => ?_
  change leafCount (UnaryNumber.mk i.r) +
    (leafCount (UnaryNumber.mk i.Q) + (leafCount (UnaryNumber.mk i.k) + leafCount i.D)) ≤
    leafCount i.D + 3 * (i.Q + 1)
  size [i.ok.rank.2, i.ok.level.2]

section
variable {Γ : Ctx} {φ : Γ.ι → Given first second} (h : Poly Γ fun i => (φ i).data)
include h

theorem rank : PolyU Γ fun i => (φ i).r := h.fst

theorem level : PolyU Γ fun i => (φ i).k := PolyT.hd h.snd.snd

theorem circuits : Poly Γ fun i => (φ i).D := PolyT.tl h.snd.snd

theorem prep : Poly Γ fun i => (φ i).D.prepCircuit := PolyT.hd (circuits h)

theorem inputs : (QCtx.of Γ).Reg fun i => (φ i).Input := by
  obtain ⟨_, bound, le⟩ : (QCtx.of Γ).Reg fun i => Fin (φ i).D.a → Bool := .pi (.fin (prep h).circuit_a) .bool
  obtain ⟨_, entries, le'⟩ := Small.gamma (G := fun i => (0 : Matrix (Fin (φ i).r) _ ℤ)) (rank h).bd (level h).bd
  exact .of_le (entries.add bound) fun i x _ => Nat.add_le_add (le' i ⟨x.1.input.1⟩ trivial) (le i x.1.x trivial)

end

variable {Q : QCtx} {φ : Q.par.ι → Given first second} {x : ∀ j, (φ (Q.π j)).Input} (hQ : Q.Ok)
  (h : Poly Q.par fun i => (φ i).data) (hx : Poly Q.all fun j => (x j).1.input)
include hQ h

theorem elements : Q.Reg fun j => Gamma (x j).1.G (φ (Q.π j)).k :=
  Small.gamma (hQ.pbd (rank h).bd) (hQ.pbd (level h).bd)

include hx

variable [Extra] [Gates.Lawful 𝔤]

omit hQ in
theorem prepare [Sockets] (hQ : Q.Fine) (native : Gates.Native (al := Sockets.allowed) first) : LStg Q False
    (fun _ => 0) (fun _ => 0)
    (fun _ => 1) (fun _ => .cell) ⊤ (fun _ => .cell) ⊤ fun j => (φ (Q.π j)).D.prepare (x j).1.x :=
  Circuits.lstg_prepare (circuits h) (fun i => (φ i).ok.wf) hx.snd hQ native fun i => (φ i).uses.1

theorem action (native : Gates.Native second) :
    QStg (Q.reg fun j => Gamma (x j).1.G (φ (Q.π j)).k) False ⊤ ⊤ fun p => (x p.1).1.action p.2.1 :=
  Circuits.qstg_onRegister (code := fun _ => Gamma.bits) hQ (circuits h) (fun i => (φ i).ok.wf) hx.snd (elements hQ h)
    (poly_bits (hQ.poly (rank h)).weaken (hQ.poly (level h)).weaken .var)
    (fun j => have ⟨Δ, ε₁, source⟩ := (x j).1.source; ⟨Δ, _, ε₁, source⟩) native fun i => (φ i).uses.2

end Given

/-! ## Corollary 4.6 -/

variable (first second) in
/-- The parameters and the number `i`. -/
structure Level : Type extends Given first second where
  i : ℕ
  le : i ≤ k

abbrev Level.data (p : Level first second) : (UnaryNumber × UnaryNumber × BinaryTree) × UnaryNumber :=
  (p.toGiven.data, .mk p.i)

theorem spelt_cells {r m : ℕ} {Λ : Type} [Enc Λ] (leaf : ∀ y : Λ, 2 * leafCount y ≤ m)
    (control : ∀ y : V (r * r + 1), 2 * leafCount y ≤ m) (outcome : ∀ η : V (r * r), 2 * leafCount η ≤ m) :
    ∀ n, (treeLay r Λ n).Spelt m (Tree.cells r Λ n)
  | 0 => .cell leaf
  | n + 1 => (Lay.Spelt.cell control).prod ((Lay.Spelt.blank.prod
      (((Lay.Spelt.cell outcome).prod (spelt_cells leaf control outcome n)).pi _)).comap _)

/-- The strings in the cells are short. -/
theorem exists_spelt {Γ : Ctx} {φ : Γ.ι → Given first second} (h : Poly Γ fun i => (φ i).data) : ∃ m, PBd Γ m ∧
    ∀ i n, (treeLay (φ i).r (Fin (φ i).D.m → Bool) n).Spelt (m i) (Tree.cells _ _ n) := by
  have square := (Given.rank h).bd.mul (Given.rank h).bd
  obtain ⟨_, ha, leaf⟩ : (QCtx.of Γ).Reg fun i => Fin (φ i).D.m → Bool := .pi (.fin (Given.prep h).circuit_o) .bool
  obtain ⟨_, hb, control⟩ : (QCtx.of Γ).Reg fun i => V ((φ i).r * (φ i).r + 1) := .bits (square.add (.const 1))
  obtain ⟨_, hc, outcome⟩ : (QCtx.of Γ).Reg fun i => V ((φ i).r * (φ i).r) := .bits square
  exact ⟨_, (PBd.const 2).mul ((ha.add hb).add hc), fun i => spelt_cells (fun y => by have := leaf i y trivial; omega)
    (fun y => by have := control i y trivial; omega) fun y => by have := outcome i y trivial; omega⟩

end

/-- The operations and the cells of the register are counted together. The printed factor `f`, `n + 1` or `(n + 1)²`,
pays for the cells. -/
theorem size_le {r n Q c C f : ℕ} (one : 1 ≤ Q) (lt : c < C) (le : n + 1 ≤ f) :
    ((r * r + 1) ^ n + cells r n + 1) * (Q + 2) ^ c ≤ f * (r * r + 1) ^ n * (Q + 2) ^ C := by
  have more : (Q + 2) * (Q + 2) ^ c ≤ (Q + 2) ^ C := pow_succ' (Q + 2) c ▸ Nat.pow_le_pow_right (Nat.succ_pos _) lt
  have count : (r * r + 1) ^ n + cells r n + 1 ≤ f * (r * r + 1) ^ n * (Q + 2) :=
    calc _ ≤ (r * r + 1) ^ n + (3 * n + 1) * (r * r + 1) ^ n + (r * r + 1) ^ n := by
          gcongr
          exacts [cells_le .., Nat.one_le_pow _ _ (Nat.succ_pos _)]
      _ = (n + 1) * (r * r + 1) ^ n * 3 := by ring
      _ ≤ _ := by gcongr; omega
  exact (Nat.mul_le_mul_right _ count).trans ((mul_assoc ..).trans_le (Nat.mul_le_mul_left _ more))

theorem listsOnCells_mono {𝒢 : GateSet} {P : Prog Empty Empty} {α X : Type} [Enc α] [Enc X] {p : α}
    {A B : X → Type} {U : ∀ x, Staged (A x) (B x)} {src tgt} {t t' T T' : ℝ}
    (h : Common.ListsOnCells 𝒢 P p t T U src tgt) (le : t ≤ t') (le' : T ≤ T') :
    Common.ListsOnCells 𝒢 P p t' T' U src tgt := fun x =>
  have ⟨𝒞, b, listed, size, applies⟩ := h x
  ⟨𝒞, b, listed.mono le, size.trans le', applies⟩

section
variable {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table) {first second : 𝒢.Gate → Prop}
include words

theorem Level.short : PBd (Tape.bare fun p : Level first second => p.Q) fun p => leafCount p.data :=
  (((Given.short words.leafCount_gate_le).via Level.toGiven .sz).add (PBd.sz.add (.const 1))).of_le fun p =>
    Nat.add_le_add_left (show leafCount (UnaryNumber.mk p.i) ≤ p.Q + 1 by size [p.le.trans p.ok.level.2]) _

variable [Extra] (closed : Gates.Native second)
include closed

/-- The circuit for the controlled action. -/
theorem exists_actions [Extra.In 𝒢] : ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ p : Level first second,
    let n := p.k - p.i
    Common.ListsOnCells 𝒢 s.det p.data ((p.Q + 2) ^ C) (((p.r * p.r + 1) ^ n + cells p.r n + 1) * (p.Q + 2) ^ C : ℕ)
      (fun x : Σ x : p.Input, Gamma x.1.G p.k => treeAction x.1.1.action n x.2) (fun _ => Tree.cells _ _ n)
      fun _ => Tree.cells _ _ n := by
  have short := Level.short words (first := first) (second := second)
  let Γ := Tape.shown (Level.data (first := first) (second := second)) (·.Q)
  have told : Poly Γ Level.data := ⟨.inp, short.via id .sz⟩
  have rank := Given.rank told.fst
  have level := Given.level told.fst
  have depth : PolyU Γ fun p => p.k - p.i := level.un_sub told.snd
  have copies : Poly Γ fun p => (p.r * p.r + 1) ^ (p.k - p.i) := (rank.un_mul rank).un_succ.toPoly.nat_pow depth
  obtain ⟨m, hm, spelt⟩ := exists_spelt told.fst
  have start : (QCtx.of Γ).Fine := .of told.fst.snd.fst told.leafCount
  let Q := (QCtx.of Γ).reg fun p : Level first second => p.Input
  have fine : Q.Fine := start.ext (Given.inputs told.fst)
  have input : Poly Q.all fun j => j.2.1.1.input := Poly.var.of_enc fun _ => rfl
  have action := Given.action (Q := Q) (x := fun j => j.2.1) fine.ok told.fst input closed
  let Q' := (QCtx.of Γ).reg fun p : Level first second => Σ x : p.Input, Gamma x.1.G p.k
  have pairs := (QCtx.Occ.of_small (Q := .of Γ) (Given.inputs told.fst)).sigma
    (A := fun (p : Level first second) x => Gamma x.1.G p.k) (P := fun _ _ _ => True)
    (.of_small (Given.elements (Q := Q) (x := fun j => j.2.1) fine.ok told.fst))
  have fine' : Q'.Fine := start.ext (pairs.small.mono fun _ _ _ => ⟨trivial, trivial⟩)
  have situation : Poly Q'.all fun j => j.2.1.1 := PolyT.hd Poly.var
  have element : Poly Q'.all fun j => j.2.1.2 := PolyT.tl Poly.var
  have read : Q'.Hom (Q.reg fun j => Gamma j.2.1.1.G j.1.k) id fun j => ⟨⟨j.1, j.2.1.1, trivial⟩, j.2.1.2, trivial⟩ :=
    ⟨fun _ => rfl, .refl, (Ctx.Le.refl.ext.cut situation fun _ => trivial).cut element fun _ => trivial⟩
  have controlled :=
    (cor_sources.action (Q := Q) (T := fun j => j.2.1.1.action) fine rank level action depth).via fine' read
  obtain ⟨s, c, actions⟩ := LStg.exists_listsOnCells words short
    (U := fun p (x : Σ x : p.Input, Gamma x.1.G p.k) => treeAction x.1.1.action (p.k - p.i) x.2) controlled
    copies hm (fun p _ => spelt p (p.k - p.i)) fun p _ => spelt p (p.k - p.i)
  exact ⟨s, c, fun p => mod_cast actions p⟩

variable [Sockets] [Extra.In (al := Sockets.allowed) 𝒢] (opened : Gates.Native (al := Sockets.allowed) first)
include opened

/-- The circuit `U_i`; the gates of `Prep` may be sockets. -/
theorem exists_states : ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ p : Level first second, Nonempty p.Input →
    let n := p.k - p.i
    let cells := Tree.cells p.r (Fin p.D.m → Bool) n
    ∃ U ∈ 𝒢.forward table, ∃ b, U.IsUniform s.det p.data ((p.Q + 2) ^ C) ∧
      (U.size : ℝ) ≤ (n + 1) ^ 2 * (p.r * p.r + 1 : ℕ) ^ n * (p.Q + 2) ^ C ∧ (∀ a, ∀ s ∈ cells a, s.length ≤ b) ∧
      U.AppliesOn bitsOf (fun x : p.Input => x.1.circuit n) (fun _ _ => Common.inCells b [])
        fun _ a => Common.inCells b (cells a) := by
  have short := Level.short words (first := first) (second := second)
  let Γ := Tape.shown (Level.data (first := first) (second := second)) (·.Q)
  have told : Poly Γ Level.data := ⟨.inp, short.via id .sz⟩
  have rank := Given.rank told.fst
  have level := Given.level told.fst
  have depth : PolyU Γ fun p => p.k - p.i := level.un_sub told.snd
  have copies : Poly Γ fun p => (p.r * p.r + 1) ^ (p.k - p.i) := (rank.un_mul rank).un_succ.toPoly.nat_pow depth
  obtain ⟨m, hm, spelt⟩ := exists_spelt told.fst
  let Q := (QCtx.of Γ).reg fun p : Level first second => p.Input
  have fine : Q.Fine := (QCtx.Fine.of told.fst.snd.fst told.leafCount).ext (Given.inputs told.fst)
  have input : Poly Q.all fun j => j.2.1.1.input := Poly.var.of_enc fun _ => rfl
  obtain ⟨s, c, states⟩ := LStg.exists_listsAmong words short (X := fun p : Level first second => p.Input)
    (U := fun p x => x.1.circuit (p.k - p.i))
    (cor_sources.size (Q := Q) (T := fun j => j.2.1.1.action) fine rank level
      (Given.action (Q := Q) (x := fun j => j.2.1) fine.ok told.fst input closed) depth
      (Given.prepare (Q := Q) (x := fun j => j.2.1) told.fst input fine opened)) copies hm (fun _ _ => .unit)
    fun p _ => spelt p _
  refine ⟨s, c + 1, fun p ⟨x⟩ => ?_⟩
  obtain ⟨U, among, b, listed, size, -, short, applies⟩ := states p ⟨x⟩
  refine ⟨U, among, b, listed.mono (mod_cast Nat.pow_le_pow_right (Nat.succ_pos _) c.le_succ), size.trans ?_, short x,
    applies⟩
  exact_mod_cast size_le (p.ok.rank.1.trans p.ok.rank.2) c.lt_succ_self (Nat.le_self_pow two_ne_zero _)

/-- The circuit of Theorem 4.11; the gates of `Prep` may be sockets. -/
theorem exists_lifting : ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i : Given first second, Nonempty i.Input →
    ∃ 𝒞 ∈ 𝒢.forward table, 𝒞.IsUniform s.det i.data ((i.Q + 2) ^ C) ∧
      (𝒞.size : ℝ) ≤ copies i.r (i.k + 1) * (i.Q + 2) ^ C ∧
      𝒞.CarriesOut bitsOf fun x : i.Input => x.1.trial.map fun L l => (L l).mat := by
  have short := Given.short (first := first) (second := second) words.leafCount_gate_le
  have told : Poly (Tape.shown (Given.data (first := first) (second := second)) Given.Q) Given.data :=
    ⟨.inp, short.via id .sz⟩
  let Q := (QCtx.of (Tape.shown (Given.data (first := first) (second := second)) Given.Q)).reg Given.Input
  have fine : Q.Fine := (QCtx.Fine.of told.snd.fst told.leafCount).ext (Given.inputs told)
  have input : Poly Q.all fun j => j.2.1.1.input := Poly.var.of_enc fun _ => rfl
  have lists := thm_sieve.size (Q := Q) (G := fun j => j.2.1.1.G) (T := fun j => j.2.1.1.action) fine (Given.rank told)
    (Given.level told) (Given.action (Q := Q) (x := fun j => j.2.1) fine.ok told input closed)
    (Given.prepare (Q := Q) (x := fun j => j.2.1) told input fine opened) input.fst
  have circuit := lists.map (f := fun _ L l => (L l).mat) (Poly.var.fun_map (Poly.var.of_enc fun _ => rfl))
  have pos (i : Given first second) : 0 < copies i.r (i.k + 1) :=
    Nat.mul_pos (Nat.mul_pos two_pos (Nat.add_pos_left (Nat.mul_pos i.ok.rank.1 i.ok.rank.1) _)) (by positivity)
  obtain ⟨s, C, uniform⟩ := exists_uniform_among words (fun i : Given first second => i.ok.rank.1.trans i.ok.rank.2)
    short (R := fun i (x : i.Input) => x.1.trial.map fun L l => (L l).mat) (by exact circuit)
    (.copies_of (Given.rank told) (Given.level told).un_succ) pos fun _ => le_rfl
  exact ⟨s, C, fun i x => have ⟨𝒞, among, listed, _, size, _, carries⟩ := uniform i x
    ⟨𝒞, among, listed, size, carries⟩⟩

end

section
variable {𝒢 : GateSet} {l : ℕ} {V : Matrix.unitaryGroup (BitVec l) ℂ} {table : BinaryTree} (words : 𝒢.Boxed V table)
include words

/-- Corollary 4.6: `U_i` is written without the inverse of `Prep`. -/
public theorem source_open : ∃ᵈ (s : Tape.Source) (C : ℕ), SourceOpenAt 𝒢 V s.det C := by
  have closed := words.nativeOn_old
  have opened := words.nativeOn_open
  let := (𝒢.adjoin V).extra.without (enc (𝒢.boxInv V))
  let : Sockets := .without ..
  have := GateSet.in_without (𝒢 := 𝒢.adjoin V) (enc (𝒢.boxInv V))
  obtain ⟨s, C, states⟩ := exists_states words.worded closed opened
  refine ⟨s, C, fun r k Q D uses ok i le X inj x => ?_⟩
  obtain ⟨U, among, rest⟩ := states ⟨⟨r, k, Q, D, ok, ⟨uses.prep, uses.act⟩, X, inj⟩, i, le⟩ x
  exact ⟨U, forward_subset words among, rest⟩

/-- Theorem 4.11: the circuit is written without the inverse of `Prep`. -/
public theorem lift_open : ∃ᵈ (s : Tape.Source) (C : ℕ), LiftOpenAt 𝒢 V s.det C := by
  have closed := words.nativeOn_old
  have opened := words.nativeOn_open
  let := (𝒢.adjoin V).extra.without (enc (𝒢.boxInv V))
  let : Sockets := .without ..
  have := GateSet.in_without (𝒢 := 𝒢.adjoin V) (enc (𝒢.boxInv V))
  obtain ⟨s, C, lifts⟩ := exists_lifting words.worded closed opened
  refine ⟨s, C, fun r k Q D uses ok X inj x => ?_⟩
  obtain ⟨𝒞, among, rest⟩ := lifts ⟨r, k, Q, D, ok, ⟨uses.prep, uses.act⟩, X, inj⟩ x
  exact ⟨𝒞, forward_subset words among, rest⟩

end

/-- Corollary 4.6, the state. -/
public theorem LiftData.preparesHiding {𝒢 : GateSet} {r k Q i : ℕ} {D : Circuits (r * r * k) 𝒢.Gate}
    (x : LiftData r k D) (ok : LiftPar r k Q D) (le : i ≤ k) {Δ ε₁}
    (source : D.Source x.x Gamma.bits Δ (.closure (Gamma.signs x.G k)) ε₁) :
    x.PreparesHiding i ((r * r + 1 : ℕ) ^ (k - i) * ε₁) := by
  obtain ⟨Θ, hides, near⟩ := source.near
  have replaced := cor_sources.hides (hG := x.form) (closure_signs x.form ▸ hides) (Circuits.nsq_prepare ok.wf) near
  refine ⟨_, _, _, Sieve.source Δ Θ (k - i), cor_sources.acts source.is _, ?_,
    .of_knorm (e := id) ?_ Function.injective_id (by simp) (by simp)⟩
  · simpa only [closure_signs_union x.form, Nat.sub_sub_self le] using replaced.hides _ (Nat.sub_le k i)
  · exact cor_sources.state source.is _ ▸ mod_cast replaced.near _ (Nat.sub_le k i)

/-- The law of the output of Algorithm 4.10 over the given circuits. -/
public theorem LiftData.hasLaw [Elimination] {𝒢 : GateSet} {r k : ℕ} {D : Circuits (r * r * k) 𝒢.Gate}
    (x : LiftData r k D) (wf : D.WF) {Δ ε₁} (source : D.Source x.x Gamma.bits Δ (.closure (Gamma.signs x.G k)) ε₁) :
    x.trial.HasLaw (liftLaw Δ.act ((D.prepare x.x).mat · ()) Elimination.basis (k - 1)) :=
  thm_sieve.law source.is (Circuits.nsq_prepare wf) _

/-- Theorem 4.11, the probability. -/
public theorem LiftData.exists_law [Elimination] {𝒢 : GateSet} {r k Q : ℕ} {D : Circuits (r * r * k) 𝒢.Gate}
    (x : LiftData r k D) (ok : LiftPar r k Q D) : ∃ μ, x.trial.HasLaw μ ∧
      ∀ Δ ε₁, D.Source x.x Gamma.bits Δ (.closure (Gamma.signs x.G k)) ε₁ →
        1 - 1 / 16 - copies r (k + 1) * ε₁ ≤ μ.prob {L | ↑(Subgroup.closure (Set.range L)) = Gamma.signs x.G k} := by
  have unit := Circuits.nsq_prepare (x := x.x) ok.wf
  obtain ⟨Δ, _, source⟩ := x.source
  refine ⟨_, x.hasLaw ok.wf source, fun Δ' ε₁ source' => ?_⟩
  obtain rfl : Δ = Δ' := by
    cases Δ; cases Δ'
    congr
    exact funext fun g => (source.is g).symm.trans (source'.is g)
  obtain ⟨Θ, hides, near⟩ := source'.near
  simpa only [SetLike.ext'_iff] using!
    thm_sieve.generates (hG := x.form) ok.level.1 (Elimination.spec _ _) (closure_signs x.form ▸ hides) unit near

/-- Corollary 4.6, the circuits are written out. -/
public theorem source_circuit {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table) :
    ∃ᵈ (s : Tape.Source) (s' : Tape.Source) (C : ℕ), SourceCircuit 𝒢 s.det s'.det C := by
  let := 𝒢.extra
  obtain ⟨s, c, states⟩ := exists_states words words.native words.native
  obtain ⟨s', c', actions⟩ := exists_actions words (first := ⊤) words.native
  refine ⟨s, s', max c (c' + 1), fun r k Q D ok i _ le => ?_⟩
  let p X inj : Level (𝔤 := 𝒢.Gate) ⊤ ⊤ := ⟨⟨r, k, Q, D, ok, ⟨fun _ _ => trivial, fun _ _ => trivial⟩, X, inj⟩, i, le⟩
  have base : (1 : ℝ) ≤ Q + 2 := by linarith [Q.cast_nonneg (α := ℝ)]
  have longer := pow_le_pow_right₀ base (le_max_left c (c' + 1))
  have sources X inj := listsOnCells_mono (fun x => have ⟨U, _, b, listed, size, short, applies⟩ := states (p X inj) x
    ⟨U, b, listed, size, nofun, fun _ => short, applies⟩) longer (mul_le_mul_of_nonneg_left longer (by positivity))
  have actions X inj := listsOnCells_mono (actions (p X inj))
    (pow_le_pow_right₀ base (c'.le_succ.trans (le_max_right c _)))
    (Nat.cast_le.2 (size_le (ok.rank.1.trans ok.rank.2) (le_max_right c _) le_rfl))
  have applications (x : LiftData r k D) : (x.circuit (k - i)).count 0 = (r * r + 1) ^ (k - i) :=
    cor_sources.applications Circuits.count_onRegister (Circuits.count_prepare 0) _
  have written : Placed.Contain 𝒢.Gate (fun x : LiftData r k D => x.circuit (k - i)) 0 (· = (r * r + 1) ^ (k - i)) :=
    Placed.contain fun x n lower upper => by
      exact_mod_cast (upper.trans_eq (applications x)).antisymm ((le_least_sourceCircuit _).trans lower)
  exact ⟨fun X inj => ⟨mod_cast sources X inj, mod_cast actions X inj⟩, written,
    fun x => ⟨mod_cast applications x, fun _ _ => x.preparesHiding ok le⟩⟩

/-! ## Theorem 4.11 -/

/-- PAPER. Theorem 4.11, the applications of `Prep`: `Placed.Contain` speaks of the gates of a circuit with measurements
too. -/
public theorem contain_of_carriesOut {𝔤 X : Type} [Gates 𝔤] [Gates.Matrices 𝔤] {Y : X → Type} [∀ x, Enc (Y x)]
    {C : Common.QuantumCircuit 𝔤} {input : X → List Bool} {R : ∀ x, Trial (Y x)} {output : ∀ x, Y x → List Bool}
    {name : ℕ} {ok : ℕ → Prop} (x : X) (carries : C.CarriesOut input R output)
    (contains : Placed.Contain 𝔤 (fun x => (R x).circuit) name ok) :
    ∃ n final, ok n ∧ Compiles ((Placed.hardware _ 𝔤).counting name) (C.gates, n) (fun x => (R x).circuit)
      (fun a => some (C.join (input a.1) [] 0)) final :=
  have ⟨_, _, final, compiles, _⟩ := carries
  have ⟨n, few, counted⟩ := contains X id _ C.gates _ final ⟨⟨x, ()⟩, rfl⟩ compiles.unmeasured
  ⟨n, final, few, counted⟩

/-- Theorem 4.11, the circuit is written out. -/
public theorem lift_circuit {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), LiftCircuit 𝒢 s.det C := by
  let := 𝒢.extra
  obtain ⟨s, C, lifts⟩ := exists_lifting words words.native words.native
  refine ⟨s, C, fun r k Q D ok => ?_⟩
  have applications (x : LiftData r k D) : x.trial.circuit.count 0 ≤ copies r (k + 1) :=
    thm_sieve.applications Circuits.count_onRegister (Circuits.count_prepare 0) _
  refine ⟨fun X inj x => ?_, Placed.contain_le applications, fun x => ⟨applications x, x.exists_law ok⟩⟩
  obtain ⟨𝒞, -, listed, rest⟩ := lifts ⟨r, k, Q, D, ok, ⟨fun _ _ => trivial, fun _ _ => trivial⟩, X, inj⟩ x
  exact ⟨𝒞, listed, trivial, rest⟩

end Sieve

end QL
