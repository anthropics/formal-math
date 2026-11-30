/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.GateSets.Words.Machine
public import QL.Quantum.GateSets.Templates.Placed
public import QL.Quantum.GateSets.Solovay.Reduction
import QL.Data.Index.Words
import Crypto.Probability.Uniform
public import PaperDetails.Common.ProgramCode

/-! # The algorithm of vMW12 Theorem 4.3 for circuits on a fixed number of qubits -/

public section

namespace QL

open Crypto Matrix VMW12
open scoped Matrix.Norms.L2Operator

instance {n : ℕ} : Enumeration (BitVec n) where
  list := (List.finRange (2 ^ n)).map .ofFin
  nodup := (List.nodup_finRange _).map fun _ _ e => BitVec.ofFin.inj e
  complete x := List.mem_map_of_mem (List.mem_finRange x.toFin)

variable {k : ℕ} {G G' : Type} [Gates G] [Gates G']

/-! ## What is known of the gates -/

/-- A gate, a row, a column and a number of digits. -/
abbrev Gates.Entry (G : Type) [Gates G] : Type := (Σ g : G, BitVec (arity g) × BitVec (arity g)) × ℕ

/-- The matrix of a gate on `k` qubits, from `j` digits of its entries. -/
@[expose] def Placed.approx (f : Gates.Entry G → ℚ × ℚ) (j : ℕ) (p : Placed k G) : Mat (BitVec k) :=
  .of fun x y => if AgreeOff p.qubit x y then
    ⟨(f (⟨p.gate, pick p.qubit x, pick p.qubit y⟩, j)).1, (f (⟨p.gate, pick p.qubit x, pick p.qubit y⟩, j)).2⟩ else 0

/-- The gate `inv g` on the qubits of `g`. -/
@[expose] def Placed.adj {inv : G → G} (h : ∀ g, Gates.arity (inv g) = Gates.arity g) (p : Placed k G) : Placed k G :=
  ⟨inv p.gate, p.qubit ∘ Fin.cast (h _), p.distinct.comp (Fin.cast_injective _)⟩

variable [Gates.Matrices G']

/-- The entries of the gates are within `2^-j` of `f`, and `inv g` is the inverse of `g`. -/
structure Gates.Describes [Gates.Matrices G] (f : Entry G → ℚ × ℚ) (inv : G → G) : Prop where
  near : ∀ g x y j, ‖Matrices.mat g x y - ⟨(f (⟨g, x, y⟩, j)).1, (f (⟨g, x, y⟩, j)).2⟩‖ ≤ 2⁻¹ ^ j
  arity : ∀ g, arity (inv g) = arity g
  adjoint : ∀ g x y, Matrices.mat (inv g) x y = (Matrices.mat g)ᴴ (x.cast (arity g)) (y.cast (arity g))

/-- The digits and the inverses are computed in polynomial time. -/
structure Gates.Effective [Enc G] (f : Entry G → ℚ × ℚ) (inv : G → G) : Prop where
  digits : Poly (.given fun i : Entry G => (i.1.1, i.1.2.1.toNat, i.1.2.2.toNat, UnaryNumber.mk i.2)) f
  inverse : Poly (.given fun g : G => g) inv

section
variable {f : Gates.Entry G → ℚ × ℚ} {inv : G → G}

theorem Gates.Describes.norm_approx_sub_le [Gates.Matrices G] (h : Describes f inv) (j : ℕ) (p : Placed k G) :
    ‖val (p.approx f (j + k)) - p.operator‖ ≤ 2⁻¹ ^ j := by
  refine (norm_le_card_mul (r := 2⁻¹ ^ (j + k)) (by positivity) fun x y => ?_).trans_eq ?_
  · simp only [Matrix.sub_apply, val_apply, Placed.approx, onQubits, of_apply]
    split
    · exact (norm_sub_rev ..).trans_le (h.near ..)
    · simp
  · simp [pow_add, mul_comm _ (2 ^ k : ℝ)⁻¹]

theorem Gates.Describes.op_adj [Gates.Matrices G] (h : Describes f inv) (p : Placed k G) :
    (p.adj h.arity).operator = p.operatorᴴ :=
  (Placed.op_cast _ (h.adjoint _) p.distinct).trans (onQubits_conjTranspose ..).symm

variable [Enc G] {Γ : Ctx} {k j : Γ.ι → ℕ} {p : ∀ i, Placed (k i) G}

theorem Gates.Effective.adj (h : Effective f inv) (e : ∀ g, arity (inv g) = arity g) (hp : Poly Γ p) :
    Poly Γ fun i => (p i).adj e :=
  ((h.inverse.le hp.placed_gate.le_given).mk hp.placed_qubits).of_enc fun i =>
    congrArg (fun l => enc (inv (p i).gate, l)) (List.ofFn_congr (e _).symm _)

theorem Gates.Effective.approx (h : Effective f inv) (hk : PolyU Γ k) (states : PolyEnum Γ fun i => BitVec (k i))
    (hj : PolyU Γ j) (hp : Poly Γ p) : Poly Γ fun i => (p i).approx f (j i) := by
  let Δ := (Γ.all fun i => BitVec (k i)).all fun q => BitVec (k q.1)
  have qubits : Poly Δ fun q => List.ofFn (p q.1.1).qubit := hp.placed_qubits.weaken⁺
  have picked {x : ∀ q : Δ.ι, BitVec (k q.1.1)} (hx : Poly Δ x) :
      Poly Δ fun q => (pick (p q.1.1).qubit (x q)).toNat := by
    refine Poly.bv_toNat (.bv_ofFnLE (qubits.un_length.congr (by simp)) ?_)
    exact (hx.weaken.bv_getLsbD (qubits.weaken.list_getElem_fin (h := by simp) .var).fin_val).congr (by simp)
  have agree : Poly Δ fun q => AgreeOff (p q.1.1).qubit q.1.2.1 q.2.1 :=
    Poly.congr (a := fun q : Δ.ι => ∀ i : Fin (k q.1.1), i ∉ List.ofFn (p q.1.1).qubit →
      q.1.2.1.getLsbD i = q.2.1.getLsbD i)
      (by poly) (by simp [AgreeOff])
  have entry :
      Poly Δ fun q => f (⟨(p q.1.1).gate, pick (p q.1.1).qubit q.1.2.1, pick (p q.1.1).qubit q.2.1⟩, j q.1.1) :=
    h.digits.le (Poly.le_given (hp.placed_gate.weaken.weaken.mk
      ((picked Poly.var.weaken).mk ((picked .var).mk hj.weaken⁺))))
  exact .lam states (.lam states.weaken (by poly [Placed.approx]))

end

/-! ## The hardcoded information of the algorithm -/

/-- Circuits on `k` qubits that come near every operator up to a phase, with the other data of a `PhaseKit`. -/
structure Gates.Net (k : ℕ) (G : Type) [Gates G] : Type where
  frame : Frame (BitVec k)
  labels : List (Placed k G)
  words : List (List (Placed k G))
  bound : ℕ
  radius : ℚ

@[fields] instance [Enc G] : Enc (Gates.Net k G) :=
  ⟨fun N => enc (UnaryNumber.mk k, N.frame, N.labels, N.words, N.bound, N.radius)⟩

namespace Gates.Net

variable [Gates.Matrices G] (N : Net k G) {f : Entry G → ℚ × ℚ} {inv : G → G} {f' : Entry G' → ℚ × ℚ} {inv' : G' → G'}

/-- The description of the gates on `k` qubits for the algorithm, with `j` digits. -/
@[expose] def kit (h : Describes f inv) (j : ℕ) : PhaseKit (BitVec k) (Placed k G) :=
  ⟨N.frame, N.labels, N.words, N.bound, N.radius, Placed.adj h.arity, Placed.approx f j⟩

/-- The number of digits that are needed for the accuracy `2⁻ᵗ`. -/
@[expose] def digits (t : ℕ) : ℕ := phaseBits (Fintype.card (BitVec k)) N.bound t + k

/-- The circuit over `G` that the algorithm of vMW12 Theorem 4.3 returns for a gate of `G'`. -/
@[expose]
noncomputable def compile (h : Describes f inv) (f' : Entry G' → ℚ × ℚ) (t : ℕ) (p : Placed k G') : List (Placed k G) :=
  (N.kit h (N.digits t)).compile t (p.approx f' (N.digits t))

variable [Lawful G] [Lawful G']

/-- The circuits are a net. -/
@[expose] def Valid (h : Describes f inv) : Prop := ∀ j, (N.kit h j).Valid Placed.unitary

variable {N} {h : Describes f inv}

theorem Valid.near_compile (hN : N.Valid h) (h' : Describes f' inv') (t : ℕ) (p : Placed k G') :
    NearUpToPhase (2⁻¹ ^ t) p.operator (circuitOperator (N.compile h f' t p)) :=
  word_unitary (G := G) _ ▸ PhaseKit.near_compile (U := p.unitary) (hN _) (h.norm_approx_sub_le _)
    (h'.norm_approx_sub_le ..)

theorem exists_valid [Finite G] (h : Describes f inv) (hk : k ≠ 0)
    (universal : UniversalUpToPhase (Placed.unitary : Placed k G → _)) : ∃ N : Net k G, N.Valid h := by
  have : Nontrivial (BitVec k) := ⟨0, 1, by simp [BitVec.toNat_eq]; omega⟩
  have : Finite (Placed k G) := .of_injective (β := Σ g : G, Fin (arity g) → Fin k) (fun p => ⟨p.gate, p.qubit⟩) <| by
    rintro ⟨g, q, _⟩ ⟨g', q', _⟩ ⟨⟩
    rfl
  obtain ⟨gates, all⟩ : ∃ l : List (Placed k G), ∀ p, p ∈ l := Finite.exists_univ_list _ |>.imp fun _ => And.right
  obtain ⟨m, valid⟩ := universal.exists_valid ((Frame.valid_walsh k).comap (bitsEquiv k))
    (adj := Placed.adj h.arity) (fun p => Subtype.ext (h.op_adj p)) all
  exact ⟨⟨_, gates, allWords gates m, m, _⟩, fun _ => valid _⟩

theorem poly_compile [Enc G] [Enc.Injective G] [Enc G'] {Γ : Ctx} {k t : Γ.ι → ℕ} {N : ∀ i, Net (k i) G}
    {p : ∀ i, Placed (k i) G'} (fast : Effective f inv) (h' : Describes f' inv') (fast' : Effective f' inv')
    (valid : ∀ i, (N i).Valid h) (hN : Poly Γ N) (ht : PolyU Γ t) (hp : Poly Γ p) :
    Poly Γ fun i => (N i).compile h f' (t i) (p i) := by
  have hk : PolyU Γ k := PolyT.hd hN
  have states : PolyEnum Γ fun i => BitVec (k i) := (Frame.poly_pos (poly_frame hN)).enum_of_fun
  have hj : PolyU Γ fun i => (N i).digits (t i) := (un_phaseBits states.card (poly_bound hN) ht).un_add hk
  have given : PhaseKit.Given Γ fun i => (N i).kit h ((N i).digits (t i)) :=
    ⟨poly_frame hN, poly_labels hN, poly_words hN, poly_bound hN, poly_radius hN, fast.adj h.arity .var,
      fast.approx hk.weaken states.weaken hj.weaken .var⟩
  exact PhaseKit.poly_compile (U := fun i => (p i).unitary) given ht (fast'.approx hk states hj hp) (fun i => valid i _)
    (fun _ => h.norm_approx_sub_le _) fun _ => h'.norm_approx_sub_le ..

end Gates.Net

/-! ## Compilers -/

/-- The circuits `down t` over `G` are within `2⁻ᵗ` of the gate T, and the circuits `up t g` over the gates of the
machine are within `2⁻ᵗ` of the gates of `G`, up to a phase; they are computed in time polynomial in `t`. -/
structure Gates.Compiles (G : Type) [Gates G] [Gates.Matrices G] [Enc G] (s : ℕ) (down : ℕ → List (Placed (s + 1) G))
    (up : ℕ → ∀ g : G, List (Placed (arity g))) : Prop where
  near_down : ∀ t, NearUpToPhase (2⁻¹ ^ t) (onQubits Crypto.Gate.t.mat fun _ => 0) (circuitOperator (down t))
  near_up : ∀ t g, NearUpToPhase (2⁻¹ ^ t) (Matrices.mat g) (circuitOperator (up t g))
  spare : PolyU.Constant s
  poly_down : ∀ {Γ : Ctx} {t : Γ.ι → ℕ}, PolyU Γ t → Poly Γ fun i => down (t i)
  poly_up : ∀ {Γ : Ctx} {t : Γ.ι → ℕ} {g : Γ.ι → G}, PolyU Γ t → Poly Γ g → Poly Γ fun i => up (t i) (g i)

/-- There are compilers from the gates of the machine to `G` and back. -/
class Gates.Compiled (G : Type) [Gates G] [Gates.Matrices G] [Enc G] : Prop where
  exists_compiles : ∃ s down up, Compiles G s down up

end QL
