/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.LongCircuits.Summands
import QL.P01.DecoderCircuit.Sizes
public import QL.P01.Decoder.Output
public import QL.Quantum.Staged.Long.RowTrial
import QL.Data.Height.Integer
import QL.Data.ZModule.Span
import QL.Quantum.Staged.Long.Held
import QL.Quantum.Staged.Long.CTrial
public import QL.P01.DecoderCircuit.Poly

/-! # The common text of the decoders (Propositions 6.3 and 27.1) and the circuit of Proposition 6.3: laws and sizes -/

public section

namespace QL

open Crypto Matrix Sieve F2 Decoder Pair

/-! ## The input and the output of the decoder of Proposition 6.3 -/

namespace Decoder

variable {m : ℕ}

theorem le_instBits (m β : ℕ) : 2 ^ 10 * (β + 2) ≤ instBits m β :=
  Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))

theorem _root_.QL.Poly.un_instBits {Γ : Ctx} {m β : Γ.ι → ℕ} (hm : PolyU Γ m) (hβ : PolyU Γ β) :
    PolyU Γ fun i => instBits (m i) (β i) := by poly [instBits]

/-- The parameters `m`, `β` and the input of Proposition 6.3. -/
structure Input (β : ℕ) (G W : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ) : Prop where
  one_le : 1 ≤ m
  le : m ≤ β
  bits : leafCount (G, W, t) ≤ β
  form : Matrix.PosDef G
  short : IsShortDual G W ((12 * m) ^ 2)

/-- The circuit of Proposition 6.3: the distribution of its output. -/
@[expose] noncomputable def decoder (β : ℕ) (ε : ℚ) (G W : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ) :
    PMF (Option (Fin m → ℚ)) :=
  law G W t (Sieve.units (instBits m β) (145 * m ^ 2)) ε

variable {β : ℕ} {G W : Matrix (Fin m) (Fin m) ℤ} {t : Fin m → ℚ}

/-- End of Step 1, for the values `choice`; `instBits_spec` says it of the circuit. -/
private theorem bits_le (pos : 1 ≤ m) (le : m ≤ β) (bits : leafCount (G, W, t) ≤ β) (form : Matrix.PosDef G)
    (short : IsShortDual G W ((12 * m) ^ 2)) :
    let C := choice (den m) (1 / 2) G W t
    m + 1 ≤ instBits m β ∧ leafCount (145 * m ^ 2 : ℚ) ≤ instBits m β ∧
      ∀ j < den m, leafCount (C.gram G W j, C.dual G W j) ≤ instBits m β := by
  refine ⟨by linarith [le_instBits m β], by linarith [le_instBits m β, leafCount_radius_le le], fun j hj => ?_⟩
  have den_le : den m ≤ 48 * (2 ^ β) ^ 2 := (den_le pos).trans (by gcongr; exact le.trans Nat.lt_two_pow_self.le)
  have two_le : (1 / (1 / 2) : ℚ) ≤ 2 ^ β := by simpa using le_self_pow₀ one_le_two (by omega)
  exact (leafCount_gram_dual_le form short.det_ne (good_choice_den t form short) le bits den_le two_le hj).trans
    (Nat.mul_le_mul_right _ (by norm_num))

/-- Step 1: Theorem 5.2 applies to `J_j`, `r = m + 1`, `β'` and `R = 145 m²`, as `β' ≥ m + 1` bounds the bit lengths and
`144 m² + 1/2 ≤ 145 m²`. -/
theorem Input.unitsInput (h : Input β G W t) {j : ℕ} (hj : j < den m) :
    UnitsInput (instBits m β) (145 * m ^ 2) ((choice (den m) (1 / 2) G W t).gram G W j)
    ((choice (den m) (1 / 2) G W t).dual G W j) := by
  have good := good_choice_den t h.form h.short
  have hm : (1 : ℚ) ≤ m ^ 2 := one_le_pow₀ (by exact_mod_cast h.one_le)
  obtain ⟨rank, radius, lattices⟩ := bits_le h.one_le h.le h.bits h.form h.short
  have short := good.isShortDual j h.form h.short (R' := 144 * m ^ 2 + 1 / 2) (show 1 / (1 / 2) ≤ _ by linarith)
    (show _ + 1 / (4 * (1 / 2)) ≤ _ by linarith)
  have norm : (144 * m ^ 2 + 1 / 2 : ℚ) ≤ 145 * m ^ 2 := by linarith
  exact ⟨m.succ_pos, rank, by linarith, radius, lattices j hj, good.isForm j h.form, short.det_ne,
    fun i => (short.short i).trans norm⟩

end Decoder

/-! ## The laws -/

section
variable {m q K : ℕ} {τ : ℚ} {G W : Matrix (Fin m) (Fin m) ℤ} {t : Fin m → ℚ}

private theorem last_round : ((LLL.below m m).scanl (planeRound (of (gsMu (ratM W * (ratM G)⁻¹ * (ratM W)ᵀ)))
    ((q : ℚ) • (ratM G *ᵥ t) ᵥ* (ratM W)⁻¹)) 0).getLastD 0 = plane q G W t := by
  rw [plane, ← foldl_planeRound]
  simp [List.getLastD_eq_getLast?, List.getLast?_scanl]

/-- The law of the output of `K` executions of a circuit whose output has the law `μ`. -/
@[expose] noncomputable def Decoder.pooled {α : Type} (K : ℕ) (μ : PMF (List α)) : PMF (List α) :=
  (PMF.pi fun _ : Fin K => μ).map fun L => (List.ofFn L).flatten

theorem Trial.HasLaw.executions {α : Type} [Enc α] {R : Trial (List α)} {μ} (h : R.HasLaw μ) :
    (executions K R).HasLaw (pooled K μ) := (HasLaw.each fun _ => h).map _

theorem Decoder.length_of_mem_pooled {α : Type} {μ : PMF (List α)} {l n} (h : l ∈ (pooled K μ).support)
    (few : ∀ L ∈ μ.support, L.length ≤ n) : l.length ≤ K * n := by
  obtain ⟨L, lists, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  simpa using Finset.sum_le_card_nsmul .univ _ n fun k _ => few _ (PMF.mem_support_pi.1 lists k)

/-- Step 1 computes the values `choice` and measures nothing. -/
theorem Decoder.hasLaw_choosing {Y : Type} {next : Held m → Trial Y} {μ}
    (h : (next ((choice q τ G W t).held G W)).HasLaw μ) : (choosing q G τ W t next).HasLaw μ := by
  iterate 3 refine .knowing ?_
  rw [last_round]
  iterate 3 refine .knowing ?_
  exact h

variable {Y : Type} {finish : Trial (Fin q → List (Fin m → ℚ)) → Trial Y} {units}

theorem Decoder.Choice.hasLaw_latticeTrial {C : Choice m} {j μ} {units : _ → _ → _ → Trial Y}
    (h : (units (C.x G W j) (C.gram G W j) (C.dual G W j)).HasLaw μ) :
    ((C.held G W).latticeTrial G W j units).HasLaw μ :=
  .knowing (.knowing (.knowing h))

open Decoder in
/-- PAPER. Proposition 6.3, proof, end of Step 1: `β' ≥ m + 1` bounds the bit length of `145 m²` and, for all `t` and
`j`, that of the lattice `J_j` with its full-rank set, as the circuit computes them. -/
theorem Decoder.instBits_spec {m β : ℕ} {G W : Matrix (Fin m) (Fin m) ℤ} {t : Fin m → ℚ} (pos : 1 ≤ m) (le : m ≤ β)
    (bits : leafCount (G, W, t) ≤ β) (form : Matrix.PosDef G) (short : IsShortDual G W ((12 * m) ^ 2)) :
    m + 1 ≤ instBits m β ∧ leafCount (145 * m ^ 2 : ℚ) ≤ instBits m β ∧ ∀ j < den m, ∃ lattice,
      (choosing (den m) G (1 / 2) W t fun H => H.latticeTrial G W j fun _ J χ => .returning (J, χ)).HasLaw
        (.pure lattice) ∧ leafCount lattice ≤ instBits m β :=
  have ⟨rank, radius, lattices⟩ := bits_le pos le bits form short
  ⟨rank, radius, fun j hj => ⟨_, hasLaw_choosing (Choice.hasLaw_latticeTrial (.returning _)), lattices j hj⟩⟩

/-- `finish` applies `pick` to the list of all points. -/
theorem Decoder.hasLaw_foundTrial {μ} {pick : List (Fin m → ℚ) → Y}
    (h : ∀ j < q, (units ((choice q τ G W t).gram G W j) ((choice q τ G W t).dual G W j)).HasLaw
      (pooled K (μ ((choice q τ G W t).gram G W j) ((choice q τ G W t).dual G W j))))
    (picks : ∀ lists ν, lists.HasLaw ν → (finish lists).HasLaw (ν.map fun z => pick (List.ofFn z).flatten)) :
    (foundTrial q G τ W t units finish).HasLaw ((found q τ G W t μ K).map pick) := by
  let C := choice q τ G W t
  have block (j : Fin q) := Choice.hasLaw_latticeTrial (C := C) (j := j)
    (units := fun x J χ => (units J χ).bind ((C.held G W).candTrial x id))
    ((h j j.2).bind_pure (f := fun L => (L.filterMap generator).map (C.cand G W j))
      fun _ => .knowing (.knowing (.returning _)))
  have all := picks _ _ (.each block)
  unfold pooled at all
  rw [← PMF.map_pi, ← PMF.map_pi, PMF.map_map, PMF.map_map] at all
  simp only [found, cands, PMF.map_map]
  exact hasLaw_choosing all

theorem Decoder.occurs_choosing {next : Held m → Trial Y} {y} (h : (choosing q G τ W t next).Occurs y) :
    (next ((choice q τ G W t).held G W)).Occurs y := by
  simp only [choosing, planeTrial, Trial.occurs_knowing, last_round] at h
  exact h

end

/-- The lattice `J_l` and its full-rank set. -/
noncomputable abbrev Decoder.latticeAt {m : ℕ} (q : ℕ) (τ : ℚ) (G W : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ)
    (l : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ × Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  ((choice q τ G W t).gram G W l, (choice q τ G W t).dual G W l)

/-- The number `l < q`, the lattice `J_l` and its full-rank set are given. -/
abbrev Decoder.lattices (Q : QCtx) (m q : Q.par.ι → ℕ) (τ : Q.par.ι → ℚ)
    (G W : ∀ j, Matrix (Fin (m (Q.π j))) (Fin (m (Q.π j))) ℤ) (t : ∀ j, Fin (m (Q.π j)) → ℚ) : QCtx :=
  (Q.extPar (fun _ => ℕ) fun i l => l < q i).ext _ fun p x =>
    x = latticeAt (q (Q.π p.1)) (τ (Q.π p.1)) (G p.1) (W p.1) (t p.1) p.2.1

/-! ## The sizes -/

namespace CTrial

/-- Polynomially many executions of a circuit that returns lists. -/
theorem executions [Extra] {Q : QCtx} {N V K : Q.par.ι → ℕ} {α : Q.all.ι → Type} [∀ j, Enc (α j)]
    [∀ j, Enc.Injective (α j)] {R : ∀ j, Trial (List (α j))} (h : CTrial Q N V R) (hK : PolyU Q.par K) :
    CTrial Q N V fun j => Decoder.executions (K (Q.π j)) (R j) :=
  (h.repeated hK).map Poly.var.ofFn_fun.list_flatten

/-- Step 2 of the decoders for one lattice, the choices and `x_j` being known. -/
theorem candTrial [Extra] {Q : QCtx} {N V : Q.par.ι → ℕ} (hV : Poly Q.par V) {m l : Q.all.ι → ℕ} (hm : PolyU Q.all m)
    {G W : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℤ} {C : ∀ j, Choice (m j)} (known : Choice.Known Q.all G W C)
    (point : Poly Q.all fun j => (C j).x (G j) (W j) (l j)) {select : ∀ j, List (Fin (m j) → ℚ) → List (Fin (m j) → ℚ)}
    (selects : Poly (Q.all.all fun j => List (Fin (m j) → ℚ)) fun p => select p.1 p.2.1)
    {R : ∀ j, Trial (List (Submodule ℤ (Fin (m j + 1) → ℤ)))} (executed : CTrial Q N V R) :
    CTrial Q N V fun j => (R j).bind (((C j).held (G j) (W j)).candTrial ((C j).x (G j) (W j) (l j)) (select j)) := by
  refine executed.bind ?_
  have fine := executed.fine.ext executed.small
  refine knowing_share fine (Poly.var.list_filterMap Poly.var.generator) fun small generators => ?_
  replace fine := fine.ext small
  refine knowing_share fine (known.weaken.weaken.pointsAt hm.weaken⁺ point.weaken⁺ generators) fun small points => ?_
  have selected := selects.feed (f := select) Ctx.Le.refl.ext.ext.ext points fun _ => trivial
  exact returning (fine.ext small) hV selected

section
variable [Extra] {Q : QCtx} (hQ : Q.Fine) {m q N V : Q.par.ι → ℕ} {τ : Q.par.ι → ℚ} (hm : PolyU Q.par m)
  (hq : Poly Q.par q) {G W : ∀ j, Matrix (Fin (m (Q.π j))) (Fin (m (Q.π j))) ℤ} {t : ∀ j, Fin (m (Q.π j)) → ℚ}
  (hG : Poly Q.all G) (hW : Poly Q.all W) (ht : Poly Q.all t) (form : ∀ j, Matrix.PosDef (G j))
  (det : ∀ j, (W j).det ≠ 0)
include hQ hm hq hG hW ht form det

private theorem planeTrial (inverse : Poly Q.all fun j => (ratM (G j))⁻¹) {n : Q.par.ι → ℕ}
    {X Y : Q.all.ι → Type} [∀ j, Enc (X j)] {next : ∀ j, (Fin (m (Q.π j)) → ℤ) → Trial (Y j)} {ρ : ∀ j, Y j → ℕ → X j}
    (h : ∀ {Γ : Ctx} {φ : Γ.ι → Q.all.ι}, Γ.Le Q.all φ →
      let Q' : QCtx := ⟨Q.par, Γ, fun p => Q.π (φ p)⟩
      let v p := plane (q (Q'.π p)) (G (φ p)) (W (φ p)) (t (φ p))
      Q'.Fine → Poly Γ v → RTrial Q' N V n (fun p => next (φ p) (v p)) fun p => ρ (φ p)) :
    RTrial Q N V n (fun j => planeTrial (q (Q.π j)) (G j) (W j) (ratM (G j))⁻¹ (t j) (next j)) ρ := by
  have hm' : PolyU Q.all _ := hQ.ok.poly hm
  have ⟨hC, ne, target⟩ := Poly.plane_data hm' (hQ.ok.poly hq) hG hW ht inverse form det
  refine .knowing hQ ((Poly.gsMu_fun hC ne).mk target) fun small data => ?_
  have fine := hQ.ext small
  have zero := Poly.pi_zero (PolyEnum.fin hm') (.const (0 : ℤ))
  have order : Poly Q.all fun j => LLL.below (m (Q.π j)) (m (Q.π j)) := by poly [LLL.below]
  refine .knowing fine (.scanl order.weaken (.length order.weaken) zero.weaken
    (.planeRound data.fst.weaken data.snd.weaken Poly.var.fst Poly.var.snd)
    (small_planeRounds hC ne target).weaken) fun small rounds => ?_
  exact (h Ctx.Le.refl.ext⁺ (fine.ext small)
    ((rounds.list_getLastD zero.weaken⁺).congr fun _ => last_round)).congr fun _ => congrArg _ last_round.symm

/-- Step 1 of the decoders, up to the lattices; the later circuit reads the choices from the qubits that hold them. -/
private theorem choosing (hτ : Poly Q.par τ) (pos : ∀ j, 0 < q (Q.π j)) {n : Q.par.ι → ℕ} {X Y : Q.all.ι → Type}
    [∀ j, Enc (X j)] {next : ∀ j, Held (m (Q.π j)) → Trial (Y j)} {ρ : ∀ j, Y j → ℕ → X j}
    (h : ∀ {Γ : Ctx} {φ : Γ.ι → Q.all.ι}, Γ.Le Q.all φ →
      let Q' : QCtx := ⟨Q.par, Γ, fun p => Q.π (φ p)⟩
      let C p := choice (q (Q'.π p)) (τ (Q'.π p)) (G (φ p)) (W (φ p)) (t (φ p))
      Q'.Fine → Choice.Known Γ (fun p => G (φ p)) (fun p => W (φ p)) C →
        RTrial Q' N V n (fun p => next (φ p) ((C p).held (G (φ p)) (W (φ p)))) fun p => ρ (φ p)) :
    RTrial Q N V n (fun j => choosing (q (Q.π j)) (G j) (τ (Q.π j)) (W j) (t j) (next j)) ρ := by
  refine .knowing hQ (ht.reduced.mk (Poly.matrix_inv hG.matrix_intCast)) fun small first => ?_
  refine planeTrial (hQ.ext small) hm hq hG.weaken hW.weaken first.fst (fun _ => form _) (fun _ => det _) first.snd ?_
  intro Γ φ hφ Q' v fine coefficients
  have down := hφ.trans Ctx.Le.refl.ext
  replace hG := hG.le down
  replace hW := hW.le down
  replace ht := ht.le down
  replace first := first.le hφ
  refine .knowing fine (Poly.choice_p (fine.ok.poly hm) (fine.ok.poly hq) hG hW ht (fun _ => pos _) (fun _ => form _)
    (fun _ => det _) coefficients) fun small products => ?_
  replace fine := fine.ext small
  refine .knowing fine (.kernelForm (fine.ok.poly hm) (fine.ok.poly hq) (fun _ => pos _) hG.weaken products)
    fun small normalForm => ?_
  replace fine := fine.ext small
  have point := Poly.choice_t' (fine.ok.poly hm) (fine.ok.poly hq) hG.weaken⁺ hW.weaken⁺ ht.weaken⁺ (fun _ => pos _)
    (fun _ => form _) (fun _ => det _) first.snd.weaken.weaken products.weaken
  have blocks := Poly.choice_blocks (fine.ok.poly hm) (fine.ok.poly hq) hG.weaken⁺ hW.weaken⁺ (fun _ => pos _)
    products.weaken normalForm
  refine .knowing fine (point.mk blocks) fun small held => ?_
  replace fine := fine.ext small
  exact h down.ext⁺ fine (Poly.known_choice (fine.ok.poly hm) (fine.ok.poly hq) (fine.ok.poly hτ) hG.weaken⁺
    (fun _ => pos _) first.fst.weaken⁺ normalForm.weaken held)

variable {b : Q.par.ι → ℕ} (hb : PBd Q.par b)
  (le : ∀ j, ∀ l < q (Q.π j), leafCount (latticeAt (q (Q.π j)) (τ (Q.π j)) (G j) (W j) (t j) l) ≤ b (Q.π j))
  {units : ∀ j, (J χ : Matrix (Fin (m (Q.π j) + 1)) (Fin (m (Q.π j) + 1)) ℤ) →
    Trial (List (Submodule ℤ (Fin (m (Q.π j) + 1) → ℤ)))}
  (circ : CTrial (lattices Q m q τ G W t) (fun p => N p.1) (fun p => V p.1) fun p => units p.1.1 p.2.1.1 p.2.1.2)
include hb le

omit hm hq hG hW ht form det [Extra] in
private theorem fine_lattices : (lattices Q m q τ G W t).Fine :=
  (hQ.extPar ..).ext (.of_le (hQ.ok.pbd hb).weaken fun p _ e => e ▸ le _ _ p.2.2)

variable {Z : Q.all.ι → Type} [∀ j, Enc (Z j)]
  {inside : ∀ j, (Fin (m (Q.π j)) → ℚ) → Trial (List (Submodule ℤ (Fin (m (Q.π j) + 1) → ℤ))) → Trial (Z j)}

variable (Q q τ G W t N V units inside) in
/-- The circuits `inside j x_l`, which continue the executions for `J_l`, have the same size if `x_l` is held. -/
abbrev _root_.QL.Decoder.Continues : Prop :=
  ∀ {Γ : Ctx} {φ : Γ.ι → Q.all.ι} {l : Γ.ι → ℕ} (lt : ∀ p, l p < q (Q.π (φ p))), Γ.Le Q.all φ →
    let Q' : QCtx := ⟨(Q.extPar (fun _ => ℕ) fun i l => l < q i).par, Γ, fun p => ⟨Q.π (φ p), l p, lt p⟩⟩
    let C p := choice (q (Q.π (φ p))) (τ (Q.π (φ p))) (G (φ p)) (W (φ p)) (t (φ p))
    let R p := units (φ p) ((C p).gram (G (φ p)) (W (φ p)) (l p)) ((C p).dual (G (φ p)) (W (φ p)) (l p))
    Q'.Fine → Choice.Known Γ (fun p => G (φ p)) (fun p => W (φ p)) C →
      (Poly Γ fun p => (C p).x (G (φ p)) (W (φ p)) (l p)) → CTrial Q' (fun p => N p.1) (fun p => V p.1) R →
      CTrial Q' (fun p => N p.1) (fun p => V p.1) fun p =>
        inside (φ p) ((C p).x (G (φ p)) (W (φ p)) (l p)) (R p)

omit hq ht form det in
include circ in
/-- The executions for the lattice with the number `l < q`, the choices being known. -/
private theorem latticeTrial (continues : Continues Q q N V τ G W t units inside) :
    let C j := choice (q (Q.π j)) (τ (Q.π j)) (G j) (W j) (t j)
    Choice.Known Q.all G W C → CTrial (Q.extPar (fun _ => ℕ) fun i l => l < q i) (fun p => N p.1) (fun p => V p.1)
      fun p => ((C p.1).held (G p.1) (W p.1)).latticeTrial (G p.1) (W p.1) p.2.1 fun x J χ =>
        inside p.1 x (units p.1 J χ) := by
  intro C known
  have hm' : PolyU Q.all _ := hQ.ok.poly hm
  have fine := hQ.extPar (fun _ => ℕ) fun i l => l < q i
  refine knowing_share fine (known.weaken.point .var) fun small point => ?_
  replace fine := fine.ext small
  refine knowing_share fine (known.weaken.weaken.corner hG.weaken⁺ point) fun small corner => ?_
  replace fine := fine.ext small
  refine knowing_share fine (known.weaken.weaken.weaken.lattice hm'.weaken⁺ hW.weaken⁺ Poly.var.weaken.weaken
    point.weaken corner (hQ.ok.pbd hb).weaken⁺ fun p => le _ _ p.1.1.2.2) fun small lattice => ?_
  replace fine := fine.ext small
  have continued := continues (by exact fun p => p.1.1.1.2.2) Ctx.Le.refl.ext.ext.ext.ext fine
    known.weaken.weaken.weaken.weaken point.weaken.weaken (circ.via fine (φ := fun p => ⟨p.1.1.1, _, rfl⟩)
      ⟨fun _ => rfl, .refl, Ctx.Le.refl.ext.ext.ext.cut lattice fun _ => rfl⟩)
  exact continued

/-- Steps 1 and 2 of both decoders, over any circuit `units` of size `N poly(β)` and space `V poly(β)`; `gather` says
what it costs to go through the `q` lattices and to make the output, which has `n` cells, once the choices are known. -/
theorem found (hτ : Poly Q.par τ) (pos : ∀ j, 0 < q (Q.π j)) {N' V' : Q.par.ι → ℕ}
    (circ : (lattices Q m q τ G W t).Fine →
      CTrial (lattices Q m q τ G W t) (fun p => N p.1) (fun p => V p.1) fun p => units p.1.1 p.2.1.1 p.2.1.2)
    {inside : ∀ j, Held (m (Q.π j)) → (Fin (m (Q.π j)) → ℚ) →
      Trial (List (Submodule ℤ (Fin (m (Q.π j) + 1) → ℤ))) → Trial (Z j)}
    (continues : Continues Q q N V τ G W t units fun j =>
      inside j ((choice (q (Q.π j)) (τ (Q.π j)) (G j) (W j) (t j)).held (G j) (W j)))
    {n : Q.par.ι → ℕ} {X Y : Q.all.ι → Type} [∀ j, Enc (X j)] [∀ j, Enc.Injective (X j)] {ρ : ∀ j, Y j → ℕ → X j}
    {finish : ∀ j, Held (m (Q.π j)) → Trial (Fin (q (Q.π j)) → Z j) → Trial (Y j)}
    (gather : ∀ {Γ : Ctx} {φ : Γ.ι → Q.all.ι}, Γ.Le Q.all φ →
      let Q' : QCtx := ⟨Q.par, Γ, fun p => Q.π (φ p)⟩
      let C p := choice (q (Q'.π p)) (τ (Q'.π p)) (G (φ p)) (W (φ p)) (t (φ p))
      let H p := (C p).held (G (φ p)) (W (φ p))
      let R p l := (H p).latticeTrial (G (φ p)) (W (φ p)) l fun x J χ => inside (φ p) (H p) x (units (φ p) J χ)
      Q'.Fine → Choice.Known Γ (fun p => G (φ p)) (fun p => W (φ p)) C →
        (CTrial (Q'.extPar (fun _ => ℕ) fun i l => l < q i) (fun p => N p.1) (fun p => V p.1) fun p => R p.1 p.2.1) →
        RTrial Q' N' V' n (fun p => finish (φ p) (H p) (.each (q (Q'.π p)) fun l => R p l)) fun p => ρ (φ p)) :
    RTrial Q N' V' n (fun j => Decoder.choosing (q (Q.π j)) (G j) (τ (Q.π j)) (W j) (t j) fun H => finish j H
      (.each (q (Q.π j)) fun l => H.latticeTrial (G j) (W j) l fun x J χ => inside j H x (units j J χ))) ρ := by
  refine choosing hQ hm hq hG hW ht form det hτ pos ?_
  intro Γ φ hφ Q' C fine known
  have executed := (circ (fine_lattices hQ hb le)).via (fine_lattices fine hb fun p => le (φ p))
    (φ := fun p => ⟨⟨φ p.1.1, p.1.2⟩, p.2⟩)
    ⟨fun _ => rfl, .refl, (hφ.ext.ext.cut Poly.var.weaken fun p => p.1.2.2).cut .var fun p => p.2.2⟩
  exact gather hφ fine known (latticeTrial fine hm (hG.le hφ) (hW.le hφ) hb (fun p => le (φ p))
    (units := fun p => units (φ p)) executed (inside := fun p => inside (φ p) ((C p).held (G (φ p)) (W (φ p))))
    (fun lt down => continues lt (down.trans hφ)) known)

end

section
variable [Extra] {Q : QCtx} (hQ : Q.Fine) {m : Q.par.ι → ℕ} (hm : PolyU Q.par m)
  {G W : ∀ j, Matrix (Fin (m (Q.π j))) (Fin (m (Q.π j))) ℤ} {t : ∀ j, Fin (m (Q.π j)) → ℚ} (hG : Poly Q.all G)
include hQ hm hG

/-- Step 2 of Proposition 6.3: the circuits `R` for the `q` lattices, which return points of `t + Λ`, and the output. -/
private theorem eachLattice (ht : Poly Q.all t) (form : ∀ j, Matrix.PosDef (G j)) {N : Q.par.ι → ℕ} (hN : Poly Q.par N)
    {R : ∀ j, ℕ → Trial (List (Fin (m (Q.π j)) → ℚ))}
    (rounds : CTrial (Q.extPar (fun _ => ℕ) fun i l => l < den (m i)) (fun p => N p.1) (fun p => N p.1)
      fun p => R p.1 p.2.1)
    (coset : ∀ j l points, (R j l).Occurs points → ∀ z ∈ points, ∃ y : Fin (m (Q.π j)) → ℤ, z = t j + ratV y) :
    CTrial Q N N fun j => (Trial.each (den (m (Q.π j))) fun l => R j l).bind fun z =>
      .returning (firstError (G j) (List.ofFn z).flatten) := by
  have hq := Poly.un_den hm
  have unary : (Q.round fun i => den (m i)).Hom (Q.extPar (fun _ => ℕ) fun i l => l < den (m i))
      (fun p => ⟨p.1, p.2.1.n, p.2.2⟩) fun p => ⟨p.1, p.2.1.n, p.2.2⟩ :=
    ⟨fun _ => rfl, Ctx.Le.refl.ext.cut Poly.var.un_n.toPoly _, Ctx.Le.refl.ext.cut Poly.var.un_n.toPoly _⟩
  have lists := (each (R := R) hQ hN hq (rounds.via (hQ.round _) unary)).absorb hq.bd fun _ => le_rfl
  have ⟨_, hb, le⟩ := Small.finPi (hQ.ok.pbd hm.bd) (.rat ht.leafCount hG.leafCount)
  refine lists.bind (returning (hQ.ext lists.small) hN (.resize (.firstError hG.weaken Poly.var.ofFn_fun.list_flatten)
    ((hb.add (.const 2)).weaken.of_le fun p => ?_)))
  cases e : firstError _ (List.ofFn _).flatten with
  | none => exact Nat.le_add_left ..
  | some z =>
    obtain ⟨_, member, hz⟩ := List.mem_flatten.1 (List.mem_of_find?_eq_some e)
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 member
    have short : z ∈ errors (G p.1) 1 (t p.1) := ⟨coset _ _ _ (Trial.occurs_each p.2.2 l) z hz,
      (show quad _ z < 1 / 4 by simpa using List.find?_some e).le.trans (by norm_num)⟩
    exact (Nat.add_comm ..).trans_le (Nat.add_le_add_right (le _ z (errors_bits short (form _))) 2)

private theorem decoder [Extra.Had] {β : Q.par.ι → ℕ} {ε : Q.par.ι → ℚ} (hβ : PolyU Q.par β) (hε : Poly Q.par ε)
    (hW : Poly Q.all W) (ht : Poly Q.all t) (h : ∀ j, Input (β (Q.π j)) (G j) (W j) (t j)) :
    CTrial Q (fun i => parN (m i + 1) (145 * m i ^ 2)) (fun i => parN (m i + 1) (145 * m i ^ 2))
      fun j => decoderTrial (β (Q.π j)) (ε (Q.π j)) (G j) (W j) (t j) := by
  let N i := parN (m i + 1) (145 * m i ^ 2)
  have bits := hm.un_instBits hβ
  have radius : Poly Q.par fun i => (145 * m i ^ 2 : ℚ) := by poly
  have hN : Poly Q.par N := .parN hm.un_succ radius
  let units j J χ := Decoder.executions (Decoder.runs (ε (Q.π j)))
    (unitsTrial (r := m (Q.π j) + 1) (instBits (m (Q.π j)) (β (Q.π j))) (145 * m (Q.π j) ^ 2) J χ)
  let Q' := lattices Q m (fun i => den (m i)) (fun _ => 1 / 2) G W t
  have summands (fine : Q'.Fine) : CTrial Q' (fun p => N p.1) (fun p => N p.1) fun p => units p.1.1 p.2.1.1 p.2.1.2 :=
    executions (units_spec.size fine (r := fun p => m p.1 + 1) hm.weaken.un_succ bits.weaken radius.weaken Poly.var.fst
      Poly.var.snd fun p => p.2.2 ▸ (h p.1.1).unitsInput p.1.2.2) (Poly.un_runs hε).weaken
  refine (RTrial.cell (found (τ := fun _ => 1 / 2) hQ hm (Poly.un_den hm).toPoly hG hW ht (h · |>.form)
    (h · |>.short.det_ne) bits.bd (fun j _ hl => ((h j).unitsInput hl).leafCount_input) (units := units)
    (.const _) (fun _ => den_pos _) (N := N) (V := N) summands (inside := fun _ H x R => R.bind (H.candTrial x id))
    (fun _ _ fine known point => candTrial hN.weaken (fine.ok.poly hm.weaken) known point .var)
    (finish := fun j _ lists => lists.bind fun z => .returning (firstError (G j) (List.ofFn z).flatten)) ?_)).widen
    (.both (.right (.left .refl)) .refl)
  intro Γ φ along Q'' C H R fine _ rounds
  refine row (eachLattice (Q := Q'') (R := R) (N := N) fine hm (hG.le along) (ht.le along) (fun _ => (h _).form) hN
    rounds fun p l points occurs z member => ?_)
  simp only [R, Held.latticeTrial, Held.candTrial, Trial.occurs_knowing, Trial.occurs_bind,
    Trial.occurs_returning] at occurs
  obtain ⟨_, -, rfl⟩ := occurs
  exact coset_of_points (j := l) member

end

end CTrial

/-- The assertions of Proposition 6.3 on the circuit `decoderTrial`. -/
structure Decoder.DecoderSpec [Extra] : Prop where
  /-- (a) It is uniform, of size at most `N(m + 1, 145 m²) poly(β)`. -/
  size : ∀ {Q : QCtx}, Q.Fine → ∀ {m β : Q.par.ι → ℕ} {ε : Q.par.ι → ℚ}, PolyU Q.par m → PolyU Q.par β → Poly Q.par ε →
    ∀ {G W : ∀ j, Matrix (Fin (m (Q.π j))) (Fin (m (Q.π j))) ℤ} {t : ∀ j, Fin (m (Q.π j)) → ℚ}, Poly Q.all G →
    Poly Q.all W → Poly Q.all t → (∀ j, Input (β (Q.π j)) (G j) (W j) (t j)) →
    CTrial Q (fun i => parN (m i + 1) (145 * m i ^ 2)) (fun i => parN (m i + 1) (145 * m i ^ 2))
      fun j => decoderTrial (β (Q.π j)) (ε (Q.π j)) (G j) (W j) (t j)
  law : ∀ {m β} {G W : Matrix (Fin m) (Fin m) ℤ} {t}, Input β G W t →
    ∀ ε, (decoderTrial β ε G W t).HasLaw (decoder β ε G W t)
  /-- (b) Every output is an element `z ∈ t + Λ` with `‖z‖ < 1/2`, or `none`. -/
  sure : ∀ {m β ε} {G W : Matrix (Fin m) (Fin m) ℤ} {t z}, some z ∈ (decoder β ε G W t).support → IsError G t z
  /-- There is at most one such `z`. -/
  unique : ∀ {m} {G : Matrix (Fin m) (Fin m) ℤ} {t z z'}, Matrix.PosDef G → IsError G t z → IsError G t z' → z = z'
  /-- If there is one, it is returned with probability at least `1 - ε`. -/
  finds : ∀ {m β} {ε : ℚ} {G W : Matrix (Fin m) (Fin m) ℤ} {t z}, Input β G W t → 0 < ε → IsError G t z →
    1 - (ε : ℝ) ≤ (decoder β ε G W t).real (some z)

/-- Proposition 6.3 (a) and (b). -/
theorem Decoder.decoder_spec [Extra] [Extra.Had] : DecoderSpec where
  size fine _ _ _ hm hβ hε _ _ _ hG := CTrial.decoder fine hm hG hβ hε
  law h ε := by
    rw [decoder, law]
    exact hasLaw_foundTrial (fun _ hj => (units_spec.law (h.unitsInput hj)).executions) fun _ _ law =>
      law.bind_pure fun _ => .returning _
  sure := isError_of_mem_support
  unique hG hz := hz.unique hG
  finds h pos hz := le_real_law h.form h.short hz pos fun j => units_spec.complete (h.unitsInput j.2)

end QL
