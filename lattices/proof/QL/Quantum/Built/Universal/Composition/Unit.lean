/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Texts.Gates.Kit
import QL.Quantum.Listing.Units.Templates
public import QL.Quantum.Built.Universal.Composition.TwoCircuits
import QL.Comb.Fun
public import QL.Quantum.Texts.Calls.Serves
import QL.Comb.Digits
public import QLStatement.Base.Tie.Given.Made

/-! # The circuit that results from a unit is its template, written out with copies of the given circuit -/

public section

namespace QL.P03

open Crypto QL.Common Matrix

variable {G : Type} [Gates G]

private theorem injOn_cells (r m m' n : ℕ) :
    Set.InjOn (Function.uncurry fun (k : Fin r) p => m + (m' + (p + (n + (n + 1)) * k))) {x | x.2 ≤ n + n} := by
  rintro ⟨k, p⟩ (le : p ≤ _) ⟨k', p'⟩ (le' : p' ≤ _) e
  obtain ⟨e₁, e₂⟩ := Nat.eq_of_mul_add_eq (n := n + (n + 1)) (a := k) (a' := k') (b := p) (b' := p') (by omega)
    (by omega) (by simpa only [add_comm, mul_comm] using Nat.add_left_cancel (Nat.add_left_cancel e))
  exact Prod.ext (Fin.ext e₁) e₂

private theorem injOn_registers (V : QuantumCircuit G) {r : ℕ} (m n : ℕ) :
    Set.InjOn (Function.uncurry fun (k : Fin r) q =>
      m + (n + (q - (V.inputQubits + V.outputQubits) + (V.otherQubits + (V.otherQubits + 1)) * k)))
      {x | V.inputQubits + V.outputQubits ≤ x.2 ∧ ∃ g ∈ V.gates, ∃ j, (g.qubit j : ℕ) = x.2} := by
  rintro ⟨k, _⟩ ⟨le, g, hg, j, rfl⟩ ⟨k', _⟩ ⟨le', g', hg', j', rfl⟩ e
  dsimp only at le le'
  obtain ⟨rfl, same⟩ :=
    Prod.mk.inj (@injOn_cells r m n V.otherQubits (k, _) (by dsimp; omega) (k', _) (by dsimp; omega) e)
  exact Prod.ext rfl (by dsimp only; omega)

variable [Gates.Matrices G]

/-- The qubits on which no gate acts are omitted from the registers. -/
theorem CopiedAt.of_trim {S : Template G} {V D : QuantumCircuit G} {Z inv reg} (h : CopiedAt S V.trim D Z inv reg)
    (wf : S.WellFormed V.inputQubits V.outputQubits) : CopiedAt S V D Z inv fun k q => reg k (V.renumber q) := by
  have kept {g} (hg : g ∈ V.gates) j (le : V.inputQubits + V.outputQubits ≤ g.qubit j) :
      V.inputQubits + V.outputQubits ≤ V.renumber (g.qubit j) ∧
      ∃ g' ∈ V.trim.gates, ∃ j', (g'.qubit j' : ℕ) = V.renumber (g.qubit j) :=
    ⟨by rw [QuantumCircuit.renumber, ite_eq_right le.not_gt]; omega, QuantumCircuit.trimGate ⟨g, hg⟩,
      (QuantumCircuit.gates_trim (C := V)).symm ▸ List.mem_map_of_mem (List.mem_attach ..), j, rfl⟩
  obtain ⟨high, distinct, written, n, cell, place, above, apart, placed, flips⟩ := h
  refine ⟨fun k q => high k _, ?_, written.trans (List.flatMap_congr fun s hs => ?_), n, cell, place ∘ V.renumber,
    above, apart, fun g hg j le => ?_, flips⟩
  · rintro ⟨k, _⟩ ⟨le, g, hg, j, rfl⟩ ⟨k', _⟩ ⟨le', g', hg', j', rfl⟩ e
    obtain ⟨rfl, same⟩ := Prod.mk.inj (@distinct (k, _) (kept hg j le) (k', _) (kept hg' j' le') e)
    replace le : V.inputQubits + V.outputQubits ≤ g.qubit j := le
    replace le' : V.inputQubits + V.outputQubits ≤ g'.qubit j' := le'
    change V.renumber _ = V.renumber _ at same
    rw [QuantumCircuit.renumber, QuantumCircuit.renumber, ite_eq_right le.not_gt, ite_eq_right le'.not_gt,
      Nat.add_right_inj, List.idxOf_inj (QuantumCircuit.mem_used hg j le.not_gt)] at same
    exact Prod.ext rfl (show (g.qubit j : ℕ) = g'.qubit j' by omega)
  · cases s with
    | call b ins outs k =>
      have len : ((ins ++ outs).map (·.1)).length = V.inputQubits + V.outputQubits := by
        simp [(wf _ hs).1, (wf _ hs).2.1]
      have same q : ((ins ++ outs).map (·.1)).getD (V.renumber q) (reg k (V.renumber q)) =
          ((ins ++ outs).map (·.1)).getD q (reg k (V.renumber q)) := by
        by_cases lt : q < V.inputQubits + V.outputQubits
        · rw [QuantumCircuit.renumber, ite_eq_left lt]
        · rw [List.getD_eq_default _ _ (len.trans_le (by rw [QuantumCircuit.renumber, ite_eq_right lt]; omega)),
            List.getD_eq_default _ _ (len.trans_le (not_lt.1 lt))]
      have copy : V.trim.gates.map (listed fun q => ((ins ++ outs).map (·.1)).getD q (reg k q)) =
          V.gates.map (listed fun q => ((ins ++ outs).map (·.1)).getD q (reg k (V.renumber q))) := by
        rw [QuantumCircuit.gates_trim, List.map_map, ← List.attach_map_val (l := V.gates)]
        exact List.map_congr_left fun g _ => congrArg (g.1.gate, List.ofFn ·) (funext fun j => same _)
      simp only [copy]
    | _ => rfl
  · obtain ⟨le', g', hg', j', e⟩ := kept hg j le
    simpa only [e, Function.comp] using placed g' hg' j' (e ▸ le')

variable [Enc G] [Letters G] {a o a' o' n : ℕ}

/-- The numbers of the wires when `U` is put in. -/
private def wire (E : HUnit a' o') (U : HUnit a o) := Hole.wires a' o' _ ∘ U.wire' (w := E.w) (r := E.r)

private theorem wire_injective (E : HUnit a' o') (U : HUnit a o) : (wire E U).Injective :=
  (Hole.wires ..).injective.comp HUnit.wire'_injective

/-- The gates that take the place of the gate `g` of `E` when `U` is put in. -/
private def listing (G : Type) [Gates G] [Spelling G] (E : HUnit a' o') (U : HUnit a o)
    (g : HGate (Fin a' ⊕ Fin o' ⊕ Fin E.w) (Fin E.r)) : List (G × List ℕ) :=
  (U.piece g).unroll.flatMap fun g' => ((g'.map (wire E U) finProdFinEquiv).placed G).map (listed Fin.val)

private theorem listed_fill (E : HUnit a' o') (U : HUnit a o) :
    ((E.fill U).placed G).map (listed Fin.val) = E.gates.unroll.flatMap (listing G E U) := by
  simp only [HUnit.placed, HUnit.fill, HCirc.unroll_on, HCirc.unroll_fill, List.flatMap_map, List.flatMap_assoc,
    List.map_flatMap, HGate.map_map]
  rfl

private theorem listed_map {m : ℕ} {ρ σ : Type} {e : Fin n → Fin m} (he : e.Injective) (f : ρ → σ)
    (g : HGate (Fin n) ρ) : ((g.map e f).placed G).map (listed Fin.val) = (g.placed G).map (listed (Fin.val ∘ e)) :=
  by cases g <;> first | exact (congrArg _ (Letters.placed_map he _)).trans List.map_map | rfl

/-- A gate on visible wires stands as it is. -/
private theorem listing_visible {E : HUnit a' o'} {U : HUnit a o} {g} (h : g.regs = []) : listing G E U g =
    ((g.map (Hole.wires a' o' E.w) id).placed G).map (listed Fin.val) := by
  let e := Hole.wires a' o' E.w
  let up : Fin (a' + o' + E.w) → _ := wire E U ∘ .inl ∘ e.symm
  have inj : up.Injective := (wire_injective E U).comp (Sum.inl_injective.comp e.symm.injective)
  have same : Fin.val ∘ up = Fin.val ∘ id := funext fun q => by
    obtain ⟨_ | _ | _, rfl⟩ := e.surjective q <;> simp only [up, Function.comp, Equiv.symm_apply_apply] <;> rfl
  obtain ⟨g, rfl⟩ : ∃ g₀ : HGate _ Empty, g = g₀.map id Empty.elim := by
    rcases g with g | _ <;> try cases h
    exact ⟨.gate g, by cases g <;> simp [HGate.map, Gate.map]⟩
  have moved := listed_map (G := G) inj (σ := Fin (E.r * U.r)) Empty.elim (g.map e id)
  rw [same, ← listed_map Function.injective_id (σ := Fin E.r) Empty.elim] at moved
  refine .trans ?_ (moved.trans ?_)
  all_goals rcases g with (_ | _ | _) | ⟨_, _, _, ⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨_, _, ⟨⟩⟩ <;>
    simp [listing, HUnit.piece, HGate.map, Gate.map, up, e, Function.comp_def]

/-- The gate `g` is written as it stands, and its inverse as `Letters.inv g`. -/
@[expose] def Kept (g : G) : Prop := ∀ ⦃n⦄ (q : Fin (Gates.arity g) → Fin n) hq (ν : Fin n → ℕ) (b : Bool),
  let l := (⟨g, q, hq⟩ : Placed n G).hgates (ρ := Fin 0)
  ((bif b then l.reverse.flatMap HGate.inv else l).flatMap fun h => (h.placed G).map (listed ν)) =
    [(bif b then Letters.inv g else g, .ofFn (ν ∘ q))]

theorem Kept.of_foreign {g : G} (foreign : Letters.own g = none) : Kept g := fun n q hq ν b => by
  have gate : (⟨g, q, hq⟩ : Placed n G).hgates (ρ := Fin 0) = [.gate (.ext (Gates.foreign g) false
      ((Hole.controls (Gates.control g)).map q) ((Hole.others (Gates.control g)).map q))] := by
    change (Letters.gates _).map _ = _
    rw [Letters.gates, foreign]; rfl
  have one (b) : ((HGate.gate (ρ := Fin 0) (.ext (Gates.foreign g) b ((Hole.controls (Gates.control g)).map q)
      ((Hole.others (Gates.control g)).map q))).placed G).map (listed ν) =
      [(bif b then Letters.inv g else g, .ofFn (ν ∘ q))] := by
    have arity : Gates.arity (bif b then Letters.inv g else g) = Gates.arity g := by
      cases b
      exacts [rfl, (Letters.is_inv foreign).1]
    have := congrArg (List.map (Prod.map id (List.map ν))) (Placed.listed_on arity hq)
    refine (congrArg _ (Letters.placed_foreign foreign b q)).trans ?_
    simpa [listed, Function.comp_def] using this
  cases b <;> simp [gate, HGate.inv, Gate.inv, one]

/-- A copy of the gates `l` or of their inverse, on the wires `e`. -/
private theorem listed_copy {N : ℕ} {ρ : Type} (l : List (Placed n G)) (kept : ∀ p ∈ l, Kept p.gate) {e : Fin n → Fin N}
    (he : e.Injective) (f : Fin 0 → ρ) (b : Bool) :
    ((bif b then (l.flatMap Placed.hgates).reverse.flatMap HGate.inv else l.flatMap Placed.hgates).flatMap fun g =>
      ((g.map e f).placed G).map (listed Fin.val)) =
      let copy := l.map (listed (Fin.val ∘ e))
      bif b then copy.reverse.map (Prod.map Letters.inv id) else copy := by
  simp only [listed_map (G := G) he]
  induction l with
  | nil => cases b <;> rfl
  | cons p l ih =>
    have first := kept p (.head _) p.qubit p.distinct (Fin.val ∘ e) b
    replace ih := ih fun p hp => kept p (.tail _ hp)
    cases b <;> simp only [Bool.cond_true, Bool.cond_false] at first ih ⊢ <;>
      simp [List.flatMap_append, first, ih, listed]

/-- A call is replaced by a copy. -/
private theorem listing_call {E : HUnit a' o'} {V : QuantumCircuit G}
    (kept : ∀ p ∈ V.gates, Kept p.gate) {b ins outs k}
    (wf : Gate.Ports V.inputQubits V.outputQubits ins outs) : listing G E V.unit (.call b ins outs k) =
      let copy := V.gates.map (listed fun q => ((ins.map (Hole.wires ..) ++ outs.map (Hole.wires ..)).map (·.1)).getD q
        (a' + o' + (E.w + (q - (V.inputQubits + V.outputQubits) + (V.otherQubits + (V.otherQubits + 1)) * k))))
      bif b then copy.reverse.map (Prod.map Letters.inv id) else copy := by
  let e := (wire E V.unit ∘ V.unit.place ins outs k) ∘ (Hole.wires V.inputQubits V.outputQubits V.otherQubits).symm
  have numbers : Fin.val ∘ e = fun q : Fin _ => ((ins.map (Hole.wires ..) ++ outs.map (Hole.wires ..)).map (·.1)).getD q
      (a' + o' + (E.w + (q - (V.inputQubits + V.outputQubits) + (V.otherQubits + (V.otherQubits + 1)) * k))) :=
        funext fun q => by
    obtain ⟨q, rfl⟩ := (Hole.wires V.inputQubits V.outputQubits V.otherQubits).surjective q
    refine (congrArg (fun i => (wire E V.unit (V.unit.place ins outs k i) : ℕ)) (Equiv.symm_apply_apply ..)).trans ?_
    have visible i : (wire E V.unit (.inl i) : ℕ) = Hole.wires a' o' E.w i := by rcases i with _ | _ | _ <;> rfl
    obtain ⟨ha, ho, -⟩ := wf
    rcases q with q | q | q
    · change _ = List.getD _ q _
      simp [HUnit.place, ha, List.getElem?_append_left]
      exact visible _
    · change _ = List.getD _ (V.inputQubits + q) _
      simp [HUnit.place, ha, ho]
      exact visible _
    · change _ = List.getD _ (V.inputQubits + V.outputQubits + q)
        (_ + (_ + (V.inputQubits + V.outputQubits + q - _ + _)))
      rw [List.getD_eq_default _ _ (by simp; omega), Nat.add_sub_cancel_left]
      rfl
  have copy := listed_copy V.gates kept (e := e)
    (((wire_injective ..).comp (HUnit.place_injective wf)).comp (Equiv.injective _))
    (fun j => finProdFinEquiv (k, j)) b
  rw [← numbers, ← copy]
  have inv_map (g : HGate _ (Fin 0)) : (g.map (Hole.wires V.inputQubits V.outputQubits V.otherQubits).symm id).inv =
      g.inv.map (HGate.map (Hole.wires ..).symm id) := by rcases g with (_ | _ | _) | _ | _ | _ <;> rfl
  have gates : (bif b then V.unit.gates.adj else V.unit.gates).unroll = List.map (HGate.map (Hole.wires ..).symm id)
      (bif b then (V.gates.flatMap Placed.hgates).reverse.flatMap HGate.inv else V.gates.flatMap Placed.hgates) := by
    have : V.unit.gates.unroll = _ := (HCirc.unroll_on ..).trans (congrArg _ HCirc.unroll_of)
    cases b
    · exact this
    · refine HCirc.unroll_adj.trans ?_
      rw [this, ← List.map_reverse]
      exact (List.flatMap_map ..).trans ((List.flatMap_congr fun g _ => inv_map g).trans List.map_flatMap.symm)
  simp only [listing, HUnit.piece, HCirc.unroll_on, gates]
  refine (List.flatMap_map ..).trans ((List.flatMap_map ..).trans (List.flatMap_congr fun g _ => ?_))
  exact congrArg (fun g => (HGate.placed g G).map _) ((congrArg _ (HGate.map_map ..)).trans (HGate.map_map ..))

/-- The gates for a step of the template of `E` when the registers have `n` qubits. -/
private def spelt (G : Type) [Gates G] [Spelling G] (E : HUnit a' o') (n : ℕ) :
    Template.Step (a' + o' + E.w) E.r G → List (G × List ℕ)
  | .zero k t => listing G E (⟨n, 0, []⟩ : HUnit 0 0) (.zero k ((Hole.wires ..).symm t))
  | .swap c k k' => listing G E (⟨n, 0, []⟩ : HUnit 0 0) (.swap ((Hole.wires ..).symm c) k k')
  | _ => []

/-- NOT, CNOT and Toffoli gates of a template are written as such gates of `G`. -/
private theorem flips_ccx [HMode] [Phase] {N : ℕ} {ρ : Type} {l : List (List (Fin N) × Fin N)}
    (wf : ∀ g ∈ l, (HGate.ccx g.1 g.2 : HGate _ ρ).WF 0 0) :
    Flips (l.flatMap fun g => ((HGate.ccx g.1 g.2 : HGate _ ρ).placed G).map (listed Fin.val))
      (l.map fun g => (g.1 ++ [g.2]).map Fin.val) := by
  have one (g) (hg : g ∈ l) : ∃ γ ∈ [Crypto.Gate.x, .cnot, .ccx], ∃ g' : G, Letters.letter γ = some g' ∧
      ((HGate.ccx g.1 g.2 : HGate _ ρ).placed G).map (listed Fin.val) = [(g', (g.1 ++ [g.2]).map Fin.val)] := by
    obtain ⟨cs, t⟩ := g
    obtain ⟨short, nodup, off⟩ := wf _ hg
    have distinct : (cs ++ [t]).Nodup := by simp [List.nodup_append, nodup]; exact fun a ha e => off (e ▸ ha)
    obtain ⟨γ, mem, len, native⟩ : ∃ γ ∈ [Crypto.Gate.x, .cnot, .ccx], (cs ++ [t]).length = Gates.arity γ ∧
        (Gate.ccx cs t).placed = Placed.on γ (cs ++ [t]) := by
      have none (γ : Crypto.Gate) (ne : (cs ++ [t]).length ≠ Gates.arity γ) : Placed.on γ (cs ++ [t]) = [] :=
        dite_eq_right fun e => ne e.1
      change ∃ γ ∈ _, _ ∧ Placed.on _ _ ++ Placed.on _ _ ++ Placed.on _ _ = _
      rcases cs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · exact ⟨.x, by simp, rfl, by rw [none .cnot (by simp [Gates.arity, Crypto.Gate.numQubits]),
          none .ccx (by simp [Gates.arity, Crypto.Gate.numQubits]), List.append_nil, List.append_nil]⟩
      · exact ⟨.cnot, by simp, rfl, by rw [none .x (by simp [Gates.arity, Crypto.Gate.numQubits]),
          none .ccx (by simp [Gates.arity, Crypto.Gate.numQubits]), List.append_nil, List.nil_append]⟩
      · exact ⟨.ccx, by simp, rfl, by rw [none .x (by simp [Gates.arity, Crypto.Gate.numQubits]),
          none .cnot (by simp [Gates.arity, Crypto.Gate.numQubits]), List.nil_append, List.nil_append]⟩
      · simp at short
    obtain ⟨g', letter⟩ := Option.isSome_iff_exists.1 (Letters.basic (G := G) γ (.tail _ mem))
    have arity := (Letters.is_letter letter).1.trans len.symm
    refine ⟨γ, mem, g', letter, ?_⟩
    change List.map _ (List.flatMap _ _) = _
    rw [native, Placed.on, dite_eq_left ⟨len, distinct⟩, List.flatMap_singleton, letter]
    have same : List.ofFn (fun j : Fin (Gates.arity γ) => (cs ++ [t]).get (j.cast len.symm)) = cs ++ [t] :=
      List.ext_getElem (by simp [← len]) (by simp)
    simp only [Option.toList, List.flatMap_singleton, same]
    rw [Placed.on, dite_eq_left ⟨arity.symm, distinct⟩]
    exact congrArg (fun qs => [(g', qs)]) (List.ext_getElem (by simp [arity]) fun i _ _ => by
      simp only [List.getElem_ofFn, List.getElem_map]; rfl)
  refine ⟨?_, fun p hp => ?_⟩
  · rw [List.map_flatMap, List.map_eq_flatMap]
    exact List.flatMap_congr fun g hg => have ⟨_, _, _, _, e⟩ := one g hg; by rw [e]; rfl
  · obtain ⟨g, hg, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨γ, mem, g', letter, e⟩ := one g hg
    obtain rfl := List.mem_singleton.1 (e ▸ hp)
    exact ⟨γ, mem, (Letters.is_letter letter).imp fun _ h => h.2⟩

/-- The gates for a test or an exchange. -/
private theorem flips_spelt [HMode] [Phase] {E : HUnit a' o'} {g : HGate _ (Fin E.r)} (wf : g.WF a o) :
    ∀ s ∈ (g.map (Hole.wires a' o' E.w) id).steps, Flips (spelt G E n s)
      (flipsOf n (fun k p => a' + o' + (E.w + (p + (n + (n + 1)) * k))) s) := by
  let U : HUnit 0 0 := ⟨n, 0, []⟩
  have key {g : HGate _ (Fin E.r)} (wf : g.WF 0 0) {l : List (List _ × _)}
      (e : U.piece g = .of (l.map fun p => .ccx p.1 p.2)) :
      Flips (listing G E U g) (l.map fun p => (p.1 ++ [p.2]).map fun i => (wire E U i : ℕ)) := by
    have valid := (HUnit.wf_piece wf (T := U) (a := 0) (o := 0) ⟨nofun, nofun⟩).on (wire_injective E U)
      finProdFinEquiv.injective
    have written := flips_ccx (G := G) (ρ := Fin (E.r * U.r)) (l := l.map (Prod.map (List.map (wire E U)) (wire E U)))
      (List.forall_mem_map.2 fun p hp => valid.unroll _ (by
        rw [HCirc.unroll_on, e, HCirc.unroll_of]
        exact List.mem_map.2 ⟨_, List.mem_map_of_mem hp, rfl⟩))
    rw [listing, e, HCirc.unroll_of, List.flatMap_map]
    simpa only [List.flatMap_map, List.map_map, Function.comp_def, Prod.map, List.map_append, List.map_cons,
      List.map_nil, HGate.map, Gate.map] using written
  have visible i : (wire E U (.inl i) : ℕ) = Hole.wires a' o' E.w i := by rcases i with _ | _ | _ <;> rfl
  cases g with
  | zero k t =>
    rintro _ (_ | ⟨_, ⟨⟩⟩)
    let ι := (Fin a' ⊕ Fin o' ⊕ Fin E.w) ⊕ Fin E.r × U.Hid
    let test : List (List ι × ι) := ([], .inr (k, .inr 0)) :: (List.finRange n).flatMap fun p =>
      [([.inr (k, .inr p.castSucc)], .inr (k, .inr p.succ)),
        ([.inr (k, .inr p.castSucc), .inr (k, .inl p)], .inr (k, .inr p.succ))]
    have same := key (g := .zero k t) wf (l := test ++ ([.inr (k, .inr (.last _))], .inl t) :: test.reverse)
      (by simp [HUnit.piece, HUnit.tests, test, HGate.map, List.map_flatMap, U])
    have numbers : test.map (fun p => (p.1 ++ [p.2]).map fun i => (wire E U i : ℕ)) =
        [a' + o' + (E.w + (n + (n + (n + 1)) * k))] :: (List.range n).flatMap fun p =>
          [[a' + o' + (E.w + (n + p + (n + (n + 1)) * k)), a' + o' + (E.w + (n + p + 1 + (n + (n + 1)) * k))],
            [a' + o' + (E.w + (n + p + (n + (n + 1)) * k)), a' + o' + (E.w + (p + (n + (n + 1)) * k)),
              a' + o' + (E.w + (n + p + 1 + (n + (n + 1)) * k))]] := by
      rw [List.map_cons, List.map_flatMap, ← List.map_coe_finRange_eq_range, List.flatMap_map]
      rfl
    rw [List.map_append, numbers, List.map_cons, List.map_reverse, numbers] at same
    simp only [spelt, flipsOf, Equiv.symm_apply_apply, id, ← visible]
    exact same
  | swap c k k' =>
    rintro _ (_ | ⟨_, ⟨⟩⟩)
    have same := key (g := .swap c k k') wf (l := (List.finRange n).flatMap fun p =>
      [([.inr (k', .inl p)], .inr (k, .inl p)), ([.inl c, .inr (k, .inl p)], .inr (k', .inl p)),
        ([.inr (k', .inl p)], .inr (k, .inl p))]) (by simp [HUnit.piece, List.map_flatMap, U])
    rw [List.map_flatMap] at same
    simp only [spelt, flipsOf, Equiv.symm_apply_apply, id, ← visible, ← List.map_coe_finRange_eq_range,
      List.flatMap_map]
    exact same
  | call =>
    rintro _ (_ | ⟨_, ⟨⟩⟩)
    exact ⟨rfl, nofun⟩
  | _ =>
    intro s hs
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hs
    exact ⟨rfl, nofun⟩

/-- The circuit is the template with copies of `V` on consecutive registers; the gates for tests and exchanges depend
only on the number of further qubits of `V`. -/
theorem exists_copiedAt (E : HUnit a' o') : ∃ Z : ℕ → _, ∀ V : QuantumCircuit G, (∀ p ∈ V.gates, Kept p.gate) →
    ∀ [HMode] [Phase], E.WF V.inputQubits V.outputQubits →
    CopiedAt (E.job.written G) V ((E.fill V.unit).bare G) (Z V.otherQubits) Letters.inv fun k q =>
      a' + o' + (E.w + (q - (V.inputQubits + V.outputQubits) + (V.otherQubits + (V.otherQubits + 1)) * k)) := by
  refine ⟨spelt G E, fun V kept _ _ h =>
    ⟨fun k q => Nat.add_le_add_left (Nat.le_add_right ..) _, injOn_registers V _ _, ?gates, V.otherQubits,
      fun k p => a' + o' + (E.w + (p + (V.otherQubits + (V.otherQubits + 1)) * k)),
      (· - (V.inputQubits + V.outputQubits)),
      fun k q => Nat.add_le_add_left (Nat.le_add_right ..) _, injOn_cells ..,
      fun g _ j le => ⟨Nat.sub_lt_left_of_lt_add le (g.qubit j).2, fun _ => rfl⟩, fun s hs => ?tests⟩⟩
  case tests =>
    rw [HJob.steps_written] at hs
    obtain ⟨_, mem, hs⟩ := List.mem_flatMap.1 hs
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (HCirc.unroll_on .. ▸ mem)
    exact flips_spelt (h.wf.unroll _ hg) s hs
  rw [HUnit.gates_bare, listed_fill, HJob.steps_written]
  refine .trans (List.flatMap_congr fun g hg => ?_)
    ((congrArg _ (congrArg _ (HCirc.unroll_on ..))).trans (List.flatMap_assoc.trans (List.flatMap_map ..))).symm
  cases g with
  | call b ins outs k =>
    exact (listing_call (b := b) (k := k) kept (h.wf.unroll _ hg).2).trans (List.flatMap_singleton ..).symm
  | zero | swap => simp [HGate.map, HGate.steps, spelt]; rfl
  | _ => exact (listing_visible rfl).trans (.symm ((List.flatMap_map ..).trans List.map_eq_flatMap.symm))

variable (foreign : ∀ g : G, Letters.own g = none)
include foreign

theorem inverseGates : InverseGates (G := G) Letters.inv := fun g => (Letters.is_inv (foreign g)).imp fun _ h => h.2

/-- The circuit of a unit is its template with copies of `V`; the gates for tests and exchanges depend only on the
number of qubits of `V` that are used. -/
theorem exists_copied (T : HUnit a' o') :
    ∃ Z : ℕ → _, ∀ V : QuantumCircuit G, ∀ [HMode] [Phase], T.WF V.inputQubits V.outputQubits →
    Copied (T.template G) V (T.circuit V.trim) (Z V.usedCount) :=
  (exists_copiedAt T.expand).imp fun _ copied V _ _ h =>
    ⟨_, _, inverseGates foreign, (copied V.trim (fun _ _ => .of_foreign (foreign _)) h.expand).of_trim h.template⟩

/-- The same with all qubits of `V`. -/
theorem exists_copied_whole (T : HUnit a' o') (V : QuantumCircuit G) [HMode] [Phase]
    (h : T.WF V.inputQubits V.outputQubits) :
    ∃ Z, Copied (T.template G) V (T.circuit V) Z :=
  have ⟨_, copied⟩ := exists_copiedAt (G := G) T.expand
  ⟨_, _, _, inverseGates foreign, copied V (fun _ _ => .of_foreign (foreign _)) h.expand⟩

/-- The same for two subroutines: copies of `C` and `D` on consecutive registers. -/
theorem copied_marked [mode : HMode] [Phase] {S : HUnit a' o'} {C D : QuantumCircuit G}
    (wf : S.WF (mode := mode.both) (C.inputQubits + D.inputQubits) (C.outputQubits + D.outputQubits)) :
    (S.job.marked G).Copied C D (((C.left D).fillTwo (C.right D) S).bare G) := by
  let n := C.otherQubits + D.otherQubits
  have gates g (hg : g ∈ S.gates.unroll) : g.first.WF _ _ := ((wf.wf (mode := mode.both)).unroll g hg).first
  refine ⟨Letters.inv, fun k p => a' + o' + (S.w + (p + (n + (n + 1)) * k)), spelt G S n, inverseGates foreign,
    fun k q => Nat.add_le_add_left (Nat.le_add_right ..) _, injOn_cells .., fun s hs => ?_, ?_⟩
  · obtain ⟨_, mem, hs⟩ := List.mem_flatMap.1 hs
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (HCirc.unroll_on .. ▸ mem)
    obtain ⟨s, step, rfl⟩ := List.mem_map.1 hs
    exact flips_spelt (gates g hg) s (by cases g <;> exact step)
  have written : (((C.left D).fillTwo (C.right D) S).placed G).map (listed Fin.val) =
      S.gates.unroll.flatMap fun g => listing G S (C.beside D g.second).unit g.first := by
    refine (congrArg (fun l => (List.flatMap _ l).map _)
      ((HCirc.unroll_on ..).trans (congrArg _ HCirc.unroll_flatMap))).trans ?_
    simp only [List.flatMap_map, List.flatMap_assoc, List.map_flatMap]
    refine List.flatMap_congr fun g _ => .trans (List.flatMap_congr fun _ _ => ?_)
      (congrArg (fun l => listing G S ⟨n, 0, l⟩ g.first) (QuantumCircuit.unit_beside g.second).symm)
    exact congrArg (fun g => (HGate.placed g G).map _) (HGate.map_map ..)
  rw [HUnit.gates_bare, written]
  refine .trans (List.flatMap_congr fun g hg => ?_)
    ((congrArg _ (congrArg _ (HCirc.unroll_on ..))).trans (List.flatMap_assoc.trans (List.flatMap_map ..))).symm
  cases g with
  | call =>
    exact (listing_call (fun _ _ => .of_foreign (foreign _)) (gates _ hg).2).trans (List.flatMap_singleton ..).symm
  | zero | swap =>
    refine .trans ?_ (List.flatMap_singleton ..).symm
    simp only [spelt, Equiv.symm_apply_apply]
    rfl
  | _ =>
    refine (listing_visible rfl).trans (.symm ((List.flatMap_map ..).trans ((List.flatMap_map ..).trans ?_)))
    exact List.map_eq_flatMap.symm

end QL.P03

/-! ## It is a circuit of the construction that the unit carries out -/

namespace QL

open Common

variable {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] {a' o' : ℕ} {T : HUnit a' o'} {V : QuantumCircuit G}
  {B : Construction}

section
variable [Spelling G] {E : HEnv} [Spelling.Sound G E] [HMode] [Phase] [Hosts G] (hV : V.WellFormed)
  (wf : T.WF V.inputQubits V.outputQubits)
include hV wf

include E in
theorem HUnit.implements_circuit :
    (T.template G).Implements V (T.circuit V.trim).law := by
  obtain ⟨_, trim⟩ := QuantumCircuit.emb_trim (E := E) hV
  obtain ⟨_, fill⟩ := HUnit.emb_circuit (C := V.trim) wf hV.trim
  have template := HUnit.implements_template (G := G) hV wf
  refine ⟨template.fits, template.wf, template.reads, fun x y => (template.law x y).trans ?_⟩
  rw [(trim.unit wf).law x, ← fill.law x]
  exact congrArg (fun μ : PMF _ => (μ y).toReal)
    (QuantumCircuit.law_box (HUnit.WF.circuit (C := V.trim) wf hV.trim) x _)

theorem Builds.template [Among] (h : Builds V.inputQubits V.outputQubits B T) (env : Among.ok E := by trivial) :
    (T.template G).Builds V B a' o' :=
  have ⟨𝓢, _, carries, built⟩ :=
    h (.single (V.box hV V.blank E)) (Plug.ready_single (QuantumCircuit.plain_box hV E) env)
  ⟨𝓢, Plug.socket_single hV _ E ▸ built, carries.template wf⟩

end

theorem Builds.made [Enc G] [Letters G] [Gates.Equipped G] [HMode] [Phase] [Among] [Hosts G] (hV : V.WellFormed)
    (wf : T.WF V.inputQubits V.outputQubits) (h : Builds V.inputQubits V.outputQubits B T)
    (env : Among.ok (Letters.env G) := by trivial) :
    (T.circuit V.trim).Made B V :=
  have ⟨_, copied⟩ := P03.exists_copied Gates.Equipped.own T
  ⟨hV, _, _, copied V wf, HUnit.implements_circuit hV wf, fun _ hV' ins outs =>
    (ins ▸ outs ▸ h : Builds _ _ B T).template hV' (ins ▸ outs ▸ wf) env⟩

end QL
