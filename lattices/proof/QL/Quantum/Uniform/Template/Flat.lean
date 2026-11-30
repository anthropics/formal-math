/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Uniform.Template.Calls
import QL.Comb.Fun
public import QL.Quantum.Uniform.Template.Numbered

/-! # Uniform templates, stage by stage, as jobs and as units -/

public section

namespace QL

open QL.BinaryTree Function Hole

/-! ## The part of the hardware that a list uses -/

/-- A template that uses the wires `e i` and the registers `f k` only, the others being blank. -/
theorem Plug.Carries.inside {𝓑 : Plug} {a o : ℕ} {ι κ ρ σ Θ X : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]
    [DecidableEq σ] [Lined ι] [Lined κ] {D : HCirc ι ρ} {e : ι → κ} {f : ρ → σ} (he : e.Injective)
    (closed : Lined.Closed e) (hf : f.Injective) {A B : X → Type}
    {C : ∀ x, Staged (A x) (B x)} {lay : Layout (𝓑.Place Θ ι ρ) A} {lay' : Layout (𝓑.Place Θ ι ρ) B}
    (h : 𝓑.Carries a o False (D.on e f) C
      (fun u => (lay u).map fun y => (y.1, extend e y.2.1 fun _ => false, extend f y.2.2 fun _ => 𝓑.zero))
      fun u => (lay' u).map fun y => (y.1, extend e y.2.1 fun _ => false, extend f y.2.2 fun _ => 𝓑.zero)) :
    𝓑.Carries a o False D C lay lay' := by
  have hv : Injective fun p : (ι → Bool) × (ρ → 𝓑.W) => (extend e p.1 fun _ => false, extend f p.2 fun _ => 𝓑.zero) :=
    (extend_injective he _).prodMap (extend_injective hf _)
  rw [Carries, list_on, ← List.map_eq_flatMap] at h
  have small := Acts.restrict (O := 𝓑.acts a o ι ρ) hv (fun g => act_map_push (β := 𝓑.stage a o g.2) g.1 he hf _ _)
    (he.sumMap (hf.prodMap injective_id))
    (by rintro p (i | k) <;> simp [acts, he.extend_apply, hf.extend_apply]) ?_
    (fun _ row => Lined.Straight.comap row (he.sumMap (hf.prodMap injective_id)) closed.sumMap)
    (fun p p' near k => by simpa only [hf.extend_apply] using near (f k)) h
  · simpa [Carries, Option.bind_map, Acts.within, comp_def, partialInv_left hv] using small
  · rintro p (w | ⟨k, b⟩) off
    · exact extend_apply' p.1 (fun _ => false) w fun ⟨i, same⟩ => off ⟨.inl i, congrArg Sum.inl same⟩
    · exact (congrArg (𝓑.see · b) (extend_apply' p.2 (fun _ => 𝓑.zero) k fun ⟨i, same⟩ =>
        off ⟨.inr (i, b), by simp [same]⟩)).trans (𝓑.see_zero b)

/-! ## On numbered wires -/

private theorem closed_grid (B : UnaryNumber × UnaryNumber) : Lined.Closed (grid B) := .of <| by
  rintro d ⟨t, k⟩ j ⟨rfl, same⟩
  have place : B.2.n * (j / B.2.n) + (k + d) = j := same ▸ Nat.div_add_mod ..
  refine ⟨⟨B.2.n * (j / B.2.n) + k, by omega⟩, ?_, show j.1 = B.2.n * (j / B.2.n) + k + d by omega⟩
  obtain zero | pos := B.2.n.eq_zero_or_pos
  · simp [grid, zero]
  have lt : k < B.2.n := (Nat.le_add_right k d).trans_lt (same ▸ Nat.mod_lt _ pos)
  simp [grid, Nat.mul_add_div pos, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]

private theorem extend_grid {B : UnaryNumber × UnaryNumber} (hB : 3 ≤ rows B) {y x w : BinaryTree}
    (hy : 2 * y.size ≤ B.2.n) (hx : 2 * x.size ≤ B.2.n) (hw : 2 * w.size ≤ B.2.n) :
    extend (grid B) (lay (tapes [y, x, w]) ∘ grid B) (fun _ => false) = lay (tapes [y, x, w]) := by
  refine (grid_injective B).extend_eq (fun _ => rfl) fun ⟨t, k⟩ off => ?_
  have out {v : BinaryTree} (hv : 2 * v.size ≤ B.2.n) (ht : t < rows B) : v.prefixCode.getD k false = false := by
    have : B.2.n ≤ k := by_contra fun c => off _ (grid_mk ht (by omega)).2
    have := length_prefixCode v
    simp [show v.prefixCode.length ≤ k by omega]
  rcases t with _ | _ | _ | t
  exacts [out hy (by omega), out hx (by omega), out hw (by omega), by cases k <;> rfl]

theorem Plug.put_slot {𝓑 : Plug} {r : ℕ} (g : 𝓑.Regs r) (h) : (fun k : Fin r => 𝓑.put g h ⟨k⟩) = 𝓑.emb ∘ g :=
  funext fun _ => UnaryNumber.mk_fin_injective.extend_apply ..

/-- The wires of the second tape read the input; all others are blank. -/
private def seedLoad (B : UnaryNumber × UnaryNumber) : List (ℕ × Fin (area B + area B) × Fin (area B + area B)) :=
  (List.finRange (area B)).map fun k : Fin _ =>
    (k.1 % B.2.n, if k.1 / B.2.n = 1 then k.castAdd _ else k.natAdd _, k.natAdd _)

private theorem map_seedLoad (B : UnaryNumber × UnaryNumber) (x : BinaryTree) :
    ((seedLoad B).map fun c => bif x.prefixCode.getD c.1 false then c.2.1 else c.2.2) = rails (seed B x) := by
  refine (List.map_map ..).trans (List.map_congr_left fun k _ => ?_)
  simp only [Function.comp_apply, seed, lay]
  generalize (k : ℕ) / B.2.n = t
  rcases t with _ | _ | t
  · simp [show tapes [nil, x] 0 = nil from rfl, getD_prefixCode_nil, -List.getD_eq_getElem?_getD]
  · rfl
  · simp [show tapes [nil, x] (t + 1 + 1) = nil from rfl, getD_prefixCode_nil, -List.getD_eq_getElem?_getD]

variable [HMode] [Phase] [Among] {Q : QCtx} {a o N c r : Q.par.ι → ℕ} {Y : Q.all.ι → Type} [∀ j, Enc (Y j)]
  {P : ∀ j, Y j → Prop} {R : ∀ (𝓑 : Plug) j, Caller 𝓑.T (r (Q.π j)) (Y j)} {tight : Tally}

/-- Three tapes hold trees of size at most `b`; the others are blank. -/
private def Narrow (b : ℕ) (t : ℕ → BinaryTree) :
    Prop := ∃ y x w, t = tapes [y, x, w] ∧ y.size ≤ b ∧ x.size ≤ b ∧ w.size ≤ b

/-- The template on numbered wires, which contain the first three tapes. -/
private theorem HStaging.numbered {A B : Plug → Q.all.ι → Type}
    {C : ∀ 𝓑 j, Staged (A 𝓑 j × 𝓑.Regs (r (Q.π j))) (B 𝓑 j × 𝓑.Regs (r (Q.π j)))} {T : ∀ 𝓑, Contents (A 𝓑)}
    {T' : ∀ 𝓑, Contents (B 𝓑)}
    (h : HStaging Q.par False a o (fun i => N i + 1) c r (fun _ => Q.π) (fun _ => Q.all.inp) C T T' tight)
    (hQ : Q.Ok) (hr : PolyU Q.par r) {b : Q.par.ι → ℕ} (hb : PBd Q.par b)
    (src : ∀ 𝓑 j u, ∀ t ∈ T 𝓑 j u, Narrow (b (Q.π j)) t) (tgt : ∀ 𝓑 j u, ∀ t ∈ T' 𝓑 j u, Narrow (b (Q.π j)) t) :
    ∃ (B : Q.par.ι → UnaryNumber × UnaryNumber) (D : ∀ i, HCirc (Fin (area (B i))) (Fin (r i))),
      Poly Q.par B ∧ HFlat Q.par a o N c r (fun i => area (B i)) D ∧ (∀ i, (c i, (D i).tally lastRegister) ∈ tight) ∧
      (∀ i, 3 ≤ rows (B i) ∧ 2 * b i ≤ (B i).2.n) ∧
      ∀ (𝓑 : Plug) i, 𝓑.Good (a i) (o i) → ∀ (X Θ : Type) (ψ : X → Q.all.ι) (θ : X → Θ), (∀ x, Q.π (ψ x) = i) →
        θ.Injective → 𝓑.Carries (a i) (o i) False (D i) (fun x => C 𝓑 (ψ x))
          (fun p => (T 𝓑 _ p.2.1).map fun t =>
            (θ p.1, lay t ∘ grid (B i), fun k => 𝓑.put p.2.2 (fun _ => 𝓑.zero) ⟨k⟩))
          fun p => (T' 𝓑 _ p.2.1).map fun t =>
            (θ p.1, lay t ∘ grid (B i), fun k => 𝓑.put p.2.2 (fun _ => 𝓑.zero) ⟨k⟩) := by
  obtain ⟨E, ⟨⟨hE, ⟨m, hm, cost⟩, wf, calls, regs, _, _, hT, hP, box⟩, counted⟩, run⟩ := h.exists_carries
  obtain ⟨R, hR, leR⟩ := hQ.unary _ (hT.add (.const 3))
  obtain ⟨S, hS, leS⟩ := hQ.unary _ ((hP.add ((PBd.const 2).mul hb)).add (.const 2))
  let B i : UnaryNumber × UnaryNumber := (⟨R i * S i⟩, ⟨S i⟩)
  have hB : Poly Q.par B := (hR.un_mul hS).mk hS
  have full i : R i = rows (B i) := (Nat.mul_div_cancel _ (two_pos.trans_le ((Nat.le_add_left ..).trans (leS i)))).symm
  choose D hD using fun i => HCirc.exists_grid (C := E i) (B := B i) (fun b hb x hx w hw => (box i b hb x hx w hw).imp
    (·.trans_lt (((Nat.lt_add_of_pos_right three_pos).trans_le (leR i)).trans_eq (full i)))
    (·.trans_lt (((Nat.le_add_right ..).trans_lt (Nat.lt_add_of_pos_right two_pos)).trans_le (leS i)))) (regs i)
  have three i : 3 ≤ rows (B i) := ((Nat.le_add_left ..).trans (leR i)).trans_eq (full i)
  have wide i : 2 * b i ≤ S i := ((Nat.le_add_left ..).trans (Nat.le_add_right ..)).trans (leS i)
  refine ⟨B, D, hB, ⟨hB.hole_area, hr,
    (hE.hcirc_on (e := fun i w => UnaryNumber.mk (S i * w.tape + w.pos)) (f := fun _ k => k)
      (by poly) .var).congr fun i => ?_,
    ⟨m, hm, fun i => (HCirc.cost_on ..).symm.trans_le (hD i ▸ cost i)⟩, fun i => .of_on (hD i ▸ wf i),
    fun i => (HCirc.calls_on ..).symm.trans_le (hD i ▸ calls i)⟩,
    fun i => by simpa only [← hD i, HCirc.tally_on] using! counted i, fun i => ⟨three i, wide i⟩,
    fun 𝓑 i good X Θ ψ θ hi inj => ?_⟩
  · rw [← hD, HCirc.on_on]
    simp only [grid, B, Nat.div_add_mod]
  · refine .inside (grid_injective _) (closed_grid _) UnaryNumber.mk_fin_injective ?_
    have registers x (g : 𝓑.Regs (r (Q.π (ψ x)))) : extend (fun k : Fin (r i) => UnaryNumber.mk k)
        (fun k => 𝓑.put g (fun _ => 𝓑.zero) ⟨k⟩) (fun _ => 𝓑.zero) = 𝓑.put g fun _ => 𝓑.zero := by
      obtain rfl := hi x
      simp only [Plug.put, UnaryNumber.mk_fin_injective.extend_apply]
    have inside {t} (ht : Narrow (b i) t) : extend (grid (B i)) (lay t ∘ grid (B i)) (fun _ => false) = lay t := by
      obtain ⟨y, x, w, rfl, hy, hx, hw⟩ := ht
      have double {k} (hk : k ≤ b i) : 2 * k ≤ S i := (Nat.mul_le_mul_left 2 hk).trans (wide i)
      exact extend_grid (three i) (double hy) (double hx) (double hw)
    rw [hD]
    convert run 𝓑 i good X Θ ψ θ (fun _ _ => 𝓑.zero) hi fun _ _ e => inj (Prod.mk.inj e).2 using 2 with p p
    all_goals
      simp only [Plug.places, Option.map_map]
      refine Option.map_congr fun t ht => ?_
    · simp only [Function.comp_apply, registers, inside (hi p.1 ▸ src 𝓑 _ _ t ht)]
    · simp only [Function.comp_apply, registers, inside (hi p.1 ▸ tgt 𝓑 _ _ t ht)]

/-- The template on numbered wires; at the end they hold `bits v`, where `v` is the code, and the output stands
first. -/
theorem HCalls.flat (h : HCalls Q a o N c r P R tight) :
    ∃ (B : Q.par.ι → UnaryNumber × UnaryNumber) (D : ∀ i, HCirc (Fin (area (B i))) (Fin (r i)))
    (τ : Codes fun 𝓑 j => (R 𝓑 j).T)
      (bits : ∀ i, Q.all.ι → BinaryTree → Fin (area (B i)) → Bool),
      Poly Q.par B ∧ HFlat Q.par a o N c r (fun i => area (B i)) D ∧ (∀ i, (c i, (D i).tally lastRegister) ∈ tight) ∧
      (∀ 𝓑 j t v, τ 𝓑 j t = some v → (enc ((R 𝓑 j).out t)).prefixCode <+: .ofFn (bits (Q.π j) j v) ∧
        P j ((R 𝓑 j).out t)) ∧
      ∀ (𝓑 : Plug) i, 𝓑.Good (a i) (o i) → ∀ (X Θ : Type) (ψ : X → Q.all.ι) (θ : X → Θ), (∀ x, Q.π (ψ x) = i) →
        θ.Injective → 𝓑.Carries (a i) (o i) False (D i) (fun x => (R 𝓑 (ψ x)).circuit)
          (fun p => some (θ p.1, seed (B i) (Q.all.inp (ψ p.1)), fun k => 𝓑.put p.2.2 (fun _ => 𝓑.zero) ⟨k⟩))
          fun p => (τ 𝓑 _ p.2.1).map fun v =>
            (θ p.1, bits i (ψ p.1) v, fun k => 𝓑.put p.2.2 (fun _ => 𝓑.zero) ⟨k⟩) := by
  obtain ⟨τ, built, leads⟩ := h.built
  have hQ := built.ok
  have ok := hQ.ext built.tgt.small
  have inp : PolyT (Q.ext _ _).all _ := ⟨.inp, ok.inp⟩
  have first : Moves (Q.ext (fun _ => BinaryTree) fun j v => ∃ 𝓑 u, τ 𝓑 j u = some v) id
      (fun p => tapes [nil, Q.all.inp p.1, p.2.1])
      fun p => tapes [p.2.1.hd, Q.all.inp p.1, p.2.1] :=
    .write ok (s := 1) (s' := 2) (t := 0) nofun nofun (fun _ => rfl) inp.tl.hd ok.inp fun _ => by tapes_rfl
  have apart {T : Plug → Q.all.ι → Type} {σ : Codes T} (inj : ∀ 𝓑 j, Apart (σ 𝓑 j)) (y : BinaryTree → BinaryTree) :=
    Codes.apart_on (key := fun _ => Q.all.inp) (t := fun _ j v => tapes [y v, Q.all.inp j, v]) inj
      (fun _ _ _ _ _ e => congrFun e 1) fun _ _ _ _ e => congrFun e 2
  have moved := (built.built.onTapes (s := 1) (t := 2) (by simp) (key' := fun _ => Q.all.inp) (S := fun _ _ _ => nil)
    fun _ _ _ e _ => e).contents (T₀ := Codes.on (.when ⊤) fun _ j v => tapes [nil, Q.all.inp j, v])
    (T₁ := τ.on fun _ j v => tapes [nil, Q.all.inp j, v])
    (fun _ _ _ => (Option.map_map ..).trans (congrArg (Option.map · _) (funext fun _ => by unfold retaped; tapes_rfl)))
    fun _ _ _ => (Option.map_map ..).trans (congrArg (Option.map · _) (funext fun _ => by unfold retaped; tapes_rfl))
  have around := moved.around
    (.on (J := Q.all.ι × BinaryTree) (par := fun p => Q.π p.1) (s := fun p => tapes [nil, Q.all.inp p.1, p.2])
      ⟨_, .nil, fun _ => Circ.wf_nil, fun _ => rfl⟩ (fun _ j _ v code => ⟨(j, v), v, rfl, rfl, code, rfl⟩)
      (apart built.src.inj fun _ => nil) nofun)
    (.on first (fun 𝓑 j u v code => ⟨⟨j, v, 𝓑, u, code⟩, v, rfl, rfl, code, rfl⟩)
      (apart built.tgt.inj BinaryTree.hd) nofun)
  obtain ⟨b, hb, leb⟩ := ok.exists_bd ok.inp
  obtain ⟨b', hb', leb'⟩ := hQ.exists_bd hQ.inp
  have input j : (Q.all.inp j).size ≤ b (Q.π j) + b' (Q.π j) := (leb' j).trans (Nat.le_add_left ..)
  have short 𝓑 j t v (code : τ 𝓑 j t = some v) :
      v.hd.size ≤ b (Q.π j) + b' (Q.π j) ∧ v.size ≤ b (Q.π j) + b' (Q.π j) := by
    have : (Q.all.inp j).size + v.size ≤ b (Q.π j) := leb ⟨j, v, 𝓑, t, code⟩
    have : v.hd.size ≤ v.size := by cases v <;> simp [BinaryTree.hd]
    omega
  refine (around.numbered hQ built.regs (hb.add hb') ?_ ?_).elim fun B ⟨D, hB, flat, counted, room, run⟩ => ?_
  · rintro 𝓑 j u _ ht
    obtain ⟨v, code, rfl⟩ := Option.map_eq_some_iff.1 ht
    obtain ⟨-, rfl⟩ := Codes.when_eq_some.1 code
    exact ⟨_, _, _, rfl, (size_pos _).trans_le (input j), input j, (size_pos _).trans_le (input j)⟩
  · rintro 𝓑 j u _ ht
    obtain ⟨v, code, rfl⟩ := Option.map_eq_some_iff.1 ht
    exact ⟨_, _, _, rfl, (short 𝓑 j u v code).1, input j, (short 𝓑 j u v code).2⟩
  · refine ⟨B, D, τ, fun i j v => lay (tapes [v.hd, Q.all.inp j, v]) ∘ grid (B i), hB, flat, counted,
      fun 𝓑 j t v code => ⟨(leads 𝓑 j t v code).1 ▸ ?_, (leads 𝓑 j t v code).2⟩,
      fun 𝓑 i good X Θ ψ θ hi inj => ?_⟩
    · exact prefixCode_prefix_grid (B := B _) (t := 0) (T := tapes [v.hd, _, _]) (zero_lt_three.trans_le (room _).1)
        ((Nat.mul_le_mul_left 2 (short 𝓑 j t v code).1).trans (room _).2)
    · have blank x (u : Unit) : tapes [nil, x, enc u] = tapes [nil, x] := by tapes_rfl
      have carries := run 𝓑 i good X Θ ψ θ hi inj
      simp only [Codes.on, Codes.when, Pi.top_apply, Prop.top_eq_true, ite_true, Option.map_some,
        Option.map_map,
        blank] at carries
      exact carries

/-- The template on numbered wires, which hold the input and the code as one tree before and after. -/
theorem HStg.flat {A B : Plug → Q.all.ι → Type} {α : Codes (κ := fun _ => Q.all.ι) A}
    {β : Codes (κ := fun _ => Q.all.ι) B}
    {C : ∀ 𝓑 j, Staged (A 𝓑 j × 𝓑.Regs (r (Q.π j))) (B 𝓑 j × 𝓑.Regs (r (Q.π j)))}
    (h : HStg Q False a o N c r α β C tight) :
    ∃ (B : Q.par.ι → UnaryNumber × UnaryNumber) (D : ∀ i, HCirc (Fin (area (B i))) (Fin (r i))),
      Poly Q.par B ∧ HFlat Q.par a o N c r (fun i => area (B i)) D ∧ (∀ i, (c i, (D i).tally lastRegister) ∈ tight) ∧
      (∀ i, 2 ≤ rows (B i)) ∧
      (∀ 𝓑 j v, (∃ u, α 𝓑 j u = some v) ∨ (∃ u, β 𝓑 j u = some v) → 2 * (Q.all.inp j ⫶ v).size ≤ (B (Q.π j)).2.n) ∧
      ∀ (𝓑 : Plug) i, 𝓑.Good (a i) (o i) → ∀ (X Θ : Type) (ψ : X → Q.all.ι) (θ : X → Θ), (∀ x, Q.π (ψ x) = i) →
        θ.Injective → 𝓑.Carries (a i) (o i) False (D i) (fun x => C 𝓑 (ψ x))
          (fun p => (α 𝓑 _ p.2.1).map fun v =>
            (θ p.1, seed (B i) (Q.all.inp (ψ p.1) ⫶ v), fun k => 𝓑.put p.2.2 (fun _ => 𝓑.zero) ⟨k⟩))
          fun p => (β 𝓑 _ p.2.1).map fun v =>
            (θ p.1, seed (B i) (Q.all.inp (ψ p.1) ⫶ v), fun k => 𝓑.put p.2.2 (fun _ => 𝓑.zero) ⟨k⟩) := by
  have hQ := h.ok
  have pack {S : Plug → Q.all.ι → Type} {σ : Codes S} (hσ : Q.Coded σ) :
      HShifts Q.par False a o r (fun _ => Q.π) (fun _ => Q.all.inp) (σ.on fun _ j v => tapes [nil, Q.all.inp j ⫶ v])
        (σ.on fun _ j v => tapes [nil, nil, Q.all.inp j, v]) ∧
      HShifts Q.par False a o r (fun _ => Q.π) (fun _ => Q.all.inp) (σ.on fun _ j v => tapes [nil, nil, Q.all.inp j, v])
        (σ.on fun _ j v => tapes [nil, Q.all.inp j ⫶ v]) := by
    have ok := hQ.ext hσ.small
    let Q' := Q.ext (fun _ => BinaryTree) fun j v => ∃ 𝓑 u, σ 𝓑 j u = some v
    have inp : PolyT Q'.all _ := ⟨.inp, ok.inp⟩
    have twice : PolyT ⟨_, fun p => Q'.all.inp p ⫶ Q'.all.inp p, Q'.all.sz⟩ _ := ⟨.inp, ok.inp.add ok.inp⟩
    have join : Moves Q' id (fun p => tapes [nil, nil, Q.all.inp p.1, p.2.1])
        fun p => tapes [nil, Q.all.inp p.1 ⫶ p.2.1, Q.all.inp p.1, p.2.1] :=
      .write ok (s := 2) (s' := 3) (t := 1) nofun nofun (fun _ => rfl) inp ok.inp fun _ => by tapes_rfl
    have left : Moves Q' id (fun p => tapes [nil, Q.all.inp p.1 ⫶ p.2.1])
        fun p => tapes [nil, Q.all.inp p.1 ⫶ p.2.1, Q.all.inp p.1] :=
      .write ok (s := 1) (s' := 1) (t := 2) nofun nofun (fun _ => rfl) twice.hd.hd twice.2 fun _ => by tapes_rfl
    have right : Moves Q' id (fun p => tapes [nil, Q.all.inp p.1 ⫶ p.2.1, Q.all.inp p.1])
        fun p => tapes [nil, Q.all.inp p.1 ⫶ p.2.1, Q.all.inp p.1, p.2.1] :=
      .write ok (s := 1) (s' := 1) (t := 3) nofun nofun (fun _ => rfl) twice.hd.tl twice.2 fun _ => by tapes_rfl
    have unpack := (left.trans right).trans join.symm
    exact ⟨.on unpack (fun 𝓑 j u v code => ⟨⟨j, v, 𝓑, u, code⟩, v, rfl, rfl, code, rfl⟩)
        (Codes.apart_on hσ.inj (fun _ _ _ _ _ e => congrFun e 2) fun _ _ _ _ e => congrFun e 3) nofun,
      .on unpack.symm (fun 𝓑 j u v code => ⟨⟨j, v, 𝓑, u, code⟩, v, rfl, rfl, code, rfl⟩)
        (Codes.apart_on hσ.inj (fun _ _ _ _ _ e => (cons.inj (congrFun e 1)).1)
          fun _ _ _ _ e => (cons.inj (congrFun e 1)).2) nofun⟩
  have moved := (h.built.onTapes (s := 2) (t := 3) (by simp) (key' := fun _ => Q.all.inp) (S := fun _ _ _ => nil)
    fun _ _ _ e _ => e).contents (T₀ := α.on fun _ j v => tapes [nil, nil, Q.all.inp j, v])
    (T₁ := β.on fun _ j v => tapes [nil, nil, Q.all.inp j, v])
    (fun _ _ _ => (Option.map_map ..).trans (congrArg (Option.map · _) (funext fun _ => by unfold retaped; tapes_rfl)))
    fun _ _ _ => (Option.map_map ..).trans (congrArg (Option.map · _) (funext fun _ => by unfold retaped; tapes_rfl))
  obtain ⟨b, hb, leb⟩ := (hQ.ext h.src.small).exists_bd (hQ.ext h.src.small).inp
  obtain ⟨b', hb', leb'⟩ := (hQ.ext h.tgt.small).exists_bd (hQ.ext h.tgt.small).inp
  have short 𝓑 j v (code : (∃ u, α 𝓑 j u = some v) ∨ ∃ u, β 𝓑 j u = some v) :
      (Q.all.inp j ⫶ v).size ≤ b (Q.π j) + b' (Q.π j) :=
    code.elim (fun code => (leb ⟨j, v, 𝓑, code⟩).trans (Nat.le_add_right ..))
      fun code => (leb' ⟨j, v, 𝓑, code⟩).trans (Nat.le_add_left ..)
  have narrow {S : Plug → Q.all.ι → Type} {σ : Codes S} (short : ∀ 𝓑 j u v, σ 𝓑 j u = some v →
      (Q.all.inp j ⫶ v).size ≤ b (Q.π j) + b' (Q.π j)) 𝓑 j u :
      ∀ t ∈ σ.on (fun _ j v => tapes [nil, Q.all.inp j ⫶ v]) 𝓑 j u, Narrow (b (Q.π j) + b' (Q.π j)) t := by
    rintro _ ht
    obtain ⟨v, code, rfl⟩ := Option.map_eq_some_iff.1 ht
    have le := short 𝓑 j u v code
    exact ⟨nil, _, nil, by tapes_rfl, (size_pos _).trans_le le, le, (size_pos _).trans_le le⟩
  obtain ⟨B, D, hB, flat, counted, room, run⟩ := (moved.around (pack h.src).1 (pack h.tgt).2).numbered hQ h.regs
    (hb.add hb') (narrow fun 𝓑 j u v code => short 𝓑 j v (.inl ⟨u, code⟩))
    (narrow fun 𝓑 j u v code => short 𝓑 j v (.inr ⟨u, code⟩))
  refine ⟨B, D, hB, flat, counted, fun i => (Nat.le_succ 2).trans (room i).1,
    fun 𝓑 j v code => (Nat.mul_le_mul_left 2 (short 𝓑 j v code)).trans (room _).2, fun 𝓑 i good X Θ ψ θ hi inj => ?_⟩
  have carries := run 𝓑 i good X Θ ψ θ hi inj
  simp only [Codes.on, Option.map_map] at carries
  exact carries

omit [Among] in
/-- The bits `s` are loaded, and the template is carried out on the wires that hold them. -/
private theorem Plug.Carries.load {𝓑 : Plug} {a o n r : ℕ} {D : HCirc (Fin n) (Fin r)} {s : Fin n → Bool} {T : Type}
    {C : Staged (Unit × 𝓑.Regs r) (T × 𝓑.Regs r)} {code : T → Option (Fin n → Bool)}
    (h : 𝓑.Carries (Θ := Unit) a o False D (fun _ : Unit => C) (fun p => some ((), s, 𝓑.emb ∘ p.2.2))
      fun p => (code p.2.1).map fun u => ((), u, 𝓑.emb ∘ p.2.2)) {l} (nots : l = rails s) :
    𝓑.Carries (Θ := Unit) a o False ((HJob.mk _ _ (D.on (Fin.castAdd n) id)).load l).gates (fun _ : Unit => C)
      (fun p => some ((), fun _ => false, 𝓑.emb ∘ p.2.2))
      fun p => (code p.2.1).map fun u => ((), extend (Fin.castAdd n) u (· ∈ rails s), 𝓑.emb ∘ p.2.2) := by
  subst nots
  have inj := Fin.castAdd_injective n n
  have loaded : extend (Fin.castAdd n) s (· ∈ rails s) = fun k => decide (k ∈ rails s) :=
    inj.extend_eq (fun k => by simp [castAdd_mem_rails]) fun _ _ => rfl
  have rest := h.among inj (.of fun _ _ _ => id) injective_id (fun _ k => k ∈ rails s) (fun _ _ => 𝓑.zero) id
    fun _ _ _ _ => id
  simp only [Option.map_some, Option.map_map, comp_def, extend_id, loaded, id_eq] at rest
  rw [Plug.Carries, Plug.list_append]
  refine .before ⟨.move (fun p q _ hp hq => ?_) ?_, False.elim⟩ rest
  · have regs := congrArg (·.2.2) (Option.some.inj (hp.trans hq.symm))
    exact congrArg (Sigma.mk ()) (Prod.ext rfl (𝓑.emb.injective.comp_left regs))
  · rintro _ p _ ⟨⟩
    exact ⟨_, rfl, (Plug.run_flips (HCirc.flips_nots nodup_rails) (HCirc.wf_nots _) _).trans (by simp; rfl)⟩

/-- The job carries out `R`, whatever the registers hold, and its first wires spell the output. -/
@[expose] def HJob.Spells (J : HJob) (𝓑 : Plug) (a o : ℕ) {Y : Type} [Enc Y] (R : Caller 𝓑.T J.r Y) : Prop :=
  ∃ lay, 𝓑.Carries (Θ := Unit) a o False J.gates (fun _ : Unit => R.circuit)
    (fun p => some ((), fun _ => false, 𝓑.emb ∘ p.2.2)) lay ∧
      ∀ t, ∀ y ∈ lay ⟨(), t⟩, y.2.2 = 𝓑.emb ∘ t.2 ∧ (enc (R.out t.1)).prefixCode <+: .ofFn y.2.1

omit [HMode] [Phase] [Among] in
theorem HJob.Spells.runs {J : HJob} {𝓑 : Plug} {a o : ℕ} {Y : Type} [Enc Y] {R : Caller 𝓑.T J.r Y}
    (h : J.Spells 𝓑 a o R) {dec : BinaryTree → Y} (de : ∀ y, dec (enc y) = y) :
    J.Runs 𝓑 a o (fun l => dec (parse l)) R :=
  h.imp fun _ => .imp_right fun spelt t y hy =>
    ⟨(spelt t y hy).1, (congrArg dec (parse_eq_of_prefix (spelt t y hy).2)).trans (de _)⟩

/-- The template as a job: NOT gates load the input, and the circuit after them is constructed from the parameters. -/
theorem HCalls.loaded (h : HCalls Q a o N c r P R tight) :
    ∃ (w : Q.par.ι → ℕ) (D : ∀ i, HCirc (Fin (w i)) (Fin (r i))) (l : ∀ i, List (ℕ × Fin (w i) × Fin (w i))),
      let J j := (HReader.mk ⟨_, _, D (Q.π j)⟩ (l _)).job (Q.all.inp j).prefixCode
      Poly Q.all J ∧
      (∃ m, PBd Q.par m ∧ ∀ j, (J j).cost ≤ (N (Q.π j) + 1) * m (Q.π j)) ∧
      (∀ i, (c i, (D i).tally lastRegister) ∈ tight) ∧
      ∀ j, (J j).WF (a (Q.π j)) (o (Q.π j)) ∧ (J j).calls ≤ c (Q.π j) ∧ ∀ 𝓑 : Plug, 𝓑.Good (a (Q.π j)) (o (Q.π j)) →
        (J j).Spells 𝓑 (a (Q.π j)) (o (Q.π j)) (R 𝓑 j) := by
  obtain ⟨B, D, τ, bits, hB, hD, counted, read, run⟩ := h.flat
  obtain ⟨m, hm, cost⟩ := hD.cost
  have hQ : Q.Ok := have ⟨_, built, _⟩ := h.built; built.ok
  have narrow : Poly Q.par fun i => HJob.mk _ _ (D i) := (hD.wires.mk (hD.regs.mk hD.poly)).of_enc fun _ => rfl
  have wide : Poly Q.par fun i => HJob.mk _ _ ((D i).on (Fin.castAdd (area (B i))) id) :=
    .hjob_mk (hD.wires.un_add hD.wires) hD.regs (narrow.hjob_gates.hcirc_on Poly.var.fin_castAdd .var)
  have input : Poly Q.all fun j => seed (B (Q.π j)) (Q.all.inp j) := (hQ.poly hB).hole_seed ⟨.inp, hQ.inp⟩
  refine ⟨_, fun i => (D i).on (Fin.castAdd (area (B i))) id, fun i => seedLoad (B i), ?_⟩
  simp only [HReader.job, map_seedLoad]
  refine ⟨(hQ.poly wide).hjob_load (.hole_rails (hQ.poly hD.wires) input),
    ⟨_, (((PBd.const 5).mul hD.wires.bd).add hD.regs.bd).add hm, fun j => ?_⟩,
    fun i => by simpa only [HCirc.tally_on] using! counted i, fun j =>
    ⟨.load ((hD.wf _).on (Fin.castAdd_injective ..) injective_id),
      HJob.calls_load.trans_le ((HCirc.calls_on ..).trans_le (hD.calls _)), fun 𝓑 good => ?_⟩⟩
  · have := cost (Q.π j)
    rw [HJob.cost_load]
    simp only [HJob.cost, HCirc.cost_on, length_rails, mul_add, add_mul, one_mul] at *
    omega
  · have rest := run 𝓑 _ good Unit Unit (fun _ => j) id (fun _ => rfl) injective_id
    simp only [Plug.put_slot] at rest
    refine ⟨_, .load (code := fun t => (τ 𝓑 j t).map (bits _ j)) (by simp only [Option.map_map]; exact rest)
      (map_seedLoad ..), fun t y hy => ?_⟩
    obtain ⟨_, hu, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨v, code, rfl⟩ := Option.map_eq_some_iff.1 hu
    have first {n} (u : Fin n → Bool) (y) : (List.ofFn (extend (Fin.castAdd n) u y)).take n = .ofFn u := by
      rw [List.ofFn_add, List.take_left' List.length_ofFn]
      exact congrArg _ (funext ((Fin.castAdd_injective ..).extend_apply u y))
    exact ⟨rfl, (read 𝓑 j _ v code).1.trans (first .. ▸ List.take_prefix ..)⟩

/-- `HCalls.loaded` without the form of the job; `dec` reads every tree as an output. -/
theorem HCalls.job (h : HCalls Q a o N c r P R) {dec : ∀ j, BinaryTree → Y j}
    (hd : Poly (Q.on fun _ => BinaryTree) fun p => dec p.1 p.2.1) (de : ∀ j y, dec j (enc y) = y) :
    ∃ (w : Q.all.ι → ℕ) (D : ∀ j, HCirc (Fin (w j)) (Fin (r (Q.π j)))) (out : ∀ j, List Bool → Y j),
      (Poly Q.all fun j => HJob.mk (w j) _ (D j)) ∧ Poly (Q.on fun _ => List Bool) (fun p => out p.1 p.2.1) ∧
      (∃ m, PBd Q.par m ∧ ∀ j, (HJob.mk (w j) _ (D j)).cost ≤ (N (Q.π j) + 1) * m (Q.π j)) ∧
      ∀ j, (D j).WF (a (Q.π j)) (o (Q.π j)) ∧ (D j).calls ≤ c (Q.π j) ∧ ∀ 𝓑 : Plug, 𝓑.Good (a (Q.π j)) (o (Q.π j)) →
        (HJob.mk (w j) _ (D j)).Runs 𝓑 (a (Q.π j)) (o (Q.π j)) (out j) (R 𝓑 j) :=
  have ⟨_, _, _, job, cost, _, spec⟩ := h.loaded
  ⟨_, _, _, job, hd.atExt (Poly.val_parse .var) fun _ => trivial, cost,
    fun j => (spec j).imp_right (.imp_right fun spells 𝓑 good => (spells 𝓑 good).runs (de j))⟩

/-- The template without its measurements: a unit that is constructed from the parameters. -/
theorem HCalls.unitOn {Γ : Ctx} {a o N c r a' o' : Γ.ι → ℕ} {ok : ∀ i, (Fin (a' i) → Bool) → Prop}
    {P : ∀ p : (Γ.ext (fun i => Fin (a' i) → Bool) ok).ι, (Fin (o' p.1) → Bool) → Prop}
    {R : ∀ (𝓑 : Plug) i, Subtype (ok i) → Caller 𝓑.T (r i) (Fin (o' i) → Bool)}
    (h : HCalls ((QCtx.of Γ).ext (fun i => Fin (a' i) → Bool) ok) a o N c r P (fun 𝓑 p => R 𝓑 p.1 p.2) tight)
    (hΓ : (QCtx.of Γ).Ok) (ha' : PolyU Γ a')
    (ho' : PolyU Γ o') : ∃ (w : Γ.ι → ℕ) (D : ∀ i, HCirc (Fin (a' i) ⊕ Fin (o' i) ⊕ Fin (w i)) (Fin (r i))),
      (Poly Γ fun i => HUnit.mk (w i) _ (D i)) ∧ (Γ.Bdd fun i m => (HUnit.mk (w i) _ (D i)).cost ≤ (N i + 1) * m) ∧
      ∀ i, (HUnit.mk (w i) _ (D i)).WF (a i) (o i) ∧ ((D i).calls ≤ c i ∧ (c i, (D i).tally lastRegister) ∈ tight) ∧
        ∀ 𝓑 : Plug, 𝓑.Good (a i) (o i) → (HUnit.mk (w i) _ (D i)).RunsOn 𝓑 (a i) (o i) Subtype.val (R 𝓑 i) := by
  obtain ⟨B, D, τ, bits, hB, hD, counted, read, run⟩ := h.flat
  obtain ⟨c₁, f₁, c₂, f₂, poly, cost, e₁, e₂⟩ := hD.exists_unit hB hΓ ha' ho'
  refine ⟨_, _, poly, cost, fun i => ⟨wf_wrap (hD.wf i), ⟨by simpa using hD.calls i, by simpa using counted i⟩,
    fun 𝓑 good => ?_⟩⟩
  let e : Fin (area (B i)) → Fin (a' i) ⊕ Fin (o' i) ⊕ Fin (area (B i)) := fun k => .inr (.inr k)
  have inner := run 𝓑 i good _ (𝓑.Rest e (id : Fin (r i) → _) Unit) (fun x => ⟨i, x⟩)
    (fun x => ((), Sum.elim x.1 (fun _ => false) ∘ Subtype.val, fun k => (k.2 ⟨k.1, rfl⟩).elim)) (fun _ => rfl)
    fun x x' same => Subtype.ext <| funext fun k => congrFun (congrArg (·.2.1) same) ⟨.inl k, nofun⟩
  have seen (x : Subtype (ok i)) (u : Fin (area (B i)) → Bool) (g : Fin (r i) → 𝓑.W) :
      Plug.inside e id ((), Sum.elim x.1 (Sum.elim (fun _ => false) u), g) =
      (((), Sum.elim x.1 (fun _ => false) ∘ Subtype.val, fun k => (k.2 ⟨k.1, rfl⟩).elim), u, g) := by
    refine Prod.ext (Prod.ext rfl (Prod.ext (funext ?_) (funext fun k => (k.2 ⟨k.1, rfl⟩).elim))) rfl
    rintro ⟨_ | _ | k, off⟩
    exacts [rfl, rfl, (off ⟨k, rfl⟩).elim]
  have middle : 𝓑.Carries (Θ := Unit) (a i) (o i) False ((D i).on e id) (fun x => (R 𝓑 i x).circuit)
      (fun p => some ((), Sum.elim p.1.1 (Sum.elim (fun _ => false) (seed (B i) (Γ.inp i ⫶ enc p.1.1))), 𝓑.emb ∘ p.2.2))
      fun p => (τ 𝓑 ⟨i, p.1⟩ p.2.1).map fun v =>
        ((), Sum.elim p.1.1 (Sum.elim (fun _ => false) (bits i ⟨i, p.1⟩ v)), 𝓑.emb ∘ p.2.2) := by
    refine .on (e := e) (Sum.inr_injective.comp Sum.inr_injective) Lined.keeps_work injective_id ?_
    simpa only [Plug.put_slot, Option.map_some, Option.map_map, comp_def, seen] using inner
  refine ⟨fun p => (τ 𝓑 ⟨i, p.1⟩ p.2.1).map fun v =>
    ((), Sum.elim p.1.1 (Sum.elim ((R 𝓑 i p.1).out p.2.1) (bits i ⟨i, p.1⟩ v)), 𝓑.emb ∘ p.2.2), ?_, ?_⟩
  · rw [Plug.Carries, Plug.list_append, Plug.list_append]
    refine (Compiles.before (Plug.applies_small (List.forall_mem_singleton.2 wf_in)
      (fun _ _ _ => by simp [Matrix.one_apply]) (fun p q _ hp hq => ?_) nofun ?_) middle).after
      (Plug.applies_small (List.forall_mem_singleton.2 wf_out) (fun _ _ _ => by simp [Matrix.one_apply])
        (fun p q _ hp hq => ?_) nofun fun p _ hp => ?_)
    · obtain ⟨x, _, g⟩ := p
      obtain ⟨x', _, g'⟩ := q
      have same := Option.some.inj (hp.trans hq.symm)
      obtain rfl : x = x' := Subtype.ext <| funext fun k => congrFun (congrArg (·.2.1) same) (.inl k)
      obtain rfl : g = g' := 𝓑.emb.injective.comp_left (congrArg (·.2.2) same)
      rfl
    · rintro p _ ⟨⟩
      exact ⟨_, rfl, (Gate.act_xor_ket wf_in _).trans (congrArg _ (flip_in (e₁ i p.1.1)))⟩
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hp
      obtain ⟨v', hv', same⟩ := Option.map_eq_some_iff.1 hq
      refine (middle.fuse Plug.run_adj_adj).1.apart p q _ (congrArg _ hv) ((congrArg _ hv').trans (congrArg some
        (Prod.ext rfl (Prod.ext (funext ?_) (congrArg (·.2.2) same)))))
      rintro (k | k | k)
      exacts [congrFun (congrArg (·.2.1) same) (.inl k), rfl, congrFun (congrArg (·.2.1) same) (.inr (.inr k))]
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hp
      exact ⟨_, congrArg _ hv, (Gate.act_xor_ket wf_out _).trans
        (congrArg _ (flip_out (e₂ i _ _ (parse_eq_of_prefix (read 𝓑 ⟨i, p.1⟩ _ v hv).1))))⟩
  · intro x t y hy
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact ⟨rfl, rfl⟩

/-- `HCalls.unitOn` for all inputs. -/
theorem HCalls.unit {Γ : Ctx} {a o N c r a' o' : Γ.ι → ℕ}
    {P : ∀ p : (Γ.ext (fun i => Fin (a' i) → Bool) ⊤).ι, (Fin (o' p.1) → Bool) → Prop}
    {R : ∀ (𝓑 : Plug) i, (Fin (a' i) → Bool) → Caller 𝓑.T (r i) (Fin (o' i) → Bool)}
    (h : HCalls ((QCtx.of Γ).ext (fun i => Fin (a' i) → Bool) ⊤) a o N c r P fun 𝓑 p => R 𝓑 p.1 p.2.1)
    (hΓ : (QCtx.of Γ).Ok) (ha' : PolyU Γ a')
    (ho' : PolyU Γ o') : ∃ (w : Γ.ι → ℕ) (D : ∀ i, HCirc (Fin (a' i) ⊕ Fin (o' i) ⊕ Fin (w i)) (Fin (r i))),
      (Poly Γ fun i => HUnit.mk (w i) _ (D i)) ∧ (Γ.Bdd fun i m => (HUnit.mk (w i) _ (D i)).cost ≤ (N i + 1) * m) ∧
      ∀ i, (HUnit.mk (w i) _ (D i)).WF (a i) (o i) ∧ (D i).calls ≤ c i ∧ ∀ 𝓑 : Plug, 𝓑.Good (a i) (o i) →
        (HUnit.mk (w i) _ (D i)).Runs 𝓑 (a i) (o i) (R 𝓑 i) :=
  have ⟨w, D, poly, cost, spec⟩ := unitOn (R := fun 𝓑 i x => R 𝓑 i x.1) h hΓ ha' ho'
  ⟨w, D, poly, cost, fun i => have ⟨wf, ⟨calls, _⟩, runs⟩ := spec i
    ⟨wf, calls, fun 𝓑 good => have ⟨_, run, read⟩ := runs 𝓑 good
      ⟨_, Compiles.pull run (φ := fun x => ⟨x, trivial⟩) fun _ _ => congrArg Subtype.val, fun x => read ⟨x, trivial⟩⟩⟩⟩

end QL
