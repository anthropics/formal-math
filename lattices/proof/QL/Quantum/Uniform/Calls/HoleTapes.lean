/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stages.Plug.Plug
public import QL.Quantum.Ops.Calls.Kinds
import QL.Comb.Fun
public import QL.Quantum.Uniform.Calls.CallsLaw

/-! # Uniform templates on tapes carry out staged circuits with calls -/

public section

namespace QL

open Matrix Staged Function

namespace Plug

variable (𝓑 : Plug) {X Θ : Type} {A : X → Type} {r : X → ℕ}

/-- The contents of `r` registers, as the text sees them. -/
abbrev Regs (r : ℕ) : Type := Fin r → 𝓑.T

/-- The first registers hold `g`, the others what `h` says. -/
@[expose] noncomputable def put {r : ℕ} (g : 𝓑.Regs r) (h : UnaryNumber → 𝓑.W) : UnaryNumber → 𝓑.W :=
  extend (fun k : Fin r => UnaryNumber.mk k) (𝓑.emb ∘ g) h

/-- The places of a family: the tag, the tapes, the registers. -/
@[expose] noncomputable def places (τ : X → Θ) (h : X → UnaryNumber → 𝓑.W) (T : Contents A) :
    Layout (𝓑.Place Θ Wire UnaryNumber) fun x => A x × 𝓑.Regs (r x) :=
  fun p => (T p.1 p.2.1).map fun t => (τ p.1, lay t, 𝓑.put p.2.2 (h p.1))

variable {𝓑}

theorem put_injective {r : ℕ} (h : UnaryNumber → 𝓑.W) : Injective fun g : 𝓑.Regs r => 𝓑.put g h :=
  (extend_injective UnaryNumber.mk_fin_injective h).comp 𝓑.emb.injective.comp_left

section
variable {r r' : ℕ} {e : Fin r ↪ Fin r'} {f : UnaryNumber → UnaryNumber} (slots : ∀ k : Fin r, f ⟨k⟩ = ⟨e k⟩)
  (far : ∀ k, r ≤ k.n → r' ≤ (f k).n) (g : 𝓑.Regs r') (h : UnaryNumber → 𝓑.W)
include slots far

theorem put_comp : 𝓑.put g h ∘ f = 𝓑.put (g ∘ e) (h ∘ f) := by
  refine (UnaryNumber.mk_fin_injective.extend_eq (fun k => ?_) fun k hk => extend_apply' _ _ _ ?_).symm
  · exact (congrArg _ (slots k)).trans (UnaryNumber.mk_fin_injective.extend_apply ..)
  · rintro ⟨j, hj⟩
    exact (far k (not_lt.1 fun lt => hk ⟨k.n, lt⟩ rfl)).not_gt (hj ▸ j.2)

private theorem notMem_range {k : Fin r'} : UnaryNumber.mk k ∉ Set.range f ↔ k ∉ Set.range e := by
  refine not_congr ⟨fun ⟨j, hj⟩ => ?_, fun ⟨j, hj⟩ => ⟨_, hj ▸ slots j⟩⟩
  have lt : j.n < r := not_le.1 fun le => (far j le).not_gt (hj ▸ k.2)
  exact ⟨⟨j.n, lt⟩, UnaryNumber.mk_fin_injective ((slots _).symm.trans hj)⟩

theorem put_rest {g' : 𝓑.Regs r'} : (∀ k ∉ Set.range f, 𝓑.put g h k = 𝓑.put g' h k) ↔
    ∀ k ∉ Set.range e, g k = g' k := by
  refine ⟨fun same k hk => 𝓑.emb.injective ?_, fun same k hk => ?_⟩
  · simpa only [put, UnaryNumber.mk_fin_injective.extend_apply, Function.comp_apply] using
      same _ ((notMem_range slots far).2 hk)
  · by_cases slot : ∃ j : Fin r', UnaryNumber.mk j = k
    · obtain ⟨j, rfl⟩ := slot
      simp only [put, UnaryNumber.mk_fin_injective.extend_apply, Function.comp_apply,
        same j ((notMem_range slots far).1 hk)]
    · simp only [put, extend_apply' _ _ _ slot]

end

open Classical in
/-- A circuit that changes how the basis states lie on the wires. -/
theorem applies_small {ι ρ : Type} [DecidableEq ι] [DecidableEq ρ] [Lined ι] [Phase] {a o : ℕ} {rev : Prop}
    {M : Circ ι} (wf : M.WF) {lay lay' : Layout (𝓑.Place Θ ι ρ) A} {U : ∀ x, Matrix (A x) (A x) ℂ}
    (hU : ∀ x p q, U x p q = if p = q then 1 else 0) (apart' : Apart lay')
    (back : rev → Apart lay ∧ ∀ u, (lay' u).isSome → (lay u).isSome)
    (act : ∀ u, ∀ y ∈ lay u, ∃ z, lay' u = some (y.1, z, y.2.2) ∧ M.act (.ket y.2.1) = .ket z) :
    ((𝓑.acts a o ι ρ).hardware Θ rev).applies (𝓑.list (.small M)) U lay lay' := by
  have wf' : (HCirc.small M : HCirc ι ρ).WF a o := .small wf
  have run x u y (hy : y ∈ lay ⟨x, u⟩) : ∃ z, lay' ⟨x, u⟩ = some (y.1, z) ∧
      (𝓑.acts a o ι ρ).run (𝓑.list (.small M)) (Amp.ket y.2) = Amp.ket z := by
    obtain ⟨z, after, run⟩ := act _ y hy
    refine ⟨_, after, ?_⟩
    rw [run_list wf']
    exact HCirc.act_small_ket wf.act_own run _
  refine ⟨.map (f := fun _ => id) (fun _ _ _ _ => hU ..) apart' run, fun rv => .unmap (f := fun _ => id)
    (fun _ _ _ => hU ..) (back rv).1 run (fun ψ => ?_) fun _ u hu => ⟨u, (back rv).2 _ hu, fun _ => .rfl⟩⟩
  rw [adj_list, run_list wf'.adj, run_list wf', wf'.act_adj_act]

theorem apart_places {κ : Type} {A : κ → Type} {key : κ → BinaryTree} {T : Contents A} (apart : T.Apart key)
    {ψ : X → κ} {τ : X → Θ} (inj : Injective fun x => (key (ψ x), τ x)) (h : X → UnaryNumber → 𝓑.W) :
    Apart (𝓑.places (r := r) τ h fun x => T (ψ x)) := by
  rintro ⟨x, a, g⟩ ⟨x', a', g'⟩ y hy hy'
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨t', ht', same⟩ := Option.map_eq_some_iff.1 hy'
  obtain ⟨tags, bits, regs⟩ : τ x' = τ x ∧ lay t' = lay t ∧ 𝓑.put g' (h x') = 𝓑.put g (h x) := by simpa using same
  obtain rfl := lay_injective bits
  obtain rfl : x = x' := inj (Prod.ext (apart.key _ _ _ _ _ ht ht') tags.symm)
  exact congrArg _ (Prod.ext (apart.state _ _ _ _ ht ht') (put_injective _ regs).symm)

/-- The input and the output register are spread over the wires of the call, and gathered afterward. Right after the
call its output wires hold the answer. -/
theorem Good.spread [HMode] [Phase] [Among] {a o : ℕ} (good : 𝓑.Good a o) {M : Circ Wire} (wf : M.WF) {a' o' : X → ℕ}
    (ha : a' = fun _ => a) (ho : o' = fun _ => o) {inp : X → BinaryTree} {x : ∀ y, Fin (a' y) → Bool}
    (m : ∀ y (u : Fin (o' y) → Bool), M.act (.ket (lay (tapes [inp y, enc u]))) =
      .ket (Hole.raw ([(inp y).prefixCode, [], .ofFn u, [], .ofFn (x y)].getD · []))) {τ : X → Θ}
    (inj : Injective fun y => (inp y, τ y)) (h : X → UnaryNumber → 𝓑.W) :
    𝓑.Carries a o True (.small M ++ .of [.call false (tapeRow 4 a) (tapeRow 2 o) ⟨0⟩] ++ .small M.adj)
      (fun y => (𝓑.socket _ (o' y)).call (x y) ⨾ holdsBits (·.1))
      (𝓑.places τ h fun y u => some (tapes [inp y, enc u])) (𝓑.places τ h fun y u => some (tapes [inp y, enc u])) := by
  classical
  subst ha ho
  let row (y) (u : Fin o → Bool) := Hole.raw ([(inp y).prefixCode, [], .ofFn u, [], .ofFn (x y)].getD · [])
  have apart := apart_places (r := fun _ => 1) (T := fun y (u : Fin o → Bool) => some (tapes [inp y, enc u]))
    (key := inp) ⟨fun _ _ _ _ _ e e' => congrFun (Option.some.inj (e.trans e'.symm)) 0,
      fun _ _ _ _ e e' => Enc.Injective.inj (congrFun (Option.some.inj (e.trans e'.symm)) 1)⟩ (ψ := id) inj h
  let one (y : X) : (Fin o → Bool) × 𝓑.Regs 1 ≃ (Fin o → Bool) × 𝓑.T := (Equiv.refl _).prodCongr (.funUnique ..)
  have reg (y) (g : 𝓑.Regs 1) : 𝓑.put g (h y) = update (h y) ⟨0⟩ (𝓑.emb (g 0)) :=
    UnaryNumber.mk_fin_injective.extend_eq (by simp) fun k hk => update_of_ne (hk 0).symm ..
  have put (y u) : Gate.put (tapeRow 2 o) u (row y fun _ => false) = row y u :=
    (Hole.put_raw rfl u).trans (congrArg Hole.raw (by tapes_rfl))
  have called := good.call (k := ⟨0⟩) Hole.ports τ (row · fun _ => false) h fun y y' wires _ tags =>
    inj (Prod.ext ?_ tags)
  · simp only [put, show ∀ y, Gate.read a (tapeRow 4 a) (row y fun _ => false) = x y from fun _ => Hole.read_raw rfl]
      at called
    have back y u : M.adj.act (.ket (row y u)) = .ket (lay (tapes [inp y, enc u])) := by rw [← m, wf.act_adj_act]
    have wide : Apart fun p : Σ _ : X, (Fin o → Bool) × 𝓑.Regs 1 =>
        some (τ p.1, row p.1 p.2.1, update (h p.1) ⟨0⟩ (𝓑.emb (p.2.2 0))) := by
      rintro p q _ ⟨⟩ same
      obtain ⟨tags, rows, regs⟩ : _ ∧ _ ∧ _ := by simpa only [Option.some.injEq, Prod.mk.injEq] using same
      have kets := (back q.1 q.2.1).symm.trans (rows ▸ back p.1 p.2.1)
      have bits : lay (tapes [inp q.1, enc q.2.1]) = lay (tapes [inp p.1, enc p.2.1]) := by
        simpa [Amp.ket, Pi.single_apply] using congrFun kets (lay (tapes [inp q.1, enc q.2.1]))
      exact apart p q _ rfl (congrArg some (Prod.ext tags (Prod.ext bits ((reg ..).trans (regs.trans (reg ..).symm)))))
    have output : Lined.Keeps fun k : Fin o => Wire.mk 2 k := .of fun _ _ _ step => ⟨rfl, step⟩
    have held := (Compiles.renamed one (fun y => (one y).symm) wide wide called).seq
      (Acts.holds_firstOf (v := fun _ p => p.1) (e := fun k => .inl ⟨2, k⟩) (fun _ _ e => Fin.ext (by simpa using e))
        (Lined.keeps_inl.comp output).straight_firstOf wide (by rintro p _ ⟨⟩ k; simp [acts, row, Hole.raw]))
    rw [Carries, list_append, list_append, ← List.append_nil (𝓑.list (.of _))]
    refine (Compiles.before (applies_small wf (fun _ _ _ => by simp [Matrix.one_apply]) wide
      (fun _ => ⟨apart, fun _ _ => rfl⟩) ?_) held).after
      (applies_small wf.adj (fun _ _ _ => by simp [Matrix.one_apply]) apart (fun _ => ⟨wide, fun _ _ => rfl⟩) ?_)
    all_goals rintro p _ ⟨⟩
    exacts [⟨_, by rw [← reg]; rfl, m ..⟩, ⟨_, by rw [← reg]; rfl, back ..⟩]
  · refine congrFun (lay_injective (a₁ := fun _ => inp y) (a₂ := fun _ => inp y') (funext fun w => ?_)) 0
    exact wires ⟨0, w.pos⟩ (by simp [tapeRow])

end Plug

/-- Templates on tapes; the registers are hidden. -/
@[expose, reducible] noncomputable def Taped.templates [HMode] [Phase] [Among] {I : Type} (a o : I → ℕ) : Taped I where
  P := HCirc Wire UnaryNumber
  E := Plug
  H 𝓑 := UnaryNumber → 𝓑.W
  good 𝓑 i := 𝓑.Good (a i) (o i)
  ops 𝓑 i := 𝓑.acts (a i) (o i) Wire UnaryNumber
  twice _ _ := Plug.run_adj_adj
  list 𝓑 := 𝓑.list
  append := (· ++ ·)
  list_append _ _ _ := Plug.list_append
  adj := HCirc.adj
  list_adj _ _ _ := Plug.adj_list.symm
  seat _ := Prod.mk
  blank 𝓑 _ := 𝓑.zero
  seat_inj _ _ _ _ _ := Prod.mk.inj
  wire _ := .inl
  wire_inj _ := Sum.inl_injective
  bit _ _ _ _ _ := rfl
  row _ _ _ row := row.map Lined.keeps_inl
  small := .small
  plain_small _ _ _ _ _ := trivial
  run_small _ _ _ _ _ wf run _ := by
    rw [Plug.run_list (.small wf)]
    exact HCirc.act_small_ket wf.act_own run _
  undo_small _ i _ wf ψ := by
    have wf := HCirc.WF.small (ρ := UnaryNumber) (a := a i) (o := o i) wf
    rw [Plug.adj_list, Plug.run_list wf.adj, Plug.run_list wf, wf.act_adj_act]
  moved t D := D.on (Wire.tapes t) id
  hom_moved 𝓑 _ _ t inj := ⟨_, _, _, (Plug.hom_map (Wire.tapes_injective inj) (Lined.keeps_tapes t) injective_id).comp
    fun θ => (θ, fun _ => 𝓑.zero), fun _ => Plug.list_on .., fun _ _ _ => Prod.ext rfl (extend_id ..)⟩

/-- Uniform templates with `N` steps, `c` calls and `r` registers; the copies of the subroutines and the tests are
counted by `tight`. -/
@[expose] def HMade (Γ : Ctx) [HMode] [Phase] (a o N c r : Γ.ι → ℕ) (tight : Tally) (D : Γ.ι → HCirc Wire UnaryNumber) :
    Prop := HFits Γ Γ (fun i => i) a o N c r D ∧ ∀ i, (c i, (D i).tally (UnaryNumber.IsLast (r i))) ∈ tight

/-- A uniform template carries out `C 𝓑 k`, whatever stands in the place of the calls and whatever the further
registers hold. -/
abbrev HStaging (Γ : Ctx) [HMode] [ph : Phase] [Among] (rev : Prop) (a o N c r : Γ.ι → ℕ) {κ : Plug → Type}
    (φ : ∀ 𝓑, κ 𝓑 → Γ.ι) (key : ∀ 𝓑, κ 𝓑 → BinaryTree) {A B : ∀ 𝓑, κ 𝓑 → Type}
    (C : ∀ 𝓑 k, Staged (A 𝓑 k × 𝓑.Regs (r (φ 𝓑 k))) (B 𝓑 k × 𝓑.Regs (r (φ 𝓑 k)))) (T : ∀ 𝓑, Contents (A 𝓑))
    (T' : ∀ 𝓑, Contents (B 𝓑)) (tight : Tally := ⊤) : Prop :=
  (Taped.templates a o).Stages (HMade Γ a o N c r tight) rev (κ := fun 𝓑 => κ 𝓑 × (UnaryNumber → 𝓑.W)) (φ · ·.1)
    (key · ·.1) (C · ·.1) (fun 𝓑 p u => T 𝓑 p.1 u.1) (fun 𝓑 p u => 𝓑.put u.2 p.2) (fun 𝓑 p u => T' 𝓑 p.1 u.1)
    fun 𝓑 p u => 𝓑.put u.2 p.2

variable [HMode] [Phase] {Γ Δ : Ctx} {rev : Prop} {a o N c r : Γ.ι → ℕ} {κ κ' : Plug → Type}
  {φ : ∀ 𝓑, κ 𝓑 → Γ.ι} {key : ∀ 𝓑, κ 𝓑 → BinaryTree} {A B : ∀ 𝓑, κ 𝓑 → Type}
  {C : ∀ 𝓑 k, Staged (A 𝓑 k × 𝓑.Regs (r (φ 𝓑 k))) (B 𝓑 k × 𝓑.Regs (r (φ 𝓑 k)))} {T T₀ : ∀ 𝓑, Contents (A 𝓑)}
  {T' T₁ : ∀ 𝓑, Contents (B 𝓑)} {tight : Tally}

theorem HMade.nil : HMade Γ a o (fun _ => 0) (fun _ => 0) r tight fun _ => [] :=
  ⟨⟨.nil, ⟨_, .const 0, fun _ => Nat.zero_le _⟩, fun _ => HCirc.all_nil, fun _ => Nat.zero_le _,
    fun _ => HCirc.all_nil, .of_poly .nil⟩, fun _ => zero_mem _⟩

variable [Among]

theorem HMade.wraps : (Taped.templates a o).Wraps (HMade Γ a o N c r tight) (HMade Γ a o (fun i => N i + 1) c r tight)
    :=
  have around {D M M'} (h : HMade Γ a o N c r tight D) (p : Wired Γ M) w (p' : Wired Γ M') w' :
      HMade Γ a o (fun i => N i + 1) c r tight fun i => .small (M i) ++ (D i ++ .small (M' i)) :=
    ⟨by simpa only [List.append_assoc] using h.1.wrap p w p' w', by simpa using h.2⟩
  ⟨fun hst h => ⟨h.1.shift hst, by simpa using h.2⟩, around, fun h p w => around h p w p.adj fun i => (w i).adj⟩

theorem Seats.Apart.templates {I : Type} {a o : I → ℕ} {𝓑 : Plug} {κ : Type} {A : κ → Type} {key : κ → BinaryTree}
    {T : Contents A} {r : κ × (UnaryNumber → 𝓑.W) → ℕ} (h : T.Apart key) : (Taped.templates a o).Apart (b := 𝓑)
      (A := fun p : κ × (UnaryNumber → 𝓑.W) => A p.1 × 𝓑.Regs (r p)) (key ·.1) (fun p u => T p.1 u.1)
      fun p u => 𝓑.put u.2 p.2 :=
  .intro (fun _ _ _ _ => h.key _ _ _ _) fun _ _ _ _ e e' regs =>
    Prod.ext (h.state _ _ _ _ e e') (Plug.put_injective _ regs)

variable (Γ rev a o r φ key) in
/-- A uniform circuit takes the contents `T₀` of the tapes to `T`. -/
abbrev HShifts (T₀ T : ∀ 𝓑, Contents (A 𝓑)) : Prop :=
  (Taped.templates a o).Shifting rev (κ := fun 𝓑 => κ 𝓑 × (UnaryNumber → 𝓑.W)) (φ · ·.1) (key · ·.1)
    (A := fun 𝓑 p => A 𝓑 p.1 × 𝓑.Regs (r (φ 𝓑 p.1))) (fun 𝓑 p u => 𝓑.put u.2 p.2) (fun 𝓑 p u => T₀ 𝓑 p.1 u.1)
    fun 𝓑 p u => T 𝓑 p.1 u.1

/-- A uniform circuit changes what the tapes hold, for all codes that occur. -/
theorem HShifts.on {α α' : Codes A} {J : Type} {par : J → Γ.ι} {s t : J → ℕ → BinaryTree}
    {s' t' : ∀ 𝓑, κ 𝓑 → BinaryTree → ℕ → BinaryTree}
    (runs : Runs Γ par (fun j => .ket (lay (s j))) fun j => .ket (lay (t j)))
    (cover : ∀ 𝓑 k u v, α 𝓑 k u = some v →
      ∃ j v', par j = φ 𝓑 k ∧ s j = s' 𝓑 k v ∧ α' 𝓑 k u = some v' ∧ t j = t' 𝓑 k v')
    (apart' : ∀ 𝓑, (α'.on t' 𝓑).Apart (key 𝓑))
    (back : rev → ∀ 𝓑, (α.on s' 𝓑).Apart (key 𝓑) ∧ ∀ k u, (α' 𝓑 k u).isSome → (α 𝓑 k u).isSome) :
    HShifts Γ rev a o r φ key (α.on s') (α'.on t') :=
  .of_codes (L := .templates a o) (κ := fun 𝓑 => κ 𝓑 × (UnaryNumber → 𝓑.W))
    (A := fun 𝓑 p => A 𝓑 p.1 × 𝓑.Regs (r (φ 𝓑 p.1))) (α := fun 𝓑 p u => α 𝓑 p.1 u.1)
    (α' := fun 𝓑 p u => α' 𝓑 p.1 u.1) (s' := (s' · ·.1)) (t' := (t' · ·.1)) runs (fun 𝓑 _ _ => cover 𝓑 _ _)
    (fun 𝓑 => (apart' 𝓑).templates) fun r 𝓑 => ⟨(back r 𝓑).1.templates, fun _ _ => (back r 𝓑).2 _ _⟩

namespace HStaging

/-- The registers on the tapes are moved before and after. -/
theorem around (h : HStaging Γ rev a o N c r φ key C T T' tight) (first : HShifts Γ rev a o r φ key T₀ T)
    (last : HShifts Γ rev a o r φ key T' T₁) : HStaging Γ rev a o (fun i => N i + 1) c r φ key C T₀ T₁ tight :=
  .shifted HMade.wraps h first last

/-- The template, and what it carries out for a family of situations, tags and contents of the further registers. -/
theorem exists_carries (h : HStaging Γ rev a o N c r φ key C T T' tight) : ∃ D, HMade Γ a o N c r tight D ∧
    ∀ (𝓑 : Plug) i, 𝓑.Good (a i) (o i) → ∀ (X Θ : Type) (ψ : X → κ 𝓑) (τ : X → Θ) (g : X → UnaryNumber → 𝓑.W),
      (∀ x, φ 𝓑 (ψ x) = i) → (Injective fun x => (key 𝓑 (ψ x), τ x)) →
        𝓑.Carries (a i) (o i) rev (D i) (fun x => C 𝓑 (ψ x)) (𝓑.places τ g fun x => T 𝓑 (ψ x))
          (𝓑.places τ g fun x => T' 𝓑 (ψ x)) :=
  Exists.imp (fun _ h => ⟨h.1, fun 𝓑 i good X Θ ψ τ g hi inj => (h.2 𝓑 i good X Θ (fun x => ⟨(ψ x, g x), hi x⟩) τ
    inj).places (fun _ => Option.map_map ..) fun _ => Option.map_map ..⟩) h

theorem of_carries {D} (made : HMade Γ a o N c r tight D)
    (h : ∀ (𝓑 : Plug) i, 𝓑.Good (a i) (o i) → ∀ (X Θ : Type) (ψ : X → κ 𝓑) (τ : X → Θ) (g : X → UnaryNumber → 𝓑.W),
      (∀ x, φ 𝓑 (ψ x) = i) → (Injective fun x => (key 𝓑 (ψ x), τ x)) →
        𝓑.Carries (a i) (o i) rev (D i) (fun x => C 𝓑 (ψ x)) (𝓑.places τ g fun x => T 𝓑 (ψ x))
          (𝓑.places τ g fun x => T' 𝓑 (ψ x))) : HStaging Γ rev a o N c r φ key C T T' tight :=
  ⟨D, made, fun 𝓑 i good X Θ ψ τ inj => (h 𝓑 i good X Θ (fun x => (ψ x).1.1) τ (fun x => (ψ x).1.2)
    (fun x => (ψ x).2) inj).places (fun _ => (Option.map_map ..).symm) fun _ => (Option.map_map ..).symm⟩

theorem congr {C₁} (h : HStaging Γ rev a o N c r φ key C T T' tight) (e : ∀ 𝓑 k, C 𝓑 k = C₁ 𝓑 k) :
    HStaging Γ rev a o N c r φ key C₁ T T' tight := funext₂ e ▸ h

theorem contents (h : HStaging Γ rev a o N c r φ key C T T' tight) (e : ∀ 𝓑 k u, T 𝓑 k u = T₀ 𝓑 k u)
    (e' : ∀ 𝓑 k u, T' 𝓑 k u = T₁ 𝓑 k u) : HStaging Γ rev a o N c r φ key C T₀ T₁ tight :=
  funext₃ e ▸ funext₃ e' ▸ h

theorem comp (h : HStaging Γ rev a o N c r φ key C T T' tight) (f : ∀ 𝓑, κ' 𝓑 → κ 𝓑) :
    HStaging Γ rev a o N c r (fun 𝓑 k => φ 𝓑 (f 𝓑 k)) (fun 𝓑 k => key 𝓑 (f 𝓑 k)) (fun 𝓑 k => C 𝓑 (f 𝓑 k))
      (fun 𝓑 k => T 𝓑 (f 𝓑 k)) (fun 𝓑 k => T' 𝓑 (f 𝓑 k)) tight :=
  Taped.Stages.comp h fun 𝓑 (p : κ' 𝓑 × _) => (f 𝓑 p.1, p.2)

/-- The parameters are computed from other parameters. -/
theorem via {a o N c r : Γ.ι → ℕ} {g : Δ.ι → Γ.ι} {φ' : ∀ 𝓑, κ 𝓑 → Δ.ι}
    {C : ∀ 𝓑 k, Staged (A 𝓑 k × 𝓑.Regs (r (g (φ' 𝓑 k)))) (B 𝓑 k × 𝓑.Regs (r (g (φ' 𝓑 k))))}
    (h : HStaging Γ rev a o N c r (fun 𝓑 k => g (φ' 𝓑 k)) key C T T' tight) (hg : Δ.Le Γ g) :
    HStaging Δ rev (fun i => a (g i)) (fun i => o (g i)) (fun i => N (g i)) (fun i => c (g i)) (fun i => r (g i)) φ' key
      C T T' tight :=
  Taped.Stages.via h (fun _ _ => rfl) fun _ f =>
    ⟨(f.1.le hg).measure fun _ hm => ⟨_, hm.le hg, fun _ => le_rfl⟩, fun i => f.2 (g i)⟩

/-- The template on other tapes; the remaining tapes hold `S k`, which contains the new key. -/
theorem onTapes (h : HStaging Γ rev a o N c r φ key C T T' tight) {s t : ℕ} (hst : s ≠ t ∧ s < 4 ∧ t < 4)
    {key' : ∀ 𝓑, κ 𝓑 → BinaryTree} {S : ∀ 𝓑, κ 𝓑 → ℕ → BinaryTree}
    (hS : ∀ 𝓑 k k', key 𝓑 k = key 𝓑 k' → (∀ n < 4, n ≠ s → n ≠ t → S 𝓑 k n = S 𝓑 k' n) → key' 𝓑 k = key' 𝓑 k') :
    HStaging Γ rev a o N c r φ key' C (fun 𝓑 k u => (T 𝓑 k u).map (retaped s t (S 𝓑 k)))
      (fun 𝓑 k u => (T' 𝓑 k u).map (retaped s t (S 𝓑 k))) tight :=
  Taped.Stages.onTapes h hst (S := fun 𝓑 p => S 𝓑 p.1) (fun 𝓑 _ _ => hS 𝓑 _ _) fun _ => HMade.wraps.moved hst

/-- The control is a part of the key; `e` and `e'` split it off the registers. -/
theorem ctl {K A₀ B₀ : ∀ 𝓑, κ 𝓑 → Type} {A B : ∀ 𝓑 k, K 𝓑 k → Type} (e : ∀ 𝓑 k, (Σ x, A 𝓑 k x) ≃ A₀ 𝓑 k)
    (e' : ∀ 𝓑 k, (Σ x, B 𝓑 k x) ≃ B₀ 𝓑 k)
    {C : ∀ 𝓑 k x, Staged (A 𝓑 k x × 𝓑.Regs (r (φ 𝓑 k))) (B 𝓑 k x × 𝓑.Regs (r (φ 𝓑 k)))} {P : ∀ 𝓑 k, K 𝓑 k → Prop}
    {T : ∀ 𝓑, Contents (A₀ 𝓑)} {T' : ∀ 𝓑, Contents (B₀ 𝓑)} {key' : ∀ 𝓑, (Σ k, {x // P 𝓑 k x}) → BinaryTree}
    (h : HStaging Γ rev a o N c r (κ := fun 𝓑 => Σ k, {x // P 𝓑 k x}) (fun 𝓑 p => φ 𝓑 p.1) key'
      (fun 𝓑 p => C 𝓑 p.1 p.2) (fun 𝓑 p u => T 𝓑 p.1 (e 𝓑 _ ⟨p.2, u⟩)) (fun 𝓑 p u => T' 𝓑 p.1 (e' 𝓑 _ ⟨p.2, u⟩))
      tight)
    (keys : ∀ 𝓑 p p', key' 𝓑 p = key' 𝓑 p' → key 𝓑 p.1 = key 𝓑 p'.1)
    (ctls : ∀ 𝓑 k x x', key' 𝓑 ⟨k, x⟩ = key' 𝓑 ⟨k, x'⟩ → x = x')
    (hT : ∀ 𝓑 k x u, ¬P 𝓑 k x → T 𝓑 k (e 𝓑 k ⟨x, u⟩) = none) (hT' : ∀ 𝓑 k x u, ¬P 𝓑 k x → T' 𝓑 k (e' 𝓑 k ⟨x, u⟩) = none)
    (apart : ∀ 𝓑, (T 𝓑).Apart (key 𝓑)) (apart' : ∀ 𝓑, (T' 𝓑).Apart (key 𝓑)) :
    HStaging Γ rev a o N c r φ key (fun 𝓑 k => map (fun p => ⟨((e 𝓑 k).symm p.1).1, ((e 𝓑 k).symm p.1).2, p.2⟩) ⨾
      ctl (C 𝓑 k) ⨾ map fun p => (e' 𝓑 k ⟨p.1, p.2.1⟩, p.2.2)) T T' tight :=
  (Taped.Stages.ctl (L := .templates a o) (κ := fun 𝓑 => κ 𝓑 × (UnaryNumber → 𝓑.W)) (key := (key · ·.1))
    (C := fun 𝓑 p => C 𝓑 p.1) (R := fun 𝓑 p => P 𝓑 p.1) (T := fun 𝓑 p u => T 𝓑 p.1 (e 𝓑 _ ⟨u.1, u.2.1⟩))
      (η := fun 𝓑 p u => 𝓑.put u.2.2 p.2)
    (T' := fun 𝓑 p u => T' 𝓑 p.1 (e' 𝓑 _ ⟨u.1, u.2.1⟩)) (η' := fun 𝓑 p u => 𝓑.put u.2.2 p.2)
    (Taped.Stages.comp h fun 𝓑 (p : Σ p : κ 𝓑 × _, {x // P 𝓑 p.1 x}) => (⟨p.1.1, p.2⟩, p.1.2))
      (fun 𝓑 _ _ => keys 𝓑 _ _) (fun 𝓑 _ => ctls 𝓑 _)
    (fun 𝓑 _ _ _ => hT 𝓑 _ _ _) fun 𝓑 _ _ _ => hT' 𝓑 _ _ _).imp (fun _ => id) fun _ 𝓑 _ _ h => .renamed
      (fun _ => ((e ..).symm.prodCongr (.refl _)).trans (Equiv.sigmaProdDistrib ..))
      (fun _ => (Equiv.sigmaProdDistrib ..).symm.trans ((e' ..).prodCongr (.refl _)))
      (apart 𝓑).templates.part (apart' 𝓑).templates.part (by simpa only [Taped.seats] using! h)

/-- A circuit without calls. -/
theorem beside {κ₀ : Type} {φ₀ : κ₀ → Γ.ι} {key₀ : κ₀ → BinaryTree} {A B : κ₀ → Type} {E : ∀ k, Staged (A k) (B k)}
    {T : Contents A} {T' : Contents B} {_ : Extra} [Extra.Hosted] (h : Staging Γ rev φ₀ key₀ E T T')
    (apart : T.Apart key₀) (apart' : T'.Apart key₀) :
    HStaging Γ rev a o (fun _ => 1) (fun _ => 0) r (κ := fun _ => κ₀) (fun _ => φ₀)
      (fun _ => key₀) (fun _ k => beside (E k)) (fun _ => T) (fun _ => T') tight := by
  obtain ⟨M, poly, wf, e⟩ := h.exists_gates
  refine of_carries ⟨.short poly.poly wf (.small poly) Extra.Hosted.allowed,
    fun i => HCirc.tally_small _ ▸ zero_mem _⟩ fun 𝓑 i good X Θ ψ τ g hi inj =>
    Compiles.onFst ?_ (Plug.apart_places apart inj g) (Plug.apart_places apart' inj g)
  have idle := Plug.Carries.small (a := a i) (o := o i)
    (e i (Σ x, 𝓑.Regs (r (φ₀ (ψ x)))) (Θ × (UnaryNumber → 𝓑.W)) (fun y => ⟨ψ y.1, hi y.1⟩)
      (fun y => (τ y.1, 𝓑.put y.2 (g y.1))) ?_) (wf i) (Extra.Hosted.same good.env) Prod.snd Prod.fst injective_id
  · simp only [Seats.places, Option.map_map] at idle
    exact idle
  · rintro ⟨x, u⟩ ⟨x', u'⟩ same
    obtain ⟨keys, tags, regs⟩ : _ ∧ τ x = τ x' ∧ _ := by simpa only [Prod.mk.injEq] using same
    obtain rfl := inj (Prod.ext keys tags)
    rw [Plug.put_injective _ regs]

end HStaging

end QL
