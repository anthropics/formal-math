/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Staged.LongRules.Basic
public import QL.P01.Stab.Conversion.Staged
import QL.Quantum.Staged.Long.LAlong
public import QL.Quantum.Stages.Count
import QL.Quantum.Stages.Rules.Forms
import QL.Quantum.Uniform.Staged.QForms
import QL.Quantum.Staged.Long.CTrial
public import QL.Quantum.Stages.Rules.Along
public import QL.Quantum.Staged.Long.CStg

/-! # Preparation circuits (Definition 32.13): their states, errors and copies of named circuits -/

public section

namespace QL

open Crypto Matrix Sieve F2 Staged

/-! ## Copies of named circuits -/

namespace Stab

variable {m w n μ a : ℕ} {G G' R R' C : Type}

@[simp] theorem count_solveIf (P : Prop) (A : Matrix (Fin m) (Fin w) (ZMod 2)) (b : V m) :
    (solveIf P A b).count a = 0 := by
  rw [solveIf, count_given]
  exact le_antisymm
    (iSup_le fun _ => by rw [count_seq, count_tidy, count_writes, add_zero,
      count_each_eq_zero fun _ => by simp [hadamardIf, controlledHadamard]]) zero_le

@[simp] theorem count_regular (S : Strings n) (g : V n) : (S.regular g).count a = 0 := by simp [Strings.regular]

theorem count_embedding (T : Action (V n) R) : (embedding T).count a = ⨆ g, (T g).count a := by simp [embedding]

theorem count_conversion {T : Action (V n) R} (h : ∀ g, (T g).count a = 0) (one : V n) (c : Bool) (d : ℕ)
    (φ : V μ → V n) : (conversion one c d φ T).count a = 0 := by
  have phases : (estimates φ fun _ : Fin (μ + d) => T).count a = 0 := by
    simp [estimates, estimate, count_each_eq_zero, h]
  cases c <;>
    simp [conversion, count_embedding, central, normal, phases, Action.onNode, Action.byBits, Action.after,
      swept, cleanBut, count_each_eq_zero, h]

namespace Preparation

variable {P : Preparation R}

variable (P) in
/-- The circuit `P` applies `start` exactly `h` times, whatever the controls hold. -/
@[expose] def Repeats (start : Preparation R') (h : ℕ) : Prop :=
  ∀ ⦃a lo hi⦄, start.circuit.Applies a lo hi → P.circuit.Applies a (h * lo) (h * hi)

theorem Repeats.refl : P.Repeats P 1 := by simp [Repeats]

theorem Repeats.node [Enc C] {R₀ : Type} {start : Preparation R₀} {h : ℕ} (hp : P.Repeats start h)
    {V : Staged (Fin w → R) (R' × C)} (plain : ∀ a, V.count a = 0) : (P.node w V).Repeats start (w * h) := by
  intro a lo hi first
  rw [Nat.cast_mul, mul_assoc, mul_assoc, Preparation.node]
  exact .after (.before ((hp first).each w) (by simp [plain])) rfl

/-! ## States -/

variable (P) in
/-- `𝒰 |0⟩` -/
@[expose] noncomputable def state : R × P.Z → ℂ := fun x => P.circuit.mat x ()

variable [Fintype R]

theorem state_node [Enc C] (V : Staged (Fin w → R) (R' × C)) :
    (P.node w V).state = onFirst V.mat (gather fun _ => P.state) := by
  classical
  refine funext fun x : R' × C × (Fin w → P.Z) => ?_
  have last := mat_seq_equiv (onFst fun _ : Fin w → P.Z => V) (Equiv.prodAssoc R' C _)
  let zip (y : Fin w → R) (k : Fin w) : R × P.Z := (y k, x.2.2 k)
  change (map _ ⨾ each w _ ⨾ map _ ⨾ onFst _ ⨾ map _ : Staged Unit (R' × C × (Fin w → P.Z))).mat x () = _
  rw [mat_map_seq]
  refine (finsum_eq_sum_of_support_subset _ (s := Finset.univ.image zip) fun y ne => ?_).trans
    ((Finset.sum_image fun y _ y' _ same => funext fun k => congrArg (· k |>.1) same).trans
      (Finset.sum_congr rfl fun y _ => ?_))
  · have entry := left_ne_zero_of_mul ne
    rw [mat_map_seq] at entry
    have same : x.2.2 = fun k => (y k).2 := by_contra fun differ =>
      entry ((congrFun₂ last x _).trans (by simp [Ket.ctl, differ]))
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨fun k => (y k).1, Finset.mem_univ _, by simp [zip, same]⟩)
  · rw [mat_map_seq, mat_each]
    exact congrArg₂ (· * ·) ((congrFun₂ last x (y, x.2.2)).trans (by simp [Ket.ctl])) rfl

section
variable {Z : Type} {f : Z → P.Z} {ψ : R × Z → ℂ}

variable (P f ψ) in
/-- The state is `ψ`, on the basis states `f z` of the other qubits. -/
structure Lives : Prop where
  inj : f.Injective
  eq : ∀ x, P.state (x.1, f x.2) = ψ x
  out : ∀ r z, z ∉ Set.range f → P.state (r, z) = 0

theorem Lives.node [Enc C] (h : P.Lives f ψ) (V : Staged (Fin w → R) (R' × C)) :
    (P.node w V).Lives (Prod.map id (f ∘ ·)) (onFirst V.mat (gather fun _ => ψ)) := by
  refine ⟨Function.injective_id.prodMap h.inj.comp_left, fun x => ?_, fun r (z : C × (Fin w → P.Z)) off => ?_⟩
  · simp only [state_node, onFirst, gather, ← h.eq]
    rfl
  · obtain ⟨k, hk⟩ : ∃ k, z.2 k ∉ Set.range f := by
      by_contra! all
      choose y hy using all
      exact off ⟨(z.1, y), Prod.ext rfl (funext hy)⟩
    rw [state_node]
    exact Finset.sum_eq_zero fun y _ => mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) (h.out _ _ hk))

/-- A circuit on the distinguished register, and a measurement. -/
theorem Lives.hasLaw_born [Fintype R'] [Nonempty R'] [Fintype Z] [Nonempty Z] (h : P.Lives f ψ) {D : Staged R R'}
    (unit : Quantum.nsq (fun x : R' × Z => (D.mat *ᵥ fun r => ψ (r, x.2)) x.1) = 1) {Y : Type} (out : R' → Y) :
    (Trial.born (P.circuit ⨾ onFst fun _ => D) fun x => out x.1).HasLaw
      ((Ket.born fun x : R' × Z => (D.mat *ᵥ fun r => ψ (r, x.2)) x.1).map fun x => out x.1) := by
  classical
  have amplitude (x : R' × P.Z) :
      (P.circuit ⨾ onFst fun _ => D).mat x () = (D.mat *ᵥ fun r => P.state (r, x.2)) x.1 := by
    refine (finsum_eq_sum_of_support_subset _ (s := Finset.univ.image (·, x.2)) fun y ne => ?_).trans
      ((Finset.sum_image fun _ _ _ _ same => congrArg Prod.fst same).trans
        (by simp [Ket.ctl, mulVec, dotProduct, state]))
    have same : x.2 = y.2 := by_contra fun differ => left_ne_zero_of_mul ne (by simp [Ket.ctl, differ])
    simp [same]
  refine .of_tsum fun g => ?_
  refine (PMF.tsum_map_mul ..).trans (.trans (tsum_congr fun x => congrArg (· * _) ?_)
    ((Function.injective_id.prodMap h.inj).tsum_eq (f := fun x : R' × P.Z =>
      ENNReal.ofReal (‖(P.circuit ⨾ onFst fun _ => D).mat x ()‖ ^ 2) * g (out x.1)) fun x ne => ?_))
  · rw [amplitude, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ x)]
    exact congrArg ENNReal.ofReal ((Ket.born_real unit x).trans (by simp only [Prod.map, id, ← h.eq]))
  · obtain ⟨z, hz⟩ : x.2 ∈ Set.range f := by_contra fun off => left_ne_zero_of_mul ne (by
      rw [amplitude]
      simp [h.out _ _ off, mulVec])
    exact ⟨(x.1, z), Prod.ext rfl hz⟩

end

variable [DecidableEq R] [Group G] [Group G'] [Fintype R'] [DecidableEq R'] [Fintype C] [DecidableEq C]
  {Δ : Representation G R} {Δ' : Representation G' R'} {K : Subgroup G} {K' : Subgroup G'} {δ δ' : ℝ}

variable (P Δ K δ) in
/-- The circuit prepares a unit vector within `δ` of a state that hides `K`; the group acts on the distinguished
register. -/
@[expose] def Near : Prop := ∃ (Z : Type) (_ : Fintype Z) (_ : DecidableEq Z) (f : Z → P.Z) (ψ : R × Z → ℂ),
  P.Lives f ψ ∧ Within (Δ.beside Z) K δ ψ

theorem Near.mono (h : P.Near Δ K δ) (le : δ ≤ δ') : P.Near Δ K δ' :=
  have ⟨_, _, _, _, _, lives, near⟩ := h; ⟨_, _, _, _, _, lives, near.mono le⟩

@[sign] theorem Near.nonneg (h : P.Near Δ K δ) : 0 ≤ δ := have ⟨_, _, _, _, _, _, near⟩ := h; near.nonneg

/-- What `V` does to copies of any state, it does to the copies that are prepared. -/
theorem Near.node [Enc C] (h : P.Near Δ K δ) {V : Staged (Fin w → R) (R' × C)}
    (step : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] {θ : R × Z → ℂ}, Within (Δ.beside Z) K δ θ →
      Within (Δ'.beside (C × (Fin w → Z))) K' δ' (onFirst V.mat (gather fun _ => θ))) : (P.node w V).Near Δ' K' δ' :=
  have ⟨Z, _, _, _, _, lives, near⟩ := h
  ⟨_, inferInstance, inferInstance, _, _, lives.node V, step (Z := Z) near⟩

/-- The group acts through a homomorphism. -/
theorem Near.restrict (h : P.Near Δ K δ) {ι : G' →* G}
    (hides : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {Δ : Representation G Y}
    {Φ}, Hides Δ K Φ → Hides (Δ.comp ι) K' Φ) : P.Near (Δ.comp ι) K' δ := by
  obtain ⟨Z, _, _, _, _, lives, unit, Φ, hΦ, le⟩ := h
  exact ⟨Z, _, _, _, _, lives, unit, Φ, hides hΦ, le⟩

section
open Quantum
variable {P' : Preparation R} {η η' : ℝ}

variable (P P' η) in
/-- The two circuits prepare unit vectors that are within `η` of each other. -/
@[expose] def Apart : Prop := ∃ (Z : Type) (_ : Fintype Z) (_ : DecidableEq Z) (f : Z → P.Z) (f' : Z → P'.Z)
  (ψ ψ' : R × Z → ℂ), P.Lives f ψ ∧ P'.Lives f' ψ' ∧ nsq ψ = 1 ∧ nsq ψ' = 1 ∧ knorm (ψ - ψ') ≤ η

theorem Near.apart (h : P.Near Δ K δ) : P.Apart P 0 :=
  have ⟨_, _, _, _, _, lives, near⟩ := h
  ⟨_, _, ‹_›, _, _, _, _, lives, lives, near.unit, near.unit, by simp [knorm, nsq]⟩

omit [DecidableEq R] in
theorem Apart.mono (h : P.Apart P' η) (le : η ≤ η') : P.Apart P' η' :=
  have ⟨_, _, _, _, _, _, _, lives, lives', unit, unit', near⟩ := h
  ⟨_, _, ‹_›, _, _, _, _, lives, lives', unit, unit', near.trans le⟩

/-- The distances of the copies and the distance of the operations add up. -/
theorem Apart.node [Enc C] (h : P.Apart P' η) {V V' : Staged (Fin w → R) (R' × C)} (close : Close V.mat V'.mat η') :
    (P.node w V).Apart (P'.node w V') (w * η + η') := by
  obtain ⟨Z, _, _, _, _, ψ, ψ', lives, lives', unit, unit', near⟩ := h
  have copies := nsq_gather (J := Fin w) fun _ => unit
  have copies' := nsq_gather (J := Fin w) fun _ => unit'
  refine ⟨_, inferInstance, inferInstance, _, _, _, _, lives.node V, lives'.node V',
    (nsq_onFirst close.left _).trans copies, (nsq_onFirst close.right _).trans copies',
    (knorm_sub_le _ (onFirst V.mat (gather fun _ => ψ')) _).trans (add_le_add ?_ ?_)⟩
  · rw [knorm_onFirst_sub close.left]
    exact (knorm_gather_sub_le (fun _ => unit) fun _ => unit').trans (by simpa using by gcongr)
  · simpa [knorm_eq_sqrt (gather _), copies'] using close.knorm_onFirst_sub_le (gather fun _ => ψ')

end

variable {e : G ≃ V n}

/-- A state `Prep |0⟩` and the embedding (Lemma 32.11); of the basis states of the register, the `f a` occur. -/
theorem near_embedding {Λ : Type} {code : Λ → BinaryTree} {f : R → Λ} {T : Action (V n) Λ}
    (hT : ∀ g, Restricts f f (Δ.act g) (T (e g)).mat)
    {D : Staged Unit Λ} {ψ : R → ℂ} (hD : ∀ a, D.mat (f a) () = ψ a) (out : ∀ l ∉ Set.range f, D.mat l () = 0)
    (h : Within Δ K δ ψ) : Near ⟨Λ, D ⨾ embedding T, code⟩ (regular e) K δ := by
  classical
  have := Fintype.ofEquiv _ e.symm
  have after := h.map (embed_isometry e Δ) fun _ hides => (hides_embed e hides).within
  have acts g : Restricts f f (Δ.act (e.symm g)) (T g).mat := by simpa using hT (e.symm g)
  have entry g l l' : (embedding T).mat (g, l) l' = (√2 : ℂ)⁻¹ ^ n * (T g).mat l l' := by
    rw [embedding, mat_map_seq]
    refine (finsum_eq_single _ (g, l') fun ⟨g', m⟩ ne => ?_).trans
      (by simp [mat_seq_released, Ket.ctl, walsh, sgn, mul_comm])
    obtain differ | differ : g ≠ g' ∨ m ≠ l' := by grind
    all_goals simp [mat_seq_released, Ket.ctl, differ]
  have amplitude g l : (D ⨾ embedding T).mat (g, l) () = (√2 : ℂ)⁻¹ ^ n * ∑ a, (T g).mat l (f a) * ψ a := by
    refine (finsum_eq_sum_of_support_subset _ (s := Finset.univ.image f) fun l' ne => ?_).trans
      ((Finset.sum_image fun _ _ _ _ same => (acts g).src same).trans ?_)
    · simpa using not_not.1 (mt (out l') (right_ne_zero_of_mul ne))
    · simp [entry, hD, Finset.mul_sum, mul_assoc]
  refine ⟨R, _, _, f, _, ⟨(acts 0).src, fun x => (amplitude ..).trans ?_, fun g l off => (amplitude ..).trans ?_⟩,
    add_zero δ ▸ after⟩
  · rw [embed_mulVec_apply]
    simp [(acts _).eq, mulVec, dotProduct]
  · simp [(acts g).out l _ off]

/-- Conversion along an elementary abelian subquotient (Proposition 32.9, Lemma 32.11). -/
theorem Near.convert [Enc R] {T : Action (V n) R} (hT : T.Is e Δ) (h : P.Near Δ K δ) {central : Bool} {d : ℕ}
    (hd : 1 ≤ d) {A A' : Subgroup G} {φ : V μ → G} (layer : IsLayer A A' φ) (hK : A' ≤ K)
    (hc : central → Central A A' ∧ d = 1) :
    (P.node (μ + d) (conversion (e 1) central d (fun z => e (φ z)) T)).Near (regular e) (K ⊔ A)
      ((μ + d : ℕ) * δ + stepError central d) :=
  h.node fun hθ => hT.mat_conversion central d φ ▸ hθ.convert e hd layer hK hc

/-- `Nested start P h k`: `P` is built from `start` by circuits that each apply at least two preparation circuits; it
applies `start` `h` times, and the depth of the nesting is at most `k`. -/
inductive Nested {R₀ : Type} (start : Preparation R₀) : {R : Type} → Preparation R → (h k : ℕ) → Prop
  | start (k : ℕ) : Nested start start 1 k
  | node {R R' C : Type} [Enc C] {P : Preparation R} {h k w : ℕ} (inner : Nested start P h k) (two : 2 ≤ w)
      (V : Staged (Fin w → R) (R' × C)) : Nested start (P.node w V) (w * h) (k + 1)

omit [Fintype R] [DecidableEq R] in
theorem Nested.mono {R₀ : Type} {start : Preparation R₀} {h k k' : ℕ} (nested : Nested start P h k) (le : k ≤ k') :
    Nested start P h k' := by
  induction nested generalizing k' with
  | start => exact .start _
  | node _ two V deeper =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt le)
    exact (deeper (Nat.le_of_succ_le_succ le)).node two V

omit [Fintype R] [DecidableEq R] in
/-- A tower in which `P (l + 1)` applies `P l` `w l` times. -/
theorem Nested.levels {R₀ : Type} {start : Preparation R₀} {P : ℕ → Preparation R} {h k₀ k : ℕ} {w : ℕ → ℕ}
    {C : ℕ → Type} [∀ l, Enc (C l)] {V : ∀ l, Staged (Fin (w l) → R) (R × C l)} (bottom : Nested start (P 0) h k₀)
    (two : ∀ l < k, 2 ≤ w l) (step : ∀ l < k, P (l + 1) = (P l).node (w l) (V l)) :
    Nested start (P k) ((∏ l ∈ Finset.range k, w l) * h) (k₀ + k) := by
  induction k with
  | zero => simpa using bottom
  | succ k below =>
    rw [step k k.lt_succ_self, Finset.prod_range_succ, mul_comm _ (w k), mul_assoc]
    exact (below (fun l hl => two l (hl.trans k.lt_succ_self)) fun l hl => step l (hl.trans k.lt_succ_self)).node
      (two k k.lt_succ_self) _

end Preparation

end Stab

/-! ## Uniform preparation circuits -/

open Stab

variable [Extra] [Sockets]
  {Q Q' : QCtx} {Z : Q.par.ι → Reach} {H N N' h h' k k' W W' e w g p : Q.par.ι → ℕ} {S : Q.par.ι → ℕ∞}
  {R R' C : Q.all.ι → Type} [∀ j, Enc (R j)]
  [∀ j, Enc (R' j)] [∀ j, Enc (C j)] [∀ j, Enc.Injective (R j)] [∀ j, Enc.Injective (R' j)] [∀ j, Enc.Injective (C j)]
  {P P' : ∀ j, Preparation (R j)} {R₀ : Q.all.ι → Type} {start : ∀ j, Preparation (R₀ j)}

/-- Where the qubits of `P.node w V` lie that are no longer in use. -/
private def Lay.node {Z C : Type} [Enc C] (γ : Lay Z) (w : ℕ) : Lay (C × (Fin w → Z)) :=
  ((γ.pi w).prod .junk).comap Prod.swap

section
omit [Extra] [Sockets]

private theorem Lay.node_ok {Z C : Type} [Enc C] [Enc.Injective C] {γ : Lay Z} {O : Z → Prop} (h : γ.w = 0 ∧ γ.InjOn O)
    (w : ℕ) : (γ.node (C := C) w).w = 0 ∧ (γ.node (C := C) w).InjOn fun x => ∀ k, O (x.2 k) :=
  ⟨show w * γ.w + 0 = 0 by rw [h.1, mul_zero], Inj.comap ((h.2.pi w).prod (inj_junk.injOn ⊤))
    (f := fun x : {x : C × (Fin w → Z) // ∀ k, O (x.2 k)} => ⟨x.1.swap, x.2, trivial⟩)
    fun _ _ same => Subtype.ext (Prod.swap_injective (congrArg Subtype.val same))⟩

private theorem Lay.Tidy.node {I J : Type} {π : J → I} {Z C : J → Type} [∀ j, Enc (C j)] {γ : ∀ j, Lay (Z j)} {O}
    {code : ∀ j, Z j → BinaryTree} {g w : I → ℕ} (h : Tidy π γ O fun j z => (code j z).bitAt)
    (size : ∀ j, (γ j).w = 0 ∧ (γ j).g = g (π j)) : Tidy π (fun j => (γ j).node (C := C j) (w (π j)))
      (fun j x => ∀ k, O j (x.2 k)) fun j x => (enc (x.1, code j ∘ x.2)).bitAt := by
  let parts j (x : C j × (Fin (w (π j)) → Z j)) := (x.1, code j ∘ x.2)
  have whole : BitsOf π (fun j x => ∀ k, O j (x.2 k)) (fun j x => (enc (parts j x)).bitAt) _ := .refl
  refine prod (w := 0) (g := w * g) (pi (w := 0) size fun m => .trans ?_ (whole.snd.apply m))
    (junk whole.fst) fun j _ _ => ⟨congrArg (_ * ·) (size j).1, congrArg (_ * ·) (size j).2⟩
  exact h.pull id fun j x o => ⟨j, x.2 ⟨m, j.2⟩, rfl, o _, rfl, rfl⟩

private theorem Lay.injOn_cell_prod {R Z : Type} [Enc R] [Enc.Injective R] {γ : Lay Z} {O : Z → Prop} (h : γ.InjOn O) :
    ((cell (A := R)).prod γ).InjOn fun x => O x.2 := ((inj_cell.injOn ⊤).prod h).mono fun _ o => ⟨trivial, o⟩

private theorem Lay.same_pi {R Z : Type} [Enc R] {γ : Lay Z} (h : γ.w = 0) {w : ℕ} (x : Fin w → R × Z) :
    ((cell.prod γ).pi w).Same x ((γ.pi w).prod (cell.pi w)) (fun k => (x k).2, fun k => (x k).1) := by
  refine ⟨?_, fun _ k i => ?_, fun _ k hk => ?_⟩ <;> dsimp only [comap, pi, prod, cell] at *
  · simp
  · simp [h, Nat.mod_one]
  · simp only [zero_add] at hk ⊢
    simp [hk]

/-- The trash may be written before the cell in use. -/
private theorem Lay.agree_swap {R Z : Type} [Enc R] {γ : Lay Z} (h : γ.w = 0) :
    ((cell (A := R)).prod γ).Agree ((γ.prod cell).comap Prod.swap) _root_.id := by
  refine ⟨?_, fun _ k i => ?_, fun _ k hk => ?_⟩ <;> dsimp only [comap, prod, cell, Prod.swap, id_eq] at *
  · omega
  · rcases k with _ | k <;> simp [h]
  · simp [show k < γ.g by omega]

/-- A work cell before the trash `γ` with a trash cell on top holds the same bits as `γ` followed by the two cells. -/
private theorem Lay.same_shed {R C Z : Type} [Enc R] [Enc C] {γ : Lay Z} (h : γ.w = 0) (x : (R × C) × Z) :
    (cell.prod ((γ.prod junk).comap Prod.swap)).Same (x.1.1, x.1.2, x.2) (γ.prod (cell.prod junk)) x.swap := by
  refine ⟨?_, fun _ k i => ?_, fun _ k hk => ?_⟩ <;> dsimp only [comap, prod, cell, junk, Prod.swap] at *
  · omega
  · rcases k with _ | k <;> simp [h]
  · simp

/-- The trash `γ` followed by a cell holds the same bits as `γ` followed by the empty layout marked with that cell. -/
private theorem Lay.same_swapped {R Z : Type} [Enc R] {γ : Lay Z} (h : γ.w = 0) (x : R × Z) :
    ((γ.prod cell).comap Prod.swap).Same x (γ.prod (mark (fun x => x) (unit.comap fun _ => ()))) x.swap := by
  refine ⟨?_, fun _ k i => ?_, fun _ k hk => ?_⟩ <;> dsimp only [mark, comap, prod, cell, unit, Prod.swap] at *
  · rcases k with _ | k <;> simp [h]
  · simp [show k < γ.g by omega]

/-- A cell with a copy on top of the trash `γ` holds the same bits as `γ` followed by the cell and its copy. -/
private theorem Lay.same_copy {R Z : Type} [Enc R] {γ : Lay Z} (h : γ.w = 0) (x : R × Z) :
    (mark Prod.fst ((γ.prod junk).comap Prod.swap)).Same x
      (γ.prod (mark (fun x => x) ((unit.comap fun _ => ()).shed fun x => x))) x.swap := by
  refine ⟨?_, fun _ k i => ?_, fun _ k hk => ?_⟩ <;>
    dsimp only [mark, shed, comap, prod, cell, junk, unit, Prod.swap] at *
  · omega
  · rcases k with _ | k <;> simp [h]
  · simp

end

/-- `w` preparations one after the other, then a short circuit on the distinguished registers. -/
private theorem LStgX.node {γ : ∀ j, Lay (P j).Z} {O : ∀ j, (P j).Z → Prop}
    {V : ∀ j, Staged (Fin (w (Q.π j)) → R j) (R' j × C j)} (hQ : Q.Fine) (hw : PolyU Q.par w) (hR : Q.Reg R)
    (hR' : Q.Reg R') (hC : Q.Reg C) (he : Poly Q.par e)
    (h : LStgX (Q.extPar (fun i => Fin (w i)) fun _ _ => True) False (fun p => Z p.1) (fun p => H p.1) (fun p => N p.1)
      (fun p => S p.1) (fun p => e p.1) (fun _ => .unit) ⊤ (fun p => Lay.cell.prod (γ p.1)) (fun p x => O p.1 x.2)
      fun p => (P p.1).circuit)
    (hγ : ∀ j, (γ j).w = 0 ∧ (γ j).g = g (Q.π j) ∧ (γ j).InjOn (O j)) (hV : QStg Q False ⊤ ⊤ V) :
    LStgX Q False Z (fun i => w i * H i) (fun i => w i * (N i + 1)) S (fun i => w i * 1 + (e i + 2))
      (fun _ => .unit) ⊤ (fun j => Lay.cell.prod ((γ j).node (w (Q.π j)))) (fun j x => ∀ k, O j (x.2.2 k))
      fun j => ((P j).node (w (Q.π j)) (V j)).circuit := by
  classical
  have finite {A : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc.Injective (A j)] (hA : Q.Reg A) (j) : Finite (A j) :=
    Set.finite_univ_iff.1 (hA.finite j)
  have : ∀ j, Fintype (R j) := fun j => have := finite hR j; .ofFinite _
  have : ∀ j, Fintype (R' j) := fun j => have := finite hR' j; .ofFinite _
  have : ∀ j, Fintype (C j) := fun j => have := finite hC j; .ofFinite _
  have nothing : Lay.unit.InjOn ⊤ := fun _ _ _ _ => Subtype.ext rfl
  have copies := each (Z := Z) (H := H) (N := N) (S := S) (e := e) (o := fun _ => 1) (r := fun i => e i + 2) (g := g)
    (C := fun j _ => (P j).circuit) hQ hw (.const 1) (he.nat_add (.const 2)) h
    (fun _ => ⟨nothing, rfl, .inr rfl⟩)
    (fun j => ⟨Lay.injOn_cell_prod (hγ j).2.2, congrArg (1 + ·) (hγ j).1, (Nat.zero_add _).trans (hγ j).2.1⟩)
    fun _ => by omega
  have rest j := (hγ j).2.2.pi (w (Q.π j))
  have trash j : ((γ j).pi (w (Q.π j))).w = 0 ∧ ((γ j).pi (w (Q.π j))).g = w (Q.π j) * g (Q.π j) :=
    ⟨congrArg (_ * ·) (hγ j).1, congrArg (_ * ·) (hγ j).2.1⟩
  have fit {N₀ e₀ : Q.par.ι → ℕ} {t}
      (h : LJob False Q (fun _ => 0) (fun _ => 0) N₀ (fun _ => 0) e₀ t)
      (size : ∀ i, N₀ i ≤ w i) (window : ∀ i, e₀ i ≤ w i + 2) : LJob False Q Z (fun _ => 0)
        (fun i => w i * (N i + 1)) S (fun i => w i * 1 + (e i + 2)) t :=
    ((h.mono (fun _ => le_rfl) (fun i => (size i).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
      fun _ => zero_le).widen copies.win fun i => (window i).trans (by omega)).slack
  have operate := fit ((small hQ hV).above (g := fun i => w i * g i) rest trash) (fun _ => zero_le) fun _ => by omega
  have start : LStgX Q False Z (fun _ => 0) (fun i => w i * (N i + 1)) S _ (fun _ => .unit) ⊤
      (fun j => Lay.unit.pi (w (Q.π j))) _ fun _ => .map fun _ _ => () :=
    recast hQ copies.win (fun _ => ⟨rfl, by dsimp only [Lay.comap, Lay.pi, Lay.unit]; simp, nofun⟩)
      (fun _ => ⟨zero_le, nothing⟩) (fun j => ⟨copies.src_le j, copies.src_inj j⟩) (fun _ _ _ _ => trivial) nofun
  have collect := asMap (rev := False) (f := fun _ x => (fun k => (x k).1, fun k => (x k).2))
    (fit (under (LJob.opened (move (P := ⊤) (.assemble hQ hw hR))) (g := fun i => w i * g i) rest trash)
      (fun _ => le_rfl) fun _ => by omega)
    (fun j => ⟨copies.tgt_le j, by dsimp only [Lay.pi, Lay.prod, Lay.cell]; simp, copies.tgt_inj j⟩)
    (fun j => ⟨LJob.src_le operate j, rfl, LJob.src_inj operate j⟩) (fun j x o => ⟨⟨trivial, o⟩,
      (fun k => (x k).2, fun k => (x k).1), (fun k => (x k).2, fun k => (x k).1), ⟨o, trivial⟩, Lay.same_pi (hγ j).1 x,
      ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, by simp [Ket.ctl, funMatrix_apply],
      fun b hb => by simpa [Ket.ctl, funMatrix_apply, Prod.ext_iff] using hb⟩) nofun
  have final j := Lay.node_ok (C := C j) ⟨(hγ j).1, (hγ j).2.2⟩ (w (Q.π j))
  have discard := asMap (rev := False) (f := fun _ x => (x.1.1, x.1.2, x.2))
    (β := fun j => Lay.cell.prod ((γ j).node (w (Q.π j)))) (P' := fun j x => ∀ k, O j (x.2.2 k))
    (fit (under (LJob.opened (move (P := ⊤) (.shed hQ hR' hC))) (g := fun i => w i * g i) rest trash)
      (fun _ => zero_le) fun _ => by omega)
    (fun j => ⟨LJob.tgt_le operate j, rfl, LJob.tgt_inj operate j⟩)
    (fun j => ⟨(congrArg (1 + ·) (final j).1).trans_le (by omega),
      show 0 + (w (Q.π j) * (γ j).g + 1) = w (Q.π j) * (γ j).g + 1 from Nat.zero_add _,
      Lay.injOn_cell_prod (final j).2⟩)
    (fun j x o => ⟨o.2, x.swap, x.swap, ⟨o.2, trivial⟩, ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_,
      by simp [Ket.ctl, funMatrix_apply], fun b hb => by simpa [Ket.ctl, funMatrix_apply, Prod.ext_iff] using hb⟩) nofun
  · exact (start.seq (copies.seq (collect.seq (LStgX.seq operate discard)))).mono (fun _ => by simp)
      (fun _ => le_rfl) fun _ => le_rfl
  · exact Lay.same_shed (trash j).1 x

variable (Q N W P) in
/-- A uniform circuit of size `(N + 1) poly` and space `(W + 1) poly` carries out the preparation circuit `P j`; the
distinguished register lies in one cell, the other qubits are no longer in use and hold their code. -/
@[expose] def CPrep : Prop :=
  Q.Reg R ∧ ∃ (γ : ∀ j, Lay (P j).Z) (O : ∀ j, (P j).Z → Prop), (∀ j, (γ j).w = 0 ∧ (γ j).InjOn (O j)) ∧
    Lay.Tidy Q.π γ O (fun j z => ((P j).code z).bitAt) ∧
      CStg Q False N W (fun _ => .unit) ⊤ (fun j => Lay.cell.prod (γ j)) (fun j x => O j x.2) fun j => (P j).circuit

variable (Q) in
/-- `P` applies `start` `h` times and is nested to a depth of at most `k`. It contains fewer than `2 h` preparation
circuits, itself included; apart from those that it applies, each of them is short. Each level of the nesting has
`poly` qubits in use besides those of one application inside it, so the space is at most `(k + 1) poly`. -/
@[expose] def CNested (start : ∀ j, Preparation (R₀ j)) (h k : Q.par.ι → ℕ) (P : ∀ j, Preparation (R j)) : Prop :=
  (∀ i, 1 ≤ h i) ∧ (∀ j, (start j).Nested (P j) (h (Q.π j)) (k (Q.π j))) ∧ CPrep Q (fun i => 2 * h i - 2) k P

omit [Extra] [Sockets] in
/-- A circuit that applies at least two preparation circuits keeps the bound `a < 2 h`. -/
private theorem applications_lt {w h a : ℕ} (fewer : a < 2 * h) (two : 2 ≤ w) : w * a + 1 < 2 * (w * h) :=
  calc w * a + 1 < w * (a + 1) := by rw [mul_add_one]; omega
    _ ≤ w * (2 * h) := Nat.mul_le_mul_left w fewer
    _ = 2 * (w * h) := mul_left_comm ..

/-- The number of preparation circuits in level `l`, those inside others and the circuit itself included; level `0`
counts `a`. -/
private def levelNodes (w : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | l + 1 => w l * levelNodes w a l + 1

omit [Extra] [Sockets] in
/-- Proof of 32.16, Step 2, and of 37.13, Step 4: there are fewer than `2 h` preparation circuits, as each applies at
least two. -/
private theorem levelNodes_lt {w : ℕ → ℕ} {a h : ℕ} (fewer : a < 2 * h) :
    ∀ k, (∀ l < k, 2 ≤ w l) → levelNodes w a k < 2 * ((∏ l ∈ Finset.range k, w l) * h)
  | 0, _ => by simpa [levelNodes] using fewer
  | k + 1, two => by
    rw [levelNodes, Finset.prod_range_succ, mul_comm _ (w k), mul_assoc]
    exact applications_lt (levelNodes_lt fewer k fun l hl => two l (by omega)) (two k k.lt_succ_self)

omit [Extra] [Sockets] in
/-- Further levels of `b + 2` cells each: the space is the depth times the largest width. -/
private theorem cells_le (q b k l : ℕ) : (q + 2) * (k + 1) + l * (b + 2) ≤ (max q b + 2) * (k + l + 1) :=
  calc _ ≤ (max q b + 2) * (k + 1) + l * (max q b + 2) := by gcongr <;> omega
    _ = _ := by ring

/-- A preparation circuit, with the places of the qubits that are no longer in use and their basis states that occur. -/
private structure LaidOut (R : Type) : Type 1 where
  circuit : Preparation R
  lay : Lay circuit.Z
  occurs : circuit.Z → Prop

/-- The levels of a tower. -/
private noncomputable def tower {R : Type} {C : ℕ → Type} [∀ l, Enc (C l)] {w : ℕ → ℕ} (P : LaidOut R)
    (V : ∀ l, Staged (Fin (w l) → R) (R × C l)) : ℕ → LaidOut R
  | 0 => P
  | l + 1 => ⟨(tower P V l).circuit.node (w l) (V l), (tower P V l).lay.node (w l),
      fun x => ∀ k, (tower P V l).occurs (x.2 k)⟩

omit [Extra] [Sockets] in
private theorem tower_ok {R : Type} {C : ℕ → Type} [∀ l, Enc (C l)] {w : ℕ → ℕ} [∀ l, Enc.Injective (C l)]
    {P : LaidOut R} {V : ∀ l, Staged (Fin (w l) → R) (R × C l)} {g : ℕ}
    (h : P.lay.w = 0 ∧ P.lay.InjOn P.occurs) (hg : P.lay.g = g) : ∀ l, (tower P V l).lay.w = 0 ∧
      (tower P V l).lay.g = levelNodes w g l ∧ (tower P V l).lay.InjOn (tower P V l).occurs
  | 0 => ⟨h.1, hg, h.2⟩
  | l + 1 =>
    have ⟨empty, trash, inj⟩ := tower_ok h hg l
    have next := Lay.node_ok (C := C l) ⟨empty, inj⟩ (w l)
    ⟨next.1, congrArg (w l * · + 1) trash, next.2⟩

namespace CPrep

section
omit [∀ j, Enc.Injective (R j)]

theorem fine (h : CPrep Q N W P) : Q.Fine := have ⟨_, _, _, _, _, h⟩ := h; h.fine

theorem space (h : CPrep Q N W P) : Poly Q.par W := have ⟨_, _, _, _, _, h, _⟩ := h; h

theorem congr (h : CPrep Q N W P) (same : ∀ j, P j = P' j) : CPrep Q N W P' := funext same ▸ h

/-- Polynomial factors of the size are not counted. -/
theorem absorb (h : CPrep Q N W P) (hp : PBd Q.par p) (hN : ∀ i, N i ≤ p i * (N' i + 1)) : CPrep Q N' W P :=
  have ⟨hR, γ, O, hγ, tidy, h⟩ := h; ⟨hR, γ, O, hγ, tidy, h.absorb hp hN⟩

/-- Polynomial factors of the space are not counted. -/
theorem absorbSpace (h : CPrep Q N W P) (hW' : Poly Q.par W') (hp : PBd Q.par p) (hW : ∀ i, W i ≤ p i * (W' i + 1)) :
    CPrep Q N W' P :=
  have ⟨hR, γ, O, hγ, tidy, h⟩ := h; ⟨hR, γ, O, hγ, tidy, h.absorbSpace hW' hp hW⟩

theorem wider (h : CPrep Q N W P) (hW' : Poly Q.par W') (hW : ∀ i, W i ≤ W' i) : CPrep Q N W' P :=
  have ⟨hR, γ, O, hγ, tidy, h⟩ := h; ⟨hR, γ, O, hγ, tidy, h.mono (fun _ => le_rfl) hW' hW⟩

theorem via {N W : Q'.par.ι → ℕ} {R : Q'.all.ι → Type} [∀ j, Enc (R j)] {P : ∀ j, Preparation (R j)}
    (h : CPrep Q' N W P) (hQ : Q.Fine) {φ₀ φ} (hφ : Q.Hom Q' φ₀ φ) :
    CPrep Q (fun i => N (φ₀ i)) (fun i => W (φ₀ i)) fun j => P (φ j) :=
  have ⟨hR, _, _, hγ, tidy, h⟩ := h
  ⟨hR.le hφ.all, _, _, fun _ => hγ _, tidy.pull φ₀ fun j z o => ⟨φ j, z, hφ.comm j, o, rfl, rfl⟩, h.via hQ hφ⟩

theorem weakenPar {α : Q.par.ι → Type} [∀ i, Enc (α i)] {T : ∀ i, α i → Prop} (h : CPrep Q N W P) :
    CPrep (Q.extPar α T) (fun p => N p.1) (fun p => W p.1) fun p => P p.1 :=
  h.via (h.fine.extPar ..) (.weakenPar ..)

/-- A case distinction on the parameters: only one of the circuits is constructed. -/
theorem cases {T : Q.par.ι → Prop} (hQ : Q.Fine) (hT : Poly Q.par T) (hW : Poly Q.par W) (hR : Q.Reg R)
    (h : CPrep (Q.extPar (fun _ => Unit) fun i _ => T i) (fun p => N p.1) (fun p => W p.1) fun p => P p.1)
    (h' : CPrep (Q.extPar (fun _ => Unit) fun i _ => ¬T i) (fun p => N p.1) (fun p => W p.1) fun p => P p.1) :
    CPrep Q N W P := by
  classical
  obtain ⟨-, γ, O, hγ, tidy, h⟩ := h
  obtain ⟨-, γ', O', hγ', tidy', h'⟩ := h'
  refine ⟨hR, fun j => if t : T (Q.π j) then γ ⟨j, (), t⟩ else γ' ⟨j, (), t⟩,
    fun j => if t : T (Q.π j) then O ⟨j, (), t⟩ else O' ⟨j, (), t⟩, fun j => ?_,
    .cases T (tidy.pullOn (fun i t => ⟨i, (), t⟩) fun j z o => ⟨o.1, ⟨j, (), o.1⟩, z, rfl, ?_⟩)
      (tidy'.pullOn (fun i t => ⟨i, (), t⟩) fun j z o => ⟨o.1, ⟨j, (), o.1⟩, z, rfl, ?_⟩),
    .cases hQ hT hW (h.congr fun p => ?_) (h'.congr fun p => ?_)⟩
  · by_cases t : T (Q.π j)
    · simpa only [dite_eq_left t] using hγ ⟨j, (), t⟩
    · simpa only [dite_eq_right t] using hγ' ⟨j, (), t⟩
  · simpa only [dite_eq_left o.1, and_true] using o.2
  · simpa only [dite_eq_right o.1, and_true] using o.2
  · simp only [dite_eq_left p.2.2]
    rfl
  · simp only [dite_eq_right p.2.2]
    rfl

end

/-- A circuit on one cell; the basis states `O` of the register that is not used again occur. -/
theorem ofCell {Λ : Q.all.ι → Type} [∀ j, Enc (Λ j)] [∀ j, Enc.Injective (Λ j)] {O : ∀ j, Λ j → Prop}
    {D : ∀ j, Staged Unit (R j × Λ j)} (hQ : Q.Fine) (hW : Poly Q.par W) (hR : Q.Reg R) (hΛ : Small Q.all Λ O)
    (h : LStg Q False (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => .cell) ⊤ (fun _ => .cell)
      (fun j x => O j x.2) D) : CPrep Q N W fun j => ⟨Λ j, D j, enc⟩ := by
  classical
  have : ∀ j, Fintype (R j) := fun j => have : Finite (R j) := Set.finite_univ_iff.1 (hR.finite j); .ofFinite _
  have : ∀ j, Fintype {y // O j y} := fun j => (hΛ.finite j).fintype
  have cell : LStg Q False (fun _ => 0) (fun _ => 0) (fun _ => 2) _ _ _ _ _ :=
    h.widen (.const 2) fun _ => one_le_two
  have fresh := cell.before (α' := fun _ => .unit) (P₁ := ⊤) (LStgX.recast hQ (.const 2)
    (fun _ => ⟨rfl, fun _ k _ => by cases k <;> simp [Lay.comap, Lay.unit, Lay.cell, enc, Lay.code_nil], nofun⟩)
    (fun _ => ⟨zero_le_two, fun _ _ _ _ => Subtype.ext rfl⟩) (fun j => ⟨one_le_two, cell.src_inj j⟩)
    (fun _ _ => id) nofun)
  have split := fresh.after (β' := fun _ => Lay.cell.prod .junk) (LJob.opened <| LStgX.mapOn (.shed hQ hR hΛ.reg)
    (fun j => ⟨one_le_two, rfl, cell.tgt_inj j⟩)
    (fun j => ⟨one_le_two, rfl, Lay.injOn_cell_prod (Lay.inj_junk.injOn _)⟩)
    (fun j x o => ⟨o, (x.1, ⟨x.2, o⟩), ⟨rfl, fun _ _ _ => rfl, nofun⟩, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩) nofun)
  exact ⟨hR, fun _ => .junk, O, fun _ => ⟨rfl, Lay.inj_junk.injOn _⟩, .junk .refl,
    (split.cjob hW (.const 2) (fun _ => zero_le) fun _ => by omega).absorb (.const 0) fun _ => zero_le⟩

/-- `w` applications of `P`, then a short circuit on the distinguished registers. The space is that of one application
and `w + 2` cells. -/
theorem node {V : ∀ j, Staged (Fin (w (Q.π j)) → R j) (R' j × C j)} (h : CPrep Q N W P) (hw : PolyU Q.par w)
    (hR' : Q.Reg R') (hC : Q.Reg C) (hV : QStg Q False ⊤ ⊤ V) :
    CPrep Q (fun i => w i * (N i + 1)) (fun i => W i + 1) fun j => (P j).node (w (Q.π j)) (V j) := by
  obtain ⟨hR, γ, O, hγ, tidy, hW, q, hq, h⟩ := h
  obtain ⟨g, hg⟩ := LStgX.exists_g h (g := fun _ => 0) fun _ => rfl
  have built := LStgX.node (Z := fun _ => 0) (H := fun _ => 0) (N := N) (g := g)
    (S := fun i => ((q i + 2) * (W i + 1) : ℕ)) h.fine hw hR hR' hC h.win h.weakenPar
    (fun j => ⟨(hγ j).1, (Nat.zero_add _).symm.trans (hg j), (hγ j).2⟩) hV
  have window i : w i * 1 + ((q i + 2) * (W i + 1) + 2) ≤ (max (q i) (w i) + 2) * (W i + 1 + 1) := by
    have := cells_le (q i) (w i) (W i) 1
    omega
  have tidy := tidy.node (C := C) (w := w) fun j => ⟨(hγ j).1, (Nat.zero_add _).symm.trans (hg j)⟩
  exact ⟨hR', _, _, fun j => Lay.node_ok (hγ j) _, tidy, (LJob.cjob built (hW.nat_add (.const 1))
    ((hq.bd.max hw.bd).add (.const 2)) (fun i => Nat.cast_le.2 (le_trans (by omega) (window i))) window).absorb
    (.const 2) fun i => by nlinarith [Nat.zero_le (w i * N i)]⟩

omit [∀ j, Enc.Injective (R j)] in
/-- A short circuit on the distinguished register, and a measurement. -/
theorem born {Y : Q.all.ι → Type} [∀ j, Enc (Y j)] {D : ∀ j, Staged (R j) (R' j)} (h : CPrep Q N W P)
    (hD : QStg Q False ⊤ ⊤ D) {out : ∀ j, R' j → Y j} (ho : Poly (Q.on R') fun p => out p.1 p.2.1) :
    CTrial Q N W fun j => ((Trial.born ((P j).circuit ⨾ onFst fun _ => D j) fun x => out j x.1).leaving
      fun x => (enc (x.1, (P j).code x.2)).bitAt).keeping := by
  classical
  obtain ⟨hR, γ, O, hγ, tidy, h⟩ := h
  have hR' : Q.Reg R' := hD.tgt.small
  have : ∀ j, Fintype (R' j) := fun j => have : Finite (R' j) := Set.finite_univ_iff.1 (hR'.finite j); .ofFinite _
  let δ j : Lay (R' j × (P j).Z) := ((γ j).prod .junk).comap Prod.swap
  have inj j : (δ j).InjOn fun x => O j x.2 := Lay.Inj.comap ((hγ j).2.prod (Lay.inj_junk.injOn ⊤))
    (f := fun x : {x : R' j × (P j).Z // O j x.2} => ⟨x.1.swap, x.2, trivial⟩)
    fun _ _ same => Subtype.ext (Prod.swap_injective (congrArg Subtype.val same))
  have measured : CStg Q False N W (fun _ => .unit) ⊤ (fun j => .mark Prod.fst (δ j)) (fun j x => O j x.2)
      fun j => (P j).circuit ⨾ onFst fun _ => D j := h.imp fun {S e} two h => by
    obtain ⟨g, hg⟩ := LStgX.exists_g h (g := fun _ => 0) fun _ => rfl
    have trash j : (γ j).w = 0 ∧ (γ j).g = g (Q.π j) := ⟨(hγ j).1, (Nat.zero_add _).symm.trans (hg j)⟩
    have operate : LStg Q False N S e _ _ _ _ _ := ((LStgX.small h.fine hD).above (fun j => (hγ j).2) trash).fit
      (p := 0) (fun _ => le_rfl) (fun _ => zero_le) h.win fun _ => one_le_two.trans (two _)
    have copy := LStgX.under (LJob.opened <| LStgX.move (rev := False) (P := ⊤) (LOpX.remark (N := N) (S := S)
      (c := fun _ x => x) (δ := fun _ => .unit) (d := fun _ _ => ()) (f := fun _ x => x) h.fine hR' .var
      (fun _ => rfl) h.win fun _ => two _)) (fun j => (hγ j).2) trash
    refine ((LStgX.after h (LStgX.recast h.fine h.win (fun j => ?_) (fun j => ⟨LJob.tgt_le h j, LJob.tgt_inj h j⟩)
      (fun j => ⟨operate.src_le j, operate.src_inj j⟩) (fun _ _ o => ⟨trivial, o⟩) nofun)).seq operate).after
      (copy.asMap (fun j => ⟨operate.tgt_le j, rfl, operate.tgt_inj j⟩) (fun j => ⟨?_, ?_, (inj j).mark _⟩)
        (fun j x o => ⟨o.2, x.swap, x.swap, ⟨o.2, trivial⟩, ?_, ?_, by simp [Ket.ctl, funMatrix_apply],
          fun b hb => by simpa [Ket.ctl, funMatrix_apply, Prod.ext_iff] using hb⟩) nofun)
    · exact (Lay.agree_swap (hγ j).1).on _
    · change 1 + (γ j).w ≤ _
      exact (congrArg (1 + ·) (hγ j).1).trans_le (one_le_two.trans (two _))
    · change 0 + ((γ j).g + 1) = (γ j).g + 1
      exact Nat.zero_add _
    · exact Lay.same_swapped (hγ j).1 x
    · exact Lay.same_copy (hγ j).1 x
  have ⟨g, hg⟩ := h.exists_g
  let parts j (x : R' j × (P j).Z) := (x.1, (P j).code x.2)
  have left : Lay.Tidy Q.π δ (fun j x => O j x.2) fun j x => (enc (parts j x)).bitAt :=
    .prod (w := 0) ((tidy.pull id fun j x o => ⟨j, x.2, rfl, o, rfl, rfl⟩).trans (.snd (b := parts) .refl))
      (.junk (.fst (b := parts) .refl)) fun j _ _ => ⟨(hγ j).1, (Nat.zero_add _).symm.trans (hg j)⟩
  have ⟨_, _, _, long⟩ := measured
  exact .born measured (fun j => (Nat.add_zero _).trans (hγ j).1)
    (fun j => (inj j).mono fun _ o => LStgX.reached long j trivial o) (hR'.mono fun _ _ _ => trivial)
    (ho.feed (f := out) Ctx.Le.refl.ext .var fun _ => trivial) (.fst (b := parts) .refl)
    (left.mono fun j _ o => LStgX.reached long j trivial o)

end CPrep

namespace CNested

section
omit [∀ j, Enc.Injective (R j)]

theorem refl (first : CPrep Q (fun _ => 0) (fun _ => 0) P) : CNested Q P (fun _ => 1) (fun _ => 0) P :=
  ⟨fun _ => le_rfl, fun _ => .start _, first⟩

/-- The size is at most `h poly(T)`; if the depth is at most `poly(T)`, so is the space. -/
theorem cprep (nested : CNested Q start h k P) (depth : PBd Q.par k) : CPrep Q h (fun _ => 0) P :=
  (nested.2.2.absorb (.const 2) fun _ => by omega).absorbSpace (.const 0) depth fun _ => by omega

theorem congr (nested : CNested Q start h k P) (count : ∀ i, h i = h' i) (same : ∀ j, P j = P' j) :
    CNested Q start h' k P' :=
  funext count ▸ funext same ▸ nested

theorem mono (nested : CNested Q start h k P) (hk : Poly Q.par k') (le : ∀ i, k i ≤ k' i) : CNested Q start h k' P :=
  ⟨nested.1, fun j => (nested.2.1 j).mono (le _), nested.2.2.wider hk le⟩

theorem weakenPar {α : Q.par.ι → Type} [∀ i, Enc (α i)] {T : ∀ i, α i → Prop} (nested : CNested Q start h k P) :
    CNested (Q.extPar α T) (fun p => start p.1) (fun p => h p.1) (fun p => k p.1) fun p => P p.1 :=
  ⟨fun _ => nested.1 _, fun _ => nested.2.1 _, nested.2.2.weakenPar⟩

theorem cases {T : Q.par.ι → Prop} (hQ : Q.Fine) (hT : Poly Q.par T) (hk : Poly Q.par k) (hR : Q.Reg R)
    (yes : CNested (Q.extPar (fun _ => Unit) fun i _ => T i) (fun p => start p.1) (fun p => h p.1) (fun p => k p.1)
      fun p => P p.1)
    (no : CNested (Q.extPar (fun _ => Unit) fun i _ => ¬T i) (fun p => start p.1) (fun p => h p.1) (fun p => k p.1)
      fun p => P p.1) : CNested Q start h k P :=
  ⟨fun i => (em (T i)).elim (yes.1 ⟨i, (), ·⟩) (no.1 ⟨i, (), ·⟩),
    fun j => (em (T (Q.π j))).elim (yes.2.1 ⟨j, (), ·⟩) (no.2.1 ⟨j, (), ·⟩), .cases hQ hT hk hR yes.2.2 no.2.2⟩

theorem ite {T : Q.par.ι → Prop} [DecidablePred T] (hT : Poly Q.par T) (yes : CNested Q start h k P)
    (no : CNested Q start h' k P') :
    CNested Q start (fun i => if T i then h i else h' i) k fun j => if T (Q.π j) then P j else P' j :=
  cases yes.2.2.fine hT yes.2.2.space yes.2.2.1
    (yes.weakenPar.congr (fun p => (ite_eq_left p.2.2).symm) fun p => (ite_eq_left p.2.2).symm)
    (no.weakenPar.congr (fun p => (ite_eq_right p.2.2).symm) fun p => (ite_eq_right p.2.2).symm)

end

/-- A circuit that applies at least two preparation circuits. -/
theorem node {V : ∀ j, Staged (Fin (w (Q.π j)) → R j) (R' j × C j)} (nested : CNested Q start h k P)
    (hw : PolyU Q.par w) (two : ∀ i, 2 ≤ w i) (hR' : Q.Reg R') (hC : Q.Reg C) (hV : QStg Q False ⊤ ⊤ V) :
    CNested Q start (fun i => w i * h i) (fun i => k i + 1) fun j => (P j).node (w (Q.π j)) (V j) :=
  have fewer i : w i * (2 * h i - 2 + 1) + 1 < 2 * (w i * h i) :=
    applications_lt (by have := nested.1 i; omega) (two i)
  ⟨fun i => by have := fewer i; beta_reduce; omega, fun j => (nested.2.1 j).node (two _) _,
    (nested.2.2.node hw hR' hC hV).absorb (.const 1) fun i => by have := fewer i; beta_reduce; omega⟩

/-- A tower: `P (l + 1)` consists of `w l` applications of `P l` and a short circuit. -/
theorem levels {k₀ b : Q.par.ι → ℕ} {w : Q.par.ι → ℕ → ℕ} {C : Q.all.ι → ℕ → Type} [∀ j l, Enc (C j l)]
    [∀ j l, Enc.Injective (C j l)] {P : ∀ j, ℕ → Preparation (R j)}
    {V : ∀ j l, Staged (Fin (w (Q.π j) l) → R j) (R j × C j l)} (hk : PolyU Q.par k) (hb : PolyU Q.par b)
    (hw : PolyU (Q.round k).par fun p => w p.1 p.2.1.n) (pos : ∀ i, ∀ l < k i, 2 ≤ w i l ∧ w i l ≤ b i)
    (h₀ : CNested Q start h k₀ (P · 0)) (hV : QStg (Q.round k) False ⊤ ⊤ fun p => V p.1 p.2.1.n)
    (hC : (Q.round k).Reg fun p => C p.1 p.2.1.n)
    (step : ∀ j, ∀ l < k (Q.π j), P j (l + 1) = (P j l).node (w (Q.π j) l) (V j l)) :
    CNested Q start (fun i => (∏ l ∈ Finset.range (k i), w i l) * h i) (fun i => k₀ i + k i)
      fun j => P j (k (Q.π j)) := by
  obtain ⟨copies, inner, hR, γ, O, hγ, tidy₀, hk₀, q, hq, h₀⟩ := h₀
  let N i := 2 * h i - 2
  obtain ⟨g, hg⟩ := LStgX.exists_g h₀ (g := fun _ => 0) fun _ => rfl
  let T j := tower ⟨P j 0, γ j, O j⟩ (V j)
  have ok j l := tower_ok (P := ⟨P j 0, γ j, O j⟩) (V := V j) (hγ j) ((Nat.zero_add _).symm.trans (hg j)) l
  have tidy l : Lay.Tidy Q.π (T · l |>.lay) (T · l |>.occurs) fun j z => ((T j l).circuit.code z).bitAt := by
    induction l with
    | zero => exact tidy₀
    | succ l ih =>
      exact ih.node (C := (C · l)) (w := (w · l)) (g := fun i => levelNodes (w i) (g i) l)
        fun j => (ok j l).imp_right And.left
  have same j : ∀ l ≤ k (Q.π j), (T j l).circuit = P j l := fun l => by
    induction l with
    | zero => exact fun _ => rfl
    | succ l ih => exact fun le => by rw [step j l le, ← ih (Nat.le_of_succ_le le)]; rfl
  let e i := (q i + 2) * (k₀ i + 1)
  let S i : ℕ∞ := e i
  let task j l : CellTask := ⟨.unit, ⊤, Lay.cell.prod (T j l).lay, fun x => (T j l).occurs x.2, (T j l).circuit.circuit⟩
  have hQ := h₀.fine
  have win {Γ : Ctx} {φ l} (hφ : Γ.Le Q.par φ) (hl : PolyU Γ l) : Poly Γ fun p => e (φ p) + l p * (b (φ p) + 2) :=
    (h₀.win.le hφ).nat_add (hl.toPoly.nat_mul ((hb.toPoly.le hφ).nat_add (.const 2)))
  have he := win (Ctx.Le.refl.ext (α := fun _ => UnaryNumber) (P := fun i l => l.n ≤ k i)) Poly.var.un_n
  have one i l : 1 ≤ levelNodes (w i) (N i + 1) l := by cases l <;> exact Nat.succ_pos _
  have bottom : LJob False Q (fun _ => 0) (fun _ => 0) (fun i => levelNodes (w i) (N i + 1) 0 - 1) S
      (fun i => e i + 0 * (b i + 2)) (task · 0) :=
    (h₀.mono (fun _ => le_rfl) (fun _ => le_rfl) fun _ => le_rfl).widen (win .refl (.const (UnaryNumber.mk 0)))
      fun _ => Nat.le_add_right ..
  have nodes i l : 0 + 1 + w i l * (levelNodes (w i) (N i + 1) l - 1 + 1) =
      levelNodes (w i) (N i + 1) (l + 1) - 1 + 1 := by
    rw [Nat.sub_add_cancel (one ..), Nat.sub_add_cancel (one ..), levelNodes, add_comm]
  have fewer i : levelNodes (w i) (N i + 1) (k i) < 2 * ((∏ l ∈ Finset.range (k i), w i l) * h i) :=
    levelNodes_lt (by have := copies i; unfold N; omega) (k i) fun l hl => (pos i l hl).1
  have window i : e i + k i * (b i + 2) ≤ (max (q i) (b i) + 2) * (k₀ i + k i + 1) := cells_le ..
  refine ⟨fun i => by have := fewer i; beta_reduce; omega,
    fun j => (inner j).levels (fun l hl => (pos _ l hl).1) (step j),
    CPrep.congr (P := fun j => (T j (k (Q.π j))).circuit) ⟨hR, _, _, fun j => (ok j _).imp_right And.right,
    .at_stage (A := fun j l => (T j l).circuit.Z) fun l => (tidy l).mono fun _ _ => And.right,
    ((LJob.natRec (S := fun i _ => S i) (e := fun i l => e i + l * (b i + 2)) (t := task) (N := fun _ _ => 0)
      (N' := fun i l => levelNodes (w i) (N i + 1) l - 1) (w := w) hk he bottom ?_
      fun i l _ => (nodes i l).le).absorb (.const 1) fun i => by have := fewer i; beta_reduce; omega).cjob
      (hk₀.nat_add hk.toPoly) ((hq.bd.max hb.bd).add (.const 2))
      (fun i => Nat.cast_le.2 (le_self_add.trans (window i))) window⟩ fun j => same j _ le_rfl⟩
  let Γ := QCtx.succ False Q k (fun i _ => S i) (fun i l => e i + l * (b i + 2)) task
  have fine : Γ.Fine := (hQ.round k).code ..
  have down : Γ.Hom (Q.round k) _ _ := .weakenCode ..
  have base := down.trans (.weakenPar ..)
  have up := QCtx.Hom.weakenPar Γ (fun p => Fin (w p.1.1.1 p.1.1.2.1.n)) fun _ _ => True
  have built := LStgX.node (Q := Γ) (P := fun p => (T p.1.1.1 p.1.1.2.1.n).circuit)
    (γ := fun p => (T p.1.1.1 p.1.1.2.1.n).lay) (O := fun p => (T p.1.1.1 p.1.1.2.1.n).occurs)
    (e := fun p => e p.1.1.1 + p.1.1.2.1.n * (b p.1.1.1 + 2)) (Z := fun p => p.1.2.2.1) (H := fun p => p.1.2.2.2)
    (N := fun _ => 0) (S := fun p => S p.1.1.1) (g := fun p => levelNodes (w p.1.1.1) (g p.1.1.1) p.1.1.2.1.n)
    fine (hw.le down.par) (hR.le base.all) (hR.le base.all) (hC.le down.all) (win base.par (Poly.var.un_n.le down.par))
    (LJob.pred he (fine.extPar ..) up (up.trans base).all (fun _ => rfl) hQ) (fun p => ok _ _) (hV.via fine.ok down)
  exact (built.absorb ((PBd.const 2).mul (hb.bd.le base.par)) fun p => by
    have := (pos _ _ p.1.1.2.2).2
    dsimp only
    omega).widen (win base.par (Poly.var.un_n.un_succ.le down.par)) fun p => by
      have := (pos _ _ p.1.1.2.2).2
      rw [Nat.succ_mul]
      dsimp only
      omega

end CNested

end QL
