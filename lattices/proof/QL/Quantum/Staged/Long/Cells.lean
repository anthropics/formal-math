/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Staged.LongRules.Uniform
import QL.Comb.Fun
import QL.Quantum.Stages.Rules.Mat
public import QL.Quantum.Staged.Long.Spell

/-! # The gates of a staged long circuit, on finitely many wires -/

public section

namespace QL

open QL.BinaryTree Ins Site

variable {X : Type} {A B : X → Type} {α : ∀ k, Lay (A k)} {β : ∀ k, Lay (B k)} {P : ∀ k, A k → Prop}
  {P' : ∀ k, B k → Prop} {C : ∀ k, Staged (A k) (B k)} {inp : X → BinaryTree} {l e S} {c : ℕ} {o}

open Classical in
private theorem Carries.spelt [Extra] [Sockets] [NeZero c] (H : Carries False l e S inp fun k => ⟨α k, P k, β k, P' k,
    C k⟩)
    (k₀ : X) (inj : inp.Injective) (spell : Spelled c l o) (hg : ∀ k, (α k).g = 0) (nar : ∀ k, (α k).Narrow c)
    (short : ∀ k, 2 * (inp k).size ≤ c) : ∃ lay', Compiles ((Gate.ops Site False kept).hardware Unit False)
      (Circ.on ((track o 0 0).flatMap (At.circ c)) Slot.site) C
      (fun a => if P a.1 a.2 then some ((), (α a.1).seat (tapes [inp a.1]) a.2) else none) lay' ∧
        ∀ k t y, lay' ⟨k, t⟩ = some y → P' k t ∧ y.2 = (β k).seat (tapes [inp k]) t := by
  have main := spell.compiles_gates (top := 0) (hg k₀ ▸ (H.box k₀).keeps)
    (H.run id 0 hg _ _ id (fun _ => ()) fun _ _ e => inj (congrArg Prod.fst e))
  refine ⟨_, cast (congrArg (Compiles _ _ _ · _) (funext fun ⟨k, a⟩ => ?_)) main, fun k t y hy => ?_⟩
  · dsimp only
    split
    · have narrow := (Slot.narrow_iff (b := c) ((α k).seat (tapes [inp k]) a)).2 fun ⟨z, t⟩ i hi => by
        have := length_prefixCode (inp k)
        have := short k
        cases z <;> (try simp only [Lay.seat_loc]) <;> simp [Lay.seat, start, nar k a _ i hi, show
            (inp k).prefixCode.length ≤ i by omega]
      exact Option.map_eq_some_iff.2 ⟨((), _), mem_narrowed.2 (congrArg (Option.map _) (Lay.mem_seats.2 ⟨‹_›, narrow⟩)),
        congrArg _ narrow⟩
    · simp [Seats.places, Lay.seated, *]
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨_, seated, e⟩ := Option.map_eq_some_iff.1 (mem_narrowed.1 hu)
    obtain ⟨occurs, rfl⟩ := Lay.mem_seats.1 seated
    exact ⟨occurs, (Prod.mk.inj e).2.symm⟩

theorem Cells.closed {n b : ℕ} : Lined.Closed (Subtype.val : Cells n b → Site) :=
  .of fun _ w j step => ⟨⟨w, step.1 ▸ j.2.1, (Nat.le.intro (Eq.symm step.2)).trans_lt j.2.2⟩, rfl, step⟩

section
variable [Extra] [Sockets] {Q : QCtx} {N e m : Q.par.ι → ℕ} {S : Q.par.ι → ℕ∞} {A B : Q.all.ι → Type}
    {α : ∀ j, Lay (A j)}
  {β : ∀ j, Lay (B j)} {P : ∀ j, A j → Prop} {P' : ∀ j, B j → Prop} {C : ∀ j, Staged (A j) (B j)}

variable (Q N e m S α P β P' C) in
open Classical in
/-- The gates `D i` on `n i` cells of `b i` qubits carry out the circuits `C j`. -/
abbrev Gated (b n p : Q.occ.ι → ℕ) (D : ∀ i, Circ (Cells (n i) (b i))) : Prop :=
  @Streamed Q Sockets.allowed N b n p D ∧ Poly Q.occ n ∧
    (∀ i : Q.occ.ι, m i ≤ b i ∧ e i ≤ n i ∧ n i ≤ (N i + 1) * p i + e i) ∧
    (∀ (i : Q.occ.ι) (s : ℕ), S i = s →
      ((D i).on Subtype.val).space (Site.cell (.loc, 0) (b i)) ∅ ≤ (s + e i + 1) * p i) ∧
    (∀ i : Q.occ.ι, S i ≠ ⊤ → (D i).Pairwise (Gate.Spares (·.1.kept))) ∧
    ∀ i : Q.occ.ι, ∃ lay', Compiles ((Gate.ops (Cells (n i) (b i)) False (·.1.kept)).hardware Unit False) (D i)
      (fun j : Q.Over i => C j) (fun a => if P a.1 a.2 then
        some ((), (α a.1).seat (tapes [Q.all.inp a.1]) a.2 ∘ Subtype.val) else none) lay' ∧
      ∀ j t y, lay' ⟨j, t⟩ = some y → P' j t ∧ y.2 = (β j).seat (tapes [Q.all.inp j]) t ∘ Subtype.val ∧
        Function.extend Subtype.val y.2 (fun _ => false) = (β j).seat (tapes [Q.all.inp j]) t

variable (hN : Poly Q.par N) (eg : ∀ j, (α j).g = 0) (hm : PBd Q.par m) (nar : ∀ j, (α j).Narrow (m (Q.π j)))
  (inj : ∀ j j', Q.π j = Q.π j' → Q.all.inp j = Q.all.inp j' → j = j')
include hN eg hm nar inj

open Classical in
/-- The gates of a staged long circuit. The register `α` has no trash cells and uses the first `m` positions of its
cells; the input and the parameters determine the member of the family. -/
theorem LStg.exists_gates (h : LStg Q False N S e α P β P' C) : ∃ b n p D, Gated Q N e m S α β P P' C b n p D := by
  let _ := Sockets.allowed
  obtain ⟨μ, l, hμ, unf, carries⟩ := h.prog
  replace carries i : Carries.At False Q i (l i) (e i) (S i * (μ i + 1 : ℕ)) fun j => ⟨α j, P j, β j, P' j, C j⟩ :=
    carries i
  obtain ⟨b, n, p, D, streamed, sized, hn, _, o, spelled⟩ := exists_streamed h.fine.ok hμ unf
    (fun j => eg j ▸ (carries _).box ⟨j, rfl⟩) hm
  refine ⟨b, n, p, D, streamed, hn hN h.win,
    fun i => ⟨sized.narrow_le i, sized.window_le i, sized.cells_le i⟩, sized.space_le, ?_, ?_⟩
  · rintro ⟨_, j, rfl⟩ finite
    obtain ⟨spell, on⟩ := spelled (Q.at j)
    have above := ((carries _).box ⟨j, rfl⟩).forward _
      (ENat.natCast_toNat (WithTop.mul_ne_top finite (ENat.natCast_ne_top _))).ge
    simp only [eg] at above
    have spares : List.Pairwise (Gate.Spares Site.kept) ((D (Q.at j)).on Subtype.val) :=
      on ▸ List.pairwise_map.2 ((spell.spares above 0).imp fun h _ hw kept written => by
        obtain ⟨w, read, rfl⟩ := List.mem_map.1 (Gate.probed_map .. ▸ hw)
        exact h w read kept ((List.mem_map_of_injective Slot.site_injective).1 (Gate.targets_map .. ▸ written)))
    exact (List.pairwise_map.1 spares).imp
      fun h w hw kept written =>
      h _ (Gate.probed_map .. ▸ List.mem_map_of_mem hw) kept (Gate.targets_map .. ▸ List.mem_map_of_mem written)
  rintro ⟨_, j₀, rfl⟩
  obtain ⟨spell, on⟩ := spelled (Q.at j₀)
  have there (j : Q.Over (Q.π j₀)) : Q.at j = Q.at j₀ := Subtype.ext j.2
  obtain ⟨lay', main, reads⟩ := Carries.spelt (carries _) ⟨j₀, rfl⟩
    (fun j j' e => Subtype.ext (inj _ _ (j.2.trans j'.2.symm) e)) spell (fun j => eg j)
    (fun j => (nar j).mono ((congrArg m j.2).trans_le (sized.narrow_le (Q.at j₀)))) fun j => there j ▸
      streamed.input_le j
  rw [← on] at main
  refine ⟨_, cast (congrArg (Compiles _ _ _ · _) (funext fun ⟨j, a⟩ => ?_))
      (main.inside Subtype.val_injective Cells.closed),
    fun j t y hy => ?_⟩
  · dsimp only
    split
    · refine (Ops.Place.inside_eq_some Subtype.val_injective).2 (Prod.ext rfl ((Function.Injective.extend_eq_iff
        Subtype.val_injective).2 ⟨rfl, fun ⟨⟨z, t⟩, k⟩ out => by_contra fun set => out ⟨_, ?_⟩ rfl⟩).symm)
      have := length_prefixCode (Q.all.inp j)
      have := there j ▸ streamed.input_le j
      have := streamed.pos (Q.at j₀)
      have := eg j
      have := ((carries _).box j).src.trans (sized.window_le (Q.at j₀))
      have := nar j a
      have := (congrArg m j.2).trans_le (sized.narrow_le (Q.at j₀))
      cases z <;> (try simp only [Lay.seat_loc] at *) <;> simp [Lay.seat, start] at * <;> grind
    · rfl
  · obtain ⟨z, hz, placed⟩ := Option.bind_eq_some_iff.1 hy
    obtain rfl := (Ops.Place.inside_eq_some Subtype.val_injective).1 placed
    exact (reads j t _ hz).imp_right fun e => ⟨by rw [← e, Function.extend_comp Subtype.val_injective], e⟩

end

end QL
