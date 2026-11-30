/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Staged.LongRules.Basic
public import QL.Quantum.Listing.Reversible.Typed
public import QL.Quantum.Stream.Term.Emit
public import QL.Quantum.Stream.Term.Space
import QL.Comb.Fun
import QL.Comb.List.Blocks

/-! # Long circuits are streamed lists of our gates (P01 Definition A.8, Definition 32.1)

The gates are computed one after the other from the parameters. -/

public section

namespace QL

open QL.BinaryTree

/-! ## Registers on short cells -/

namespace Lay

variable {A B : Type} {α : Lay A} {β : Lay B} {b : ℕ}

/-- Only the first `b` positions of the cells are used. -/
@[expose] def Narrow (α : Lay A) (b : ℕ) : Prop := ∀ a k i, b ≤ i → α.work a k i = false ∧ α.trash a k i = false

theorem Narrow.mono {b' : ℕ} (h : α.Narrow b) (le : b ≤ b') : α.Narrow b' := fun a k i hi => h a k i (le.trans hi)

theorem Narrow.unit : unit.Narrow b := fun _ _ _ _ => ⟨rfl, rfl⟩

theorem Narrow.cell [Enc A] (h : ∀ a : A, 2 * leafCount a ≤ b) : (cell (A := A)).Narrow b := fun a _ i hi => by
  have := (enc a).length_prefixCode; have := h a
  exact ⟨by simp [Lay.cell, code, show (enc a).prefixCode.length ≤ i by unfold leafCount at *; omega], rfl⟩

theorem Narrow.prod (h : α.Narrow b) (h' : β.Narrow b) : (α.prod β).Narrow b := fun x k i hi => by
  constructor <;> simp only [Lay.prod] <;> split <;> simp [h _ _ _ hi, h' _ _ _ hi]

theorem Narrow.pi (h : α.Narrow b) (n : ℕ) : (α.pi n).Narrow b := fun x k i hi => by
  constructor <;> simp only [Lay.pi] <;> split <;> simp [h _ _ _ hi]

theorem Narrow.comap (h : α.Narrow b) (f : B → A) : (α.comap f).Narrow b := fun _ => h _

end Lay

/-! ## Finitely many cells -/

/-- The first `β` positions of the first `n` cells of each zone. -/
abbrev Cells (n β : ℕ) : Type := {w : Site // w.1.2 < n ∧ w.2 < β}

noncomputable instance {n β : ℕ} : Fintype (Cells n β) :=
  have : Finite (Cells n β) := (((Set.toFinite {Zone.loc, .work, .trash}).prod (Set.finite_Iio n)).prod
    (Set.finite_Iio β)).subset fun ⟨⟨z, _⟩, _⟩ h => ⟨⟨by cases z <;> simp, h.1⟩, h.2⟩
  .ofFinite _

/-- The local cell holds the input `x`; all other qubits are in the state `|0⟩`. -/
@[expose] def Site.start (x : BinaryTree) (s : Site) : Bool := decide (s.1 = (.loc, 0)) && x.prefixCode.getD s.2 false

/-- The parameters that occur. -/
abbrev QCtx.occ (Q : QCtx) : Ctx := Q.par.sub (· ∈ Set.range Q.π)

theorem QCtx.Ok.unary_occ {Q : QCtx} (hQ : Q.Ok) : Q.occ.Unary := fun _ hk =>
  have ⟨_, hm, le⟩ := hQ.unary _ hk.of_sub
  ⟨_, hm.weakenSub, fun i => by simpa [i.2] using le i.1⟩

/-- The parameters of an input. -/
abbrev QCtx.at (Q : QCtx) (j : Q.all.ι) : Q.occ.ι := ⟨Q.π j, j, rfl⟩

/-- The first `β` qubits of a cell. -/
@[expose] def Site.cell (c : Zone × ℕ) (β : ℕ) : Finset Site := {c} ×ˢ Finset.range β

/-! ## The state in which the cells hold the input -/

/-- The cells hold `a`, and all other wires are in the state `|0⟩`. -/
@[expose] def Lay.state {A : Type} (α : Lay A) (a : A) : Site → Bool := α.seat (tapes []) a

theorem Lay.Inj.state {A : Type} {α : Lay A} (h : α.Inj) : α.state.Injective := h.seat _

theorem Lay.seat_loc {A : Type} (α : Lay A) (x a t i) :
    α.seat (tapes [x]) a ((.loc, t), i) = Site.start x ((.loc, t), i) := by cases t <;> cases i <;> rfl

theorem Lay.seat_unit (x a) : unit.seat (tapes [x]) a = Site.start x :=
  funext fun ⟨⟨z, _⟩, _⟩ => by cases z; exacts [seat_loc .., rfl, rfl]

@[simp] theorem Lay.state_loc {A : Type} (α : Lay A) (a t i) : α.state a ((.loc, t), i) = false := by cases i <;> rfl

variable [Extra] [Sockets]
attribute [local instance] Sockets.allowed

/-! ## The lists of gates -/

variable {Q : QCtx} {N e m : Q.par.ι → ℕ} {S : Q.par.ι → ℕ∞}

/-- The lists `D i` of at most `(N i + 1) poly` gates on `n i` cells of `b i` qubits are computed gate by gate from the
parameters. -/
structure Streamed (Q : QCtx) [Allowed] (N : Q.par.ι → ℕ) (b n p : Q.occ.ι → ℕ) (D : ∀ i, Circ (Cells (n i) (b i))) :
    Prop where
  width : PolyU Q.occ b
  factor : PBd Q.occ p
  streams : Streams Q.occ D
  input_le : ∀ j, 2 * (Q.all.inp j).size ≤ b (Q.at j)
  pos : ∀ i, 0 < n i
  wf : ∀ i, (D i).WF
  length_le : ∀ i : Q.occ.ι, (D i).length ≤ (N i + 1) * p i

variable (S e m) in
/-- The numbers of cells and qubits; if `S` is finite, the space of the gates `D i` without an output register is at
most `(S + e + 1) poly` (Definition 32.1). -/
structure CellBounds (b n p : Q.occ.ι → ℕ) (D : ∀ i, Circ (Cells (n i) (b i))) (N : Q.par.ι → ℕ) : Prop where
  narrow_le : ∀ i : Q.occ.ι, m i ≤ b i
  window_le : ∀ i : Q.occ.ι, e i ≤ n i
  cells_le : ∀ i : Q.occ.ι, n i ≤ (N i + 1) * p i + e i
  space_le : ∀ (i : Q.occ.ι) (s : ℕ), S i = s →
    ((D i).on Subtype.val).space (Site.cell (.loc, 0) (b i)) ∅ ≤ (s + e i + 1) * p i

omit [Extra] [Sockets] in
/-- The places of the steps. -/
private theorem track_bounds {W o x top} (tidy : Ins.Tidy W o x top) :
    (Ins.track o x top).Pairwise (fun a a' => max a.2.2 (a.2.1 + 1) ≤ max a'.2.2 (a'.2.1 + 1)) ∧
      ∀ a ∈ Ins.track o x top, top ≤ a.2.2 ∧ max a.2.2 (a.2.1 + 1) ≤ a.2.1 + W := by
  induction o generalizing x top with
  | nil => exact ⟨.nil, nofun⟩
  | cons i o ih =>
    obtain ⟨times, near⟩ := ih tidy.2
    exact ⟨.cons (fun a ha => (near a ha).1.trans (le_max_left ..)) times, List.forall_mem_cons.2
      ⟨⟨le_rfl, tidy.1.2⟩, fun a ha => (near a ha).imp_left (le_max_left ..).trans⟩⟩

omit [Extra] [Sockets] in
private theorem head_le {o x top} : ∀ a ∈ Ins.track o x top, a.2.1 ≤ x + o.length := by
  induction o generalizing x top with
  | nil => nofun
  | cons i o ih =>
    have := Ins.after_le i x
    exact List.forall_mem_cons.2 ⟨Nat.le_add_right .., fun a ha => (ih a ha).trans (by simp; omega)⟩

section
variable {μ : Q.par.ι → ℕ} {l : Q.par.ι → List Ins} (ok : Q.Ok) (hμ : PBd Q.par μ)
  (unf : Unfolds Q.par (fun _ => 0) (fun _ => 0) N μ l) {w w' g' : Q.all.ι → ℕ}
  (box : ∀ j, LBox (l (Q.π j)) (e (Q.π j)) (S (Q.π j) * (μ (Q.π j) + 1 : ℕ)) (w j) 0 (w' j) (g' j)) (hm : PBd Q.par m)
include ok hμ unf box hm

/-- The gates of the steps, on finitely many wires. -/
theorem exists_streamed : ∃ b n p D, Streamed Q N b n p D ∧ CellBounds e m S b n p D N ∧
    (Poly Q.par N → Poly Q.par e → Poly Q.occ n) ∧ ∃ (_ : ∀ i, NeZero (b i)) (o : Q.occ.ι → List (Option Ins)),
      ∀ i : Q.occ.ι, Ins.Spelled (b i) (l i) (o i) ∧
        (D i).on Subtype.val = Circ.on ((Ins.track (o i) 0 0).flatMap (Ins.At.circ (b i))) Slot.site := by
  obtain ⟨P, z, hP, ⟨hτ, hs, hv, hd, hx, hu, -⟩, within⟩ := unf.elim
  obtain ⟨L, hL, input_le⟩ := ok.exists_le ((PBd.const 2).mul ok.inp)
  obtain ⟨b, hb, big⟩ := ok.unary _ (((hv.add hμ).add ((hm.add hL.bd).add ((PBd.const 2).mul hu))).add (.const 2))
  have : ∀ i, NeZero (b i) := fun i => ⟨by have := big i; omega⟩
  replace hs := hs.max hP.leafCount
  choose o walk spell len short using fun i =>
    ((within i).mono (b' := max (z i).size (leafCount (P i))) (v' := b i) le_rfl
    (le_max_left ..) (by have := big i; omega) le_rfl le_rfl le_rfl le_rfl).walk (le_max_right ..)
  have shift := ((hd.add (.const 1)).mul hs).lg.add hb.bd
  have digits := (hs.add (.const 1)).lg.mul (hd.add (.const 1))
  have limits : Tm.Limits.Bd Q.occ fun i => ⟨_, _, b i, _, _, _, _⟩ :=
    ⟨hτ.weakenSub, hs.weakenSub, hb.bd.weakenSub, (hs.add hx).weakenSub, hu.weakenSub, shift.weakenSub,
      digits.weakenSub⟩
  obtain ⟨B, hB, small, streams⟩ := Tm.exists_streams (Γ := Q.occ) (o := fun i => o i) hP.weakenSub
    limits hb.weakenSub (fun i => walk i) fun i => short i
  replace hμ : PBd Q.occ fun i => μ i := hμ.weakenSub
  have keeps (i : Q.occ.ι) : Ins.Keeps (e i) (l i) 0 := have ⟨j, e⟩ := i.2; e ▸ (box j).keeps
  let X (i : Q.occ.ι) := (Ins.track (o i) 0 0).flatMap (·.written Writing.gates (b i))
  have same (i : Q.occ.ι) : X i = Circ.on ((Ins.track (o i) 0 0).flatMap (Ins.At.circ (b i))) Slot.site := by
    rw [Circ.on, List.map_flatMap]
    exact List.flatMap_congr fun a ha => (((spell i).unroll (keeps i) 0).1 a ha).2.symm
  have wires (i : Q.occ.ι) a ha γ (hγ : γ ∈ Ins.At.written Writing.gates (b i) a) w (hw : w ∈ γ.wires) :=
    (spell i).wires (keeps i) (walk i).few_tapes 0 a ha w <| (List.mem_cons.1 hγ).elim (by rintro rfl; cases hw)
      fun hγ => List.mem_flatMap.2 ⟨γ, hγ, hw⟩
  let n (i : Q.occ.ι) := 2 * ((N i + 1) * b i) + 1 + e i
  have more (i : Q.occ.ι) : (N i + 1) * μ i ≤ (N i + 1) * b i := by gcongr; have := big i; omega
  choose D on using fun i : Q.occ.ι => Circ.exists_on (C := X i)
    (e := Subtype.val (p := fun w => w.1.2 < n i ∧ w.2 < b i)) fun w hw => Subtype.range_val ▸ by
      obtain ⟨γ, hγ, hw⟩ := List.mem_flatMap.1 hw
      obtain ⟨a, ha, hγ⟩ := List.mem_flatMap.1 hγ
      obtain ⟨low, zone⟩ := wires i a ha γ hγ w hw
      have := And.intro (big i) (And.intro (head_le a ha) ((len i).trans (more i)))
      have : b i ≤ (N i + 1) * b i := Nat.le_mul_of_pos_left _ (N i).succ_pos
      refine ⟨?_, low⟩
      obtain ⟨-, lt⟩ | ⟨-, lt⟩ | e := zone <;> simp only [n, *] <;> omega
  let p (i : Q.occ.ι) := (2 * μ i + 2 * b i + 8) * (B i + b i + 1)
  have pos (i : Q.occ.ι) : 0 < b i := NeZero.pos _
  refine ⟨fun i => b i, n, p, D, ?_, ?_, fun hN he => ?_, fun i => this i, fun i => o i,
    fun i => ⟨spell i, (on i).trans (same i)⟩⟩
  · refine ⟨hb.weakenSub, (((PBd.const 2).mul hμ).add ((PBd.const 2).mul hb.bd.weakenSub) |>.add (.const 8)).mul
      ((hB.add hb.bd.weakenSub).add (.const 1)), streams.of_enc fun i =>
      (congrArg (List.map enc) (on i).symm).trans (Circ.map_enc_on (e := Subtype.val) (fun _ => rfl) _),
      fun j => (input_le j).trans (show _ ≤ b (Q.π j) by have := big (Q.π j); omega), fun i => by simp only [n]; omega,
      fun i => .of_on (on i ▸ same i ▸ Circ.WF.on (List.forall_mem_flatMap.2 fun a ha =>
        (((spell i).unroll (keeps i) 0).1 a ha).1) Slot.site_injective), fun i => ?_⟩
    calc (D i).length = (X i).length := by rw [← on, Circ.on, List.length_map]
      _ ≤ (Ins.track (o i) 0 0).length * B i :=
          List.length_flatMap_le_mul fun a ha => (length_lt_leafCount _).le.trans (small i a ha)
      _ ≤ (N i + 1) * μ i * B i := by gcongr; exact (Ins.length_track ..).trans_le (len i)
      _ ≤ (N i + 1) * p i := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  · refine ⟨fun i => by have := big i; omega, fun i => by simp only [n]; omega, fun i => ?_, fun i s hs => ?_⟩
    · have : 2 * b i + 1 ≤ p i := (mul_one _).ge.trans (Nat.mul_le_mul (by omega) (by omega))
      simp only [n]
      nlinarith
    obtain ⟨_, j, rfl⟩ := i
    have tidy := track_bounds ((spell _).tidy (top' := 0)
      ((by simpa only [hs, Nat.cast_mul, Reach.zero_pace] using box j :
      LBox _ _ (s * (μ _ + 1) : ℕ) _ 0 _ _).forward _ le_rfl) ⟨le_rfl, zero_le⟩)
    let timed := (Ins.track (o (Q.π j)) 0 0).flatMap fun a =>
      (a.written Writing.gates (b (Q.π j))).map (·, max a.2.2 (a.2.1 + 1))
    have cut : X (Q.at j) = timed.map (·.1) := by simp [X, timed, List.map_flatMap, Function.comp_def]
    rw [on, cut]
    refine (Circ.space_le_of_window (A := ({Zone.loc} ×ˢ Finset.range (b (Q.π j)) ∪ {Zone.work} ×ˢ
      Finset.range (e (Q.π j))) ×ˢ Finset.range (b (Q.π j))) (ring := fun k => Site.cell (.trash, k) (b (Q.π j)))
      (W := s * (μ (Q.π j) + 1) + 2) (c := b (Q.π j)) (List.pairwise_flatMap.2 ⟨fun _ _ => List.pairwise_map.2
        (List.pairwise_of_forall fun _ _ => le_rfl), tidy.1.imp fun le => by simpa using fun _ _ _ _ => le⟩)
      (by simp [Site.cell]) (by simp +contextual [Site.cell]) (fun q hq w hw => ?_) ?_).trans ?_
    · obtain ⟨a, ha, hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hq
      have := And.intro (wires (Q.at j) a ha γ hγ w hw) (And.intro (tidy.2 a ha) (big (Q.π j)))
      obtain ⟨⟨z, c⟩, k⟩ := w
      simp only [Site.cell, Finset.mem_product, Finset.mem_union, Finset.mem_singleton, Finset.mem_range]
      grind
    · simpa [Site.cell, Finset.subset_iff] using fun _ => (⟨pos (Q.at j), ·⟩)
    · have := Finset.card_union_le ({Zone.loc} ×ˢ Finset.range (b (Q.π j))) ({Zone.work} ×ˢ Finset.range (e (Q.π j)))
      simp only [Finset.card_product, Finset.card_singleton, Finset.card_range, p] at this ⊢
      calc _ ≤ (b (Q.π j) + e (Q.π j) + (s * (μ (Q.π j) + 1) + 2)) * b (Q.π j) := by rw [← add_mul]; gcongr; omega
        _ ≤ (s + e (Q.π j) + 1) * (2 * μ (Q.π j) + 2 * b (Q.π j) + 8) * (B (Q.at j) + b (Q.π j) + 1) := by
          gcongr
          exacts [by nlinarith, by omega]
        _ = _ := mul_assoc ..
  · poly

end

end QL
