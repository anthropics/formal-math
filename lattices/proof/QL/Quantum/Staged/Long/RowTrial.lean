/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Staged.LongRules.Row
import QL.Quantum.Staged.Long.Held
import QL.Quantum.Staged.Long.CTrial
public import QL.Quantum.Staged.Long.CStg
import QL.Quantum.Stages.Rules.Mat
import QL.Quantum.Stages.Rules.Forms

/-! # Circuits that measure and whose output is a long row of cells (P01 Convention A.9) -/

public section

namespace QL

open Staged

/-- A row of one cell. -/
private theorem Lay.agree_one {A X : Type} [Enc X] {c : A → X} {γ : Lay A} (flat : γ.w = 0) :
    (Lay.mark c γ).Agree (.row 1 (fun a _ => c a) γ) (Equiv.refl A) := by
  unfold Lay.row
  lay_agree

private theorem le_mul {a b c p q : ℕ} (h : a ≤ p * (b + 1)) (h' : b ≤ q * (c + 1)) : a ≤ p * (q + 1) * (c + 1) :=
  h.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by rw [add_mul]; omega))

/-- A uniform circuit of size at most `(N + 1) poly` and space at most `(W + 1) poly` carries out `R j`; the output `y`
lies in a row of `n` cells, `ρ j y k` in the cell `k`, and all other qubits on the trash, where they hold nothing but
what `R j` keeps. -/
structure RTrial [Extra] [Sockets] (Q : QCtx) (N W n : Q.par.ι → ℕ) {X Y : Q.all.ι → Type} [∀ j, Enc (X j)]
    (R : ∀ j, Trial (Y j)) (ρ : ∀ j, Y j → ℕ → X j) : Prop where
  length : Poly Q.par n
  fits : Q.par.Bdd fun i p => n i ≤ p * (N i + 1) ∧ n i ≤ p * (W i + 1)
  small : Small Q.all X fun j x => ∃ y, (R j).Occurs y ∧ ∃ k < n (Q.π j), ρ j y k = x
  laid : ∃ γ : ∀ j, Lay (R j).T, (∀ j, (γ j).w = 0 ∧ (γ j).InjOn ((R j).amp · ≠ 0)) ∧
    Q.Kept R (fun j => (γ j).bits) ∧
      CStg Q False N W (fun _ => .unit) ⊤ (fun j => .row (n (Q.π j)) (fun t => ρ j ((R j).out t)) (γ j))
        (fun j => ((R j).amp · ≠ 0)) fun j => (R j).circuit

variable [Extra] {Q Q' : QCtx} {N N' W W' n n' c w p : Q.par.ι → ℕ} {K X Y Z : Q.all.ι → Type} [∀ j, Enc (K j)]
  [∀ j, Enc (X j)] {R R' : ∀ j, Trial (Y j)} {ρ ρ' : ∀ j, Y j → ℕ → X j}

section Sockets
variable [Sockets]

/-- A rule that holds for every window of at least `p (W + 1)` cells, with as long a way back on the trash. -/
private theorem CJob.imp_wide {rev : Prop} {t t' : Q.all.ι → CellTask} (h : CJob rev Q N W t)
    (hp : PBd Q.par p)
    (f : ∀ {e}, (∀ i, p i * (W i + 1) ≤ e i) → LJob rev Q (fun _ => 0) (fun _ => 0) N (fun i => e i) e t →
      LJob rev Q (fun _ => 0) (fun _ => 0) N' (fun i => e i) e t') : CJob rev Q N' W t' := by
  obtain ⟨hW, q, hq, h⟩ := h
  obtain ⟨r, hr, le⟩ := h.fine.ok.unary _ hp
  exact ⟨hW, _, hq.un_add hr, f (fun i => Nat.mul_le_mul_right _ (by have := le i; omega))
    (widen hW (hq.un_add hr) (fun _ => Nat.le_add_right ..) h)⟩

/-- The same cells, read as another row; blank cells at the end do not count. -/
private theorem LStgX.rerow {A T : Q.all.ι → Type} {S e} {α : ∀ j, Lay (A j)} {P C} {O : ∀ j, T j → Prop}
    {x x' : ∀ j, T j → ℕ → X j} {γ γ' : ∀ j, Lay (T j)}
    (h : LStg Q False N S e α P (fun j => .row (n (Q.π j)) (x j) (γ j)) O C) (wide : ∀ i, n' i ≤ e i)
    (same : ∀ j t, O j t → ∀ k, (if k < n (Q.π j) then enc (x j t k) else .nil) =
      if k < n' (Q.π j) then enc (x' j t k) else .nil) (hγ : ∀ j, (γ' j).w = 0 ∧ (γ' j).InjOn (O j))
    (trash : ∀ j, (γ j).g = (γ' j).g ∧ ∀ t, ∀ k < (γ' j).g, (γ j).trash t k = (γ' j).trash t k) :
    LStg Q False N S e α P (fun j => .row (n' (Q.π j)) (x' j) (γ' j)) O C := by
  refine h.relaid (fun j => ⟨(trash j).1, fun t k i => ?_, fun _ _ hk => (trash j).2 _ _ ((trash j).1 ▸ hk)⟩)
    (fun j => ⟨wide _, (hγ j).2.row (hγ j).1⟩) fun _ _ => id
  have cell := congrArg (Lay.code · i) (same j _ t.2 k)
  simp only [apply_ite (Lay.code · i), Lay.code_nil] at cell
  simp only [Lay.row, Lay.comap, id]
  grind

namespace RTrial

section
variable (h : RTrial Q N W n R ρ)
include h

theorem fine : Q.Fine := have ⟨_, _, _, h⟩ := h.laid; h.fine

theorem space : Poly Q.par W := have ⟨_, _, _, h⟩ := h.laid; h.1

theorem congr (eq : ∀ j, R j = R' j) : RTrial Q N W n R' ρ := funext eq ▸ h

/-- Polynomial factors are not counted. -/
theorem absorb (hp : PBd Q.par p) (hN : ∀ i, N i ≤ p i * (N' i + 1)) : RTrial Q N' W n R ρ :=
  have ⟨_, hq, fits⟩ := h.fits
  have ⟨γ, hγ, tidy, laid⟩ := h.laid
  ⟨h.length, ⟨_, hq.mul (hp.add (.const 1)), fun i => ⟨le_mul (fits i).1 (hN i), (fits i).2.trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))⟩⟩, h.small, γ, hγ, tidy,
    laid.absorb hp hN⟩

theorem absorbSpace (hW' : Poly Q.par W') (hp : PBd Q.par p) (hW : ∀ i, W i ≤ p i * (W' i + 1)) :
    RTrial Q N W' n R ρ :=
  have ⟨_, hq, fits⟩ := h.fits
  have ⟨γ, hγ, tidy, laid⟩ := h.laid
  ⟨h.length, ⟨_, hq.mul (hp.add (.const 1)), fun i => ⟨(fits i).1.trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))), le_mul (fits i).2 (hW i)⟩⟩, h.small, γ, hγ,
    tidy, laid.absorbSpace hW' hp hW⟩

theorem mono (hN : ∀ i, N i ≤ N' i) (hW' : Poly Q.par W') (hW : ∀ i, W i ≤ W' i) : RTrial Q N' W' n R ρ :=
  (h.absorb (.const 1) fun i => (hN i).trans (by omega)).absorbSpace hW' (.const 1) fun i => (hW i).trans (by omega)

/-- More may be kept. -/
theorem widen {v : ∀ j, (R j).T → List Bool × ℕ → Bool}
    (hv : BitsOf Q.π (fun j => ((R j).amp · ≠ 0)) (fun j => (R j).kept) v) :
    RTrial Q N W n (fun j => (R j).leaving (v j)) ρ :=
  have ⟨γ, hγ, tidy, laid⟩ := h.laid
  ⟨h.length, h.fits, h.small, γ, hγ, tidy.trans hv, laid⟩

theorem keeping [∀ j, Enc (Y j)] : RTrial Q N W n (fun j => (R j).keeping) ρ := h.widen (.right .refl)

/-- The same cells, read as a row of `n'` cells; blank cells at the end do not count. -/
theorem reread (hn' : Poly Q.par n') (hp : PBd Q.par p) (le : ∀ i, n' i ≤ p i * (n i + 1))
    (small : Small Q.all X fun j x => ∃ y, (R j).Occurs y ∧ ∃ k < n' (Q.π j), ρ' j y k = x)
    (same : ∀ j y, (R j).Occurs y → ∀ k, (if k < n (Q.π j) then enc (ρ j y k) else .nil) =
      if k < n' (Q.π j) then enc (ρ' j y k) else .nil) : RTrial Q N W n' R ρ' := by
  obtain ⟨q, hq, fits⟩ := h.fits
  obtain ⟨γ, hγ, tidy, laid⟩ := h.laid
  have bound := hp.mul (hq.add (.const 1))
  have fits' i := And.intro (le_mul (le i) (fits i).1) (le_mul (le i) (fits i).2)
  exact ⟨hn', ⟨_, bound, fits'⟩, small, γ, hγ, tidy, laid.imp_wide bound fun wide h => LStgX.rerow h
    (fun i => (fits' i).2.trans (wide i)) (fun j t ht => same j _ ⟨t, ht, rfl⟩) hγ fun _ => ⟨rfl, fun _ _ _ => rfl⟩⟩

end

theorem via {N W n : Q'.par.ι → ℕ} {X Y : Q'.all.ι → Type} [∀ j, Enc (X j)] {R : ∀ j, Trial (Y j)}
    {ρ : ∀ j, Y j → ℕ → X j} (h : RTrial Q' N W n R ρ) (hQ : Q.Fine) {φ₀ φ} (hφ : Q.Hom Q' φ₀ φ) :
    RTrial Q (fun i => N (φ₀ i)) (fun i => W (φ₀ i)) (fun i => n (φ₀ i)) (fun j => R (φ j)) fun j => ρ (φ j) := by
  obtain ⟨p, hp, fits⟩ := h.fits
  obtain ⟨γ, hγ, tidy, laid⟩ := h.laid
  have moved := laid.via hQ hφ
  have small := h.small.le hφ.all
  simp only [hφ.comm] at moved small
  exact ⟨h.length.le hφ.par, ⟨_, hp.le hφ.par, fun _ => fits _⟩, small, fun j => γ (φ j), fun _ => hγ _,
    tidy.via hφ, moved⟩

/-- The output is read in another way. -/
theorem map {f : ∀ j, Y j → Z j} {ρ : ∀ j, Z j → ℕ → X j} (h : RTrial Q N W n R fun j y => ρ j (f j y)) :
    RTrial Q N W n (fun j => (R j).map (f j)) ρ :=
  ⟨h.length, h.fits, h.small.mono fun _ _ ⟨_, occurs, cell⟩ =>
    have ⟨y, first, e⟩ := Trial.occurs_map.1 occurs
    ⟨y, first, e ▸ cell⟩, h.laid⟩

end RTrial

/-- One cell is a row. -/
theorem CTrial.row {R : ∀ j, Trial (X j)} (h : CTrial Q N W R) :
    RTrial Q N W (fun _ => 1) R fun _ y _ => y := by
  obtain ⟨small, -, γ, hγ, tidy, laid⟩ := h
  refine ⟨.const 1, ⟨_, .const 1, fun _ => by omega⟩, small.mono fun _ _ ⟨_, occurs, _, _, e⟩ => e ▸ occurs, γ, hγ,
    tidy, laid.imp fun two h => LStgX.relaid h (fun j => (Lay.agree_one (hγ j).1).on _) (fun j => ?_) fun _ _ => id⟩
  exact ⟨one_le_two.trans (two _), (hγ j).2.row (hγ j).1⟩

namespace RTrial

/-- A row of one cell is a cell. -/
theorem cell {R : ∀ j, Trial (X j)} (h : RTrial Q N W (fun _ => 1) R fun _ y _ => y) :
    CTrial Q N W fun j => (R j).keeping := by
  obtain ⟨γ, hγ, tidy, laid⟩ := h.laid
  refine ⟨h.small.mono fun _ y occurs => ⟨y, occurs, 0, one_pos, rfl⟩, .left .refl, γ, hγ, .right tidy,
    laid.imp fun two h => LStgX.relaid h (fun j => (Lay.agree_one (hγ j).1).symm.on _) (fun j => ?_) fun _ _ => id⟩
  exact ⟨(Nat.add_le_add_left ((hγ j).1.le.trans zero_le_one) 1).trans (two _), (hγ j).2.mark _⟩

/-- The later circuit reads a value from the qubits that hold it. -/
theorem knowing {v : ∀ j, K j} {R : ∀ j, K j → Trial (Y j)} (hQ : Q.Fine) (hv : Poly Q.all v)
    (h : ∀ {P}, Small Q.all K P → Poly (Q.ext K P).all (fun p => v p.1) →
      RTrial (Q.ext K P) N W n (fun p => R p.1 (v p.1)) fun p => ρ p.1) :
    RTrial Q N W n (fun j => .knowing (v j) (R j)) ρ := by
  have body := h hv.small (Poly.var.congr fun p => p.2.2)
  obtain ⟨γ, hγ, tidy, laid⟩ := body.laid
  have once (p : (Q.ext K fun j k => k = v j).all.ι) : γ p = γ ⟨p.1, _, rfl⟩ := by obtain ⟨j, _, rfl⟩ := p; rfl
  rw [funext once] at laid
  refine ⟨body.length, body.fits, (hv.small.bind body.small).mono fun j _ ⟨y, occurs, cell⟩ =>
    ⟨_, rfl, y, Trial.occurs_knowing.1 occurs, cell⟩, fun j => γ ⟨j, _, rfl⟩, ?_⟩
  simp only [QCtx.Kept, Trial.amp_knowing]
  exact ⟨fun j => hγ ⟨j, _, rfl⟩, tidy.via (.cut (P := fun j k => k = v j) hv fun _ => rfl), laid.1,
    laid.2.imp fun _ h => ⟨h.1, LStgX.knowing hQ hv h.2⟩⟩

/-! ## Polynomially many cells -/

variable [∀ j, Enc.Injective (X j)]

/-- The row and the cell that holds all its entries, above the same trash. -/
private theorem exists_moves {T : Q.all.ι → Type} {O : ∀ j, T j → Prop} {x : ∀ j, T j → ℕ → X j}
    {γ : ∀ j, Lay (T j)} {g e : Q.par.ι → ℕ} {S} (hQ : Q.Fine) (hn : PolyU Q.par n) (he : Poly Q.par e)
    (wide : ∀ i, n i + 1 ≤ e i) (small : Small Q.all X fun j y => ∃ t, O j t ∧ ∃ k < n (Q.π j), x j t k = y)
    (hγ : ∀ j, (γ j).w = 0 ∧ (γ j).g = g (Q.π j) ∧ (γ j).InjOn (O j)) :
    let row j := Lay.row (n (Q.π j)) (x j) (γ j)
    let cell j := Lay.mark (fun t (k : Fin (n (Q.π j))) => x j t k) (γ j)
    LStg Q False N S e row O cell O (fun _ => .map id) ∧ LStg Q False N S e cell O row O fun _ => .map id := by
  classical
  intro row cell
  suffices closed : LStg (so := .none) Q False N S e row O cell O (fun _ => .map id) ∧
      LStg (so := .none) Q False N S e cell O row O fun _ => .map id from ⟨closed.1.opened, closed.2.opened⟩
  let := Sockets.none
  let C j := {y // ∃ t, O j t ∧ ∃ k < n (Q.π j), x j t k = y}
  have : ∀ j, Fintype (C j) := fun j => (small.finite j).fintype
  have collected := (((LOpX.assemble hQ hn small.reg).absorb (N' := N) hn.bd fun _ =>
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).mono (fun _ => le_rfl) (fun _ => le_rfl)
      fun i => zero_le (a := S i)).widen he wide
  have hrow j : (row j).w ≤ e (Q.π j) ∧ (row j).g = (γ j).g + 0 ∧ (row j).InjOn (O j) :=
    ⟨Nat.le_of_succ_le (wide _), rfl, (hγ j).2.2.row (hγ j).1⟩
  have hcell j : (cell j).w ≤ e (Q.π j) ∧ (cell j).g = (γ j).g + 0 ∧ (cell j).InjOn (O j) :=
    ⟨(Nat.add_le_add_left (hγ j).1.le 1).trans ((Nat.le_add_left ..).trans (wide _)), Nat.zero_add _, (hγ j).2.2.mark _⟩
  have same j t (o : O j t) : ∃ a : Fin (n (Q.π j)) → C j,
      (row j).Same t ((γ j).prod (Lay.cell.pi _)) (t, a) ∧ (cell j).Same t ((γ j).prod .cell) (t, a) := by
    have flat := (hγ j).1
    refine ⟨fun k => ⟨x j t k, t, o, k, k.2, rfl⟩, ⟨?_, fun _ k i => ?_, fun _ k hk => ?_⟩, ?_⟩
    · simp [row, Lay.row, Lay.comap, Lay.prod, Lay.pi, Lay.cell]
    · by_cases inside : k < n (Q.π j) <;> simp [row, Lay.row, Lay.comap, Lay.prod, Lay.pi, Lay.cell, flat, inside]
      rfl
    · exact (ite_eq_left hk).symm
    · have entries : enc (fun k : Fin (n (Q.π j)) => (⟨x j t k, t, o, k, k.2, rfl⟩ : C j)) =
          enc fun k : Fin (n (Q.π j)) => x j t k :=
        (enc_eq_list _).trans ((congrArg BinaryTree.list (by rw [List.map_map, List.map_map]; rfl)).trans
          (enc_eq_list _).symm)
      unfold cell
      lay_agree
  have level j : ((Lay.cell (A := C j)).pi (n (Q.π j))).g = 0 := Nat.mul_zero _
  exact ⟨LStgX.over collected hγ (fun j => level j ▸ hrow j) hcell same,
    LStgX.over (collected.undo level) hγ hcell (fun j => level j ▸ hrow j)
      fun j t o => (same j t o).imp fun _ => And.symm⟩

/-- The entries are collected in one cell. -/
theorem toCell (h : RTrial Q N W n R ρ) (hn : PolyU Q.par n) :
    CTrial Q N W fun j => ((R j).map fun y (k : Fin (n (Q.π j))) => ρ j y k).keeping := by
  obtain ⟨γ, hγ, tidy, laid⟩ := h.laid
  refine ⟨(Small.pi (.fin (h.fine.ok.poly hn)) h.small).mono fun j _ occurs k => ?_, .left .refl, γ, hγ,
    .right tidy, laid.imp_wide (hn.bd.add (.const 1)) fun wide laid => ?_⟩
  · obtain ⟨t, first, rfl⟩ := occurs
    exact ⟨_, ⟨t, first, rfl⟩, k, k.2, rfl⟩
  · obtain ⟨g, hg⟩ := LStgX.exists_g laid (g := fun _ => 0) fun _ => rfl
    exact LStgX.after laid (exists_moves h.fine hn laid.win
      (fun i => (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (wide i))
      (h.small.mono fun _ _ ⟨t, o, cell⟩ => ⟨_, ⟨t, o, rfl⟩, cell⟩) fun j => ⟨(hγ j).1, hg j, (hγ j).2⟩).1

end RTrial

/-- The entries are computed from the output, which is put on the trash, and are spread over the cells. -/
theorem CTrial.toRow [∀ j, Enc.Injective (X j)] [∀ j, Enc (Y j)] [∀ j, Enc.Injective (Y j)] (h : CTrial Q N W R)
    (hn : PolyU Q.par n)
    (hρ : Poly (Q.all.ext Y fun j => (R j).Occurs) fun p (k : Fin (n (Q.π p.1))) => ρ p.1 p.2.1 k) :
    RTrial Q N W n R ρ := by
  obtain ⟨b, hb, short⟩ := h.small.image (f := fun j y (k : Fin (n (Q.π j))) => ρ j y k) hρ
  obtain ⟨γ, hγ, tidy, laid⟩ := h.exists_lay_map (f := fun j y (k : Fin (n (Q.π j))) => ρ j y k) hρ
  obtain ⟨g, hg⟩ := laid.exists_g
  have small : Small Q.all X fun j x => ∃ y, (R j).Occurs y ∧ ∃ k < n (Q.π j), ρ j y k = x := by
    refine .of_le hb ?_
    rintro j _ ⟨y, occurs, k, hk, rfl⟩
    exact (leafCount_apply_le (fun k : Fin (n (Q.π j)) => ρ j y k) ⟨k, hk⟩).trans (short j _ ⟨y, occurs, rfl⟩)
  have few i a : n i ≤ n i * (a + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  refine ⟨hn.toPoly, ⟨n, hn.bd, fun i => ⟨few .., few ..⟩⟩, small, γ, hγ, tidy,
    laid.imp_wide (hn.bd.add (.const 1)) fun wide laid => LStgX.after laid (RTrial.exists_moves h.fine hn laid.win
      (fun i => (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (wide i))
      (small.mono fun _ _ ⟨t, o, cell⟩ => ⟨_, ⟨t, o, rfl⟩, cell⟩)
      fun j => ⟨(hγ j).1, (Nat.zero_add _).symm.trans (hg j), (hγ j).2⟩).2⟩

end Sockets

/-! ## Executions side by side -/

/-- Rows of `w` cells, one after the other. -/
@[expose] def Row.blocks {X : Type} [Inhabited X] {c : ℕ} (w : ℕ) (x : Fin c → ℕ → X) (k : ℕ) : X :=
  if h : k / w < c then x ⟨k / w, h⟩ (k % w) else default

section Rounds
omit [Extra]
variable {X Y : Type} [Enc Y]

/-- A further execution. -/
private noncomputable abbrev further (R : ℕ → Trial Y) (l : ℕ) (y : Fin l → Y) : Trial (Fin (l + 1) → Y) :=
  ((R l).map (Fin.snoc (α := fun _ => Y) y)).keeping

/-- The executions so far. -/
private noncomputable abbrev sofar (R : ℕ → Trial Y) (l : ℕ) : Trial (Fin l → Y) :=
  .iter (S := fun l => Fin l → Y) (Trial.pure nofun).keeping (further R) l

private theorem amp_succ {R : ℕ → Trial Y} {l : ℕ} (x : (sofar R (l + 1)).T) :
    (sofar R (l + 1)).amp x ≠ 0 ↔ (sofar R l).amp x.1 ≠ 0 ∧ (R l).amp x.2 ≠ 0 :=
  (Trial.amp_bind (R := sofar R l) (L := further R l) x).congr_left.not.trans mul_ne_zero_iff

/-- What they have put on the trash. -/
private noncomputable def piled {R : ℕ → Trial Y} (δ : ∀ l, Lay (R l).T) : ∀ l, Lay (sofar R l).T :=
  Nat.rec .unit fun l γ => γ.pile (δ l).g fun _ => δ l

private theorem piled_fits {R : ℕ → Trial Y} {δ : ∀ l, Lay (R l).T} {c : ℕ} {g : ℕ → ℕ}
    (hδ : ∀ l < c, (δ l).w = 0 ∧ (δ l).InjOn ((R l).amp · ≠ 0)) (tall : ∀ l < c, (δ l).g = g l) : ∀ l ≤ c,
      (piled δ l).w = 0 ∧ (piled δ l).g = ∑ k ∈ Finset.range l, g k ∧ (piled δ l).InjOn ((sofar R l).amp · ≠ 0)
  | 0, _ => ⟨rfl, rfl, fun _ _ _ _ => Subtype.ext rfl⟩
  | l + 1, hl =>
    have ⟨flat, height, inj⟩ := piled_fits hδ tall l (Nat.le_of_succ_le hl)
    ⟨rfl, (congrArg₂ (· + ·) height (tall l hl)).trans (Finset.sum_range_succ ..).symm,
      (inj.pile flat fun _ _ => ⟨(hδ l hl).1, rfl, (hδ l hl).2⟩).mono fun x => (amp_succ x).1⟩

variable [Enc X] [Inhabited X] (ρ : Y → ℕ → X)

/-- Their outputs lie side by side. -/
private noncomputable abbrev rowOf (R : ℕ → Trial Y) (w l : ℕ) (γ : Lay (sofar R l).T) : Lay (sofar R l).T :=
  .row (l * w) (fun t => Row.blocks w fun k => ρ ((sofar R l).out t k)) γ

omit [Enc Y] in
/-- The output of a further execution lies on the next cells. -/
private theorem agree_next {A B : Type} {w l : ℕ} {y : A → Fin l → Y} {v : B → Y} {γ : Lay A} {δ : Lay B} :
    (((Lay.row (l * w) (fun a => Row.blocks w fun k => ρ (y a k)) γ).prod (.row w (fun b => ρ (v b)) δ)).comap
      fun x : Σ _ : A, B => (x.1, x.2)).Agree (.row ((l + 1) * w) (fun x : Σ _ : A, B => Row.blocks w fun k =>
        ρ (Fin.snoc (α := fun _ => Y) (y x.1) (v x.2) k)) (γ.pile δ.g fun _ => δ)) id := by
  refine ⟨rfl, fun x k i => ?_, fun _ _ _ => rfl⟩
  simp only [Lay.comap, Lay.prod, Lay.row, id, Row.blocks, Nat.succ_mul]
  by_cases old : k < l * w
  · have below : k / w < l := Nat.div_lt_of_lt_mul (mul_comm l w ▸ old)
    simp [old, below, below.trans l.lt_succ_self, Fin.snoc]
  · by_cases new : k < l * w + w
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 old)
      have rest : r < w := by omega
      have block : (l * w + r) / w = l := by
        rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt rest, zero_add]
      simp [block, Nat.mod_eq_of_lt rest, Fin.snoc]
    · simp [new]

end Rounds

section
variable [∀ j, Inhabited (X j)] [∀ j, Enc (Y j)] {R : ∀ j, ℕ → Trial (Y j)} (hw : Poly Q.par w)
include hw

/-- The execution number `l` takes place to the right of the cells in use. -/
private theorem LStgX.further {l e g : Q.par.ι → ℕ} {S : Q.par.ι → ℕ∞} {γ : ∀ j, Lay (sofar (R j) (l (Q.π j))).T}
    {δ : ∀ j, Lay (R j (l (Q.π j))).T} (hl : Poly Q.par l)
    (h : LStg Q False N S e (fun _ => .unit) ⊤ (fun j => .row (w (Q.π j)) (fun t => ρ j ((R j _).out t)) (δ j))
      (fun j => ((R j (l (Q.π j))).amp · ≠ 0)) fun j => (R j (l (Q.π j))).circuit)
    (hγ : ∀ j, (γ j).w = 0 ∧ (γ j).g = g (Q.π j) ∧ (γ j).InjOn ((sofar (R j) (l (Q.π j))).amp · ≠ 0))
    (hδ : ∀ j, (δ j).w = 0 ∧ (δ j).InjOn ((R j (l (Q.π j))).amp · ≠ 0)) :
    LStg Q False N S (fun i => (l i + 1) * w i + e i) (fun j => rowOf (ρ j) (R j) (w (Q.π j)) (l (Q.π j)) (γ j))
      (fun j => ((sofar (R j) (l (Q.π j))).amp · ≠ 0))
      (fun j => rowOf (ρ j) (R j) (w (Q.π j)) (l (Q.π j) + 1) ((γ j).pile (δ j).g fun _ => δ j))
      (fun j => ((sofar (R j) (l (Q.π j) + 1)).amp · ≠ 0)) fun j => CTrial.round _ _ (l (Q.π j)) := by
  have inj j : (rowOf (ρ j) (R j) (w (Q.π j)) _ (γ j)).InjOn _ := (hγ j).2.2.row (hγ j).1
  have used i : l i * w i ≤ (l i + 1) * w i := Nat.mul_le_mul_right _ (l i).le_succ
  have inside i : l i * w i ≤ (l i + 1) * w i + e i := le_add_right (used i)
  have window : Poly Q.par fun i => (l i + 1) * w i + e i := (hl.nat_succ.nat_mul hw).nat_add h.win
  have next j : (rowOf (ρ j) (R j) (w (Q.π j)) (l (Q.π j) + 1) ((γ j).pile (δ j).g fun _ => δ j)).InjOn _ :=
    .row (((hγ j).2.2.pile (hγ j).1 fun _ _ => ⟨(hδ j).1, rfl, (hδ j).2⟩).mono fun x => (amp_succ x).1) rfl
  have executed := beside h inj (hl.nat_mul hw) window (fun i => Nat.add_le_add_right (used i) _)
    fun j => ⟨rfl, (hγ j).2.1⟩
  have entered : LStg Q False N S (fun i => (l i + 1) * w i + e i)
      (fun j => rowOf (ρ j) (R j) (w (Q.π j)) (l (Q.π j)) (γ j))
        (fun j => ((sofar (R j) (l (Q.π j))).amp · ≠ 0))
      (fun j => ((rowOf (ρ j) (R j) (w (Q.π j)) (l (Q.π j)) (γ j)).prod .unit).comap fun x : Σ _, Unit => (x.1, x.2))
      (fun j x => (sofar (R j) (l (Q.π j))).amp x.1 ≠ 0 ∧ True) fun _ => .map (⟨·, ()⟩) := by
    refine recast h.fine window (fun j => ⟨rfl, fun _ k _ => ?_, fun _ k hk => (ite_eq_left hk).symm⟩)
      (fun j => ⟨inside _, inj j⟩) (fun j => ⟨executed.src_le j, executed.src_inj j⟩)
      (fun _ _ o => ⟨o, trivial⟩) False.elim
    by_cases k < l (Q.π j) * w (Q.π j) <;> simp [Lay.comap, Lay.prod, Lay.unit, Lay.row, *]
  exact (entered.seq executed).after (recast h.fine window
    (fun j => (agree_next (ρ j)).on _) (fun j => ⟨executed.tgt_le j, executed.tgt_inj j⟩)
      (fun j => ⟨Nat.le_add_right .., next j⟩)
      (fun _ x => (amp_succ x).2) False.elim)

variable (hQ : Q.Fine) (hc : Poly Q.par c) (hW : Poly Q.par W)
  (h : RTrial (Q.extPar (fun _ => ℕ) fun i l => l < c i) (fun p => N p.1) (fun p => W p.1) (fun p => w p.1)
    (fun p => R p.1 p.2.1) fun p => ρ p.1)
include hQ hc hW h

/-- The executions, one after the other. -/
private theorem exists_rows : ∃ γ : ∀ j, Lay (sofar (R j) (c (Q.π j))).T,
    (∀ j, (γ j).w = 0 ∧ (γ j).InjOn ((sofar (R j) (c (Q.π j))).amp · ≠ 0)) ∧
      Q.Kept (fun j => sofar (R j) (c (Q.π j))) (fun j => (γ j).bits) ∧
      CStg Q False (fun i => c i * (N i + w i + 1)) (fun i => W i + c i * w i) (fun _ => .unit) ⊤
        (fun j => rowOf (ρ j) (R j) (w (Q.π j)) (c (Q.π j)) (γ j)) (fun j => ((sofar (R j) (c (Q.π j))).amp · ≠ 0))
        fun j => (sofar (R j) (c (Q.π j))).circuit := by
  obtain ⟨δ₀, hδ, tidy₀, -, q, hq, each⟩ := h.laid
  obtain ⟨g₀, tall₀⟩ := LStgX.exists_g each (g := fun _ => 0) fun _ => rfl
  let δ j l : Lay (R j l).T := if h : l < c (Q.π j) then δ₀ ⟨j, l, h⟩ else Lay.unit.comap fun _ => ()
  let g i l : ℕ := if h : l < c i then g₀ ⟨i, l, h⟩ else 0
  have eδ p : δ₀ p = δ p.1 p.2.1 := (dite_eq_left p.2.2 : δ p.1 p.2.1 = _).symm
  rw [show δ₀ = _ from funext eδ] at hδ tidy₀ each tall₀
  have tall' j l (hl : l < c (Q.π j)) : (δ j l).g = g (Q.π j) l :=
    (tall₀ ⟨j, l, hl⟩).trans (dite_eq_left hl : g _ l = _).symm
  let γ j := piled (δ j)
  have fits j := piled_fits (fun l hl => hδ ⟨j, l, hl⟩) (tall' j)
  have tidy l : Lay.Tidy Q.π (γ · l) (fun j t => l ≤ c (Q.π j) ∧ (sofar (R j) l).amp t ≠ 0)
      fun j => (sofar (R j) l).kept := by
    induction l with
    | zero => exact .empty fun _ => ⟨rfl, rfl⟩
    | succ l ih =>
      refine (Lay.Tidy.pile (g := fun i => ∑ k ∈ Finset.range l, g i k) (g' := (g · l)) (δ := fun j _ => δ j l)
        (.left (ih.pull id fun j x o => ⟨j, x.1, rfl, ⟨Nat.le_of_succ_le o.1, ((amp_succ x).1 o.2).1⟩, rfl, rfl⟩))
        (.right (.right (tidy₀.pullOn (fun i hl => ⟨i, l, hl⟩)
          fun j x o => ⟨o.1, ⟨j, l, o.1⟩, x.2, rfl, ((amp_succ x).1 o.2).2, rfl, rfl⟩)))
        fun j _ o => ⟨(fits j l (Nat.le_of_succ_le o.1)).2.1, tall' j l o.1⟩).congr fun j _ o => ?_
      exact congrArg (fun z => ((γ j l).pile z fun _ => δ j l).bits _) (tall' j l o.1)
  have hW' := hW.nat_add (hc.nat_mul hw)
  have round := LStgX.further (Q := Q.extPar (fun _ => ℕ) fun i l => l < c i) (R := fun p => R p.1)
    (l := fun p => p.2.1) (γ := fun p => γ p.1 p.2.1) (δ := fun p => δ p.1 p.2.1) (ρ := fun p => ρ p.1)
    (g := fun p => ∑ k ∈ Finset.range p.2.1, g p.1 k) hw.weaken .var each (fun p => fits _ _ p.2.2.le) hδ
  have used (p : (Q.extPar (fun _ => ℕ) fun i l => l < c i).par.ι) : (p.2.1 + 1) * w p.1 ≤ c p.1 * w p.1 :=
    Nat.mul_le_mul_right _ p.2.2
  have window (a b e : ℕ) (le : a ≤ b) (q : ℕ) : a + (q + 2) * (e + 1) ≤ (q + 3) * (e + b + 1) := by nlinarith
  obtain ⟨r, hr, -, next⟩ := (round.cjob hW'.weaken (hq.bd.add (.const 3))
    (fun p => Nat.cast_le.2 ((Nat.le_add_left ..).trans (window _ _ _ (used p) _)))
    fun p => window _ _ _ (used p) _).unpar (W := fun i => W i + c i * w i) hQ
      ((Small.nat_le hc).mono fun _ _ => le_of_lt) (.const (UnaryNumber.mk 0))
  have he := (hr.toPoly.nat_add (.const 2)).nat_mul (hW'.nat_add (.const 1))
  have wide i : c i * w i ≤ (r i + 2) * (W i + c i * w i + 1) :=
    (by omega : _ ≤ W i + c i * w i + 1).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have inj j l (le : l ≤ c (Q.π j)) :
      (rowOf (ρ j) (R j) (w (Q.π j)) l (γ j l)).w ≤ _ ∧ (rowOf (ρ j) (R j) (w (Q.π j)) l (γ j l)).InjOn _ :=
    ⟨(Nat.mul_le_mul_right _ le).trans (wide _), (fits j l le).2.2.row (fits j l le).1⟩
  let S i : ℕ∞ := ((r i + 2) * (W i + c i * w i + 1) : ℕ)
  have rounds := (LStgX.iterBig (τ := fun j l => rowOf (ρ j) (R j) (w (Q.π j)) l (γ j l))
    (O := fun j l => ((sofar (R j) l).amp · ≠ 0)) (N' := fun i _ => N i) (S := S)
    (V := fun j => CTrial.round (T := fun l => Fin l → Y j) (sofar (R j) 0) (further (R j))) hQ hc he
    (inj · 0 zero_le) next).size (N' := fun i => c i * (N i + w i + 1))
      fun i => by simpa using Nat.mul_le_mul_left _ (by omega)
  have nothing : LStg Q False (fun i => c i * (N i + w i + 1)) S _ (fun _ => .unit) ⊤
      (fun j => rowOf (ρ j) (R j) (w (Q.π j)) 0 (γ j 0)) (fun j => ((sofar (R j) 0).amp · ≠ 0))
      fun j => (sofar (R j) 0).circuit :=
    .recast hQ he (fun _ => ⟨rfl, by simp [Lay.comap, Lay.unit, Lay.row], nofun⟩)
      (fun _ => ⟨zero_le, fun _ _ _ _ => Subtype.ext rfl⟩) (inj · 0 zero_le)
      (fun _ _ _ => (Trial.amp_pure () _).trans_ne one_ne_zero) False.elim
  refine ⟨(γ · _), fun j => (fits j _ le_rfl).imp_right And.right, .at_stage tidy, hW', r, hr,
    (nothing.seq rounds).imp he fun i _ _ => ?_⟩
  exact CTrial.carries_iter (K := Q.Over i) (T := fun j l => Fin l → Y j) (R := fun j => sofar (R j) 0)
    (L := fun j => further (R j)) (N := fun j => c (Q.π j)) (τ := fun j l => rowOf (ρ j) (R j) (w (Q.π j)) l (γ j l))
    (O := fun j l => ((sofar (R j) l).amp · ≠ 0)) fun j => congrArg c j.2

/-- `c` independent executions, the number being given in binary; their rows lie side by side. -/
theorem RTrial.each : RTrial Q (fun i => c i * (N i + 1)) (fun i => W i + c i * w i) (fun i => c i * w i)
    (fun j => .each (c (Q.π j)) fun l => R j l) fun j y => Row.blocks (w (Q.π j)) fun l => ρ j (y l) := by
  obtain ⟨_, bound, fits⟩ := h.fits
  obtain ⟨p, hp, uniform⟩ := bound.of_ext ((Small.nat_le hc).mono fun _ _ => le_of_lt)
  obtain ⟨_, bits, short⟩ := h.small
  obtain ⟨b, hb, uniform'⟩ := bits.of_ext ((Small.nat_le (hQ.ok.poly hc)).mono fun _ _ => le_of_lt)
  have cells i : c i * w i ≤ p i * (c i * (N i + 1)) := by
    rcases (c i).eq_zero_or_pos with none | some
    · simp [none]
    · rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ ((fits ⟨i, 0, some⟩).1.trans (Nat.mul_le_mul_right _ (uniform ..)))
  obtain ⟨γ, hγ, tidy, rows⟩ := exists_rows hw hQ hc hW h
  simp only [Trial.each_eq_iter]
  refine ⟨hc.nat_mul hw, ⟨_, hp.add (.const 1), fun i => ⟨by nlinarith [cells i],
    (Nat.le_succ_of_le (Nat.le_add_left ..)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩⟩, .of_le hb ?_,
    γ, hγ, tidy, rows.absorb (hp.add (.const 1)) fun i => by nlinarith [cells i]⟩
  rintro j _ ⟨y, occurs, k, hk, rfl⟩
  have block : k / w (Q.π j) < c (Q.π j) := Nat.div_lt_of_lt_mul (mul_comm (c _) _ ▸ hk)
  rw [Row.blocks, dite_eq_left block]
  exact (short ⟨j, _, block⟩ _ ⟨_, Trial.occurs_each (R := fun l => R j l) (by rwa [Trial.each_eq_iter]) ⟨_, block⟩, _,
    Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hk)), rfl⟩).trans (uniform' ..)

end

/-! ## Steps along the row, which are undone -/

section Steps
variable {A X : Type}

/-- The circuit, after which `v` is held if `b`. -/
@[expose] def Staged.holdingIf (b : Bool) (C : Staged A A) (v : A → BinaryTree) : Staged A A :=
  bif b then C ⨾ holds v else C

variable [Enc X] (F : ℕ → X × X → X × X) (i o : ℕ → ℕ) (x : A → ℕ → X) (a b : ℕ → Bool)

/-- The circuit `C` and `s` steps; after the step `s` its first place is held if `a s`, and its second if `b s`. -/
@[expose] def Row.seen (C : Staged A A) : ℕ → Staged A A
  | 0 => C
  | s + 1 => ((seen C s).holdingIf (a s) fun t => enc (evolve F i o (x t) (s + 1) (i s))).holdingIf (b s)
    fun t => enc (evolve F i o (x t) (s + 1) (i s + o s + 1))

omit [Extra] in
private theorem Row.quiet_seen {C : Staged A A} (h : C.Quiet) (s : ℕ) : (Row.seen F i o x a b C s).Quiet := by
  induction s with
  | zero => exact h
  | succ s ih =>
    rw [Row.seen]
    cases a s <;> cases b s <;> simpa [holdingIf]

omit [Extra] [Enc X] in
theorem Staged.mat_seq_undone {B : Type} (D : Staged B A) {C : Staged A A} (same : C.mat = (Staged.map id).mat) :
    (D ⨾ C ⨾ C.adj).mat = D.mat := by
  have both : (C ⨾ C.adj).mat = (Staged.map id).adj.mat := by
    rw [mat, same, ← mat, mat_map_seq, mat_adj, mat_adj, same]
    rfl
  rw [mat, both, ← mat, mat_seq_adj_map]
  rfl

omit [Extra] in
private theorem Row.seen_none (C : Staged A A) (s : ℕ) :
    Row.seen F i o x (fun _ => false) (fun _ => false) C s = C := by
  induction s <;> simp [Row.seen, holdingIf, *]

omit [Extra] in
/-- The places from `m` on are idle. -/
private theorem Row.seen_piecewise {m S : ℕ} (below : ∀ s < S, i s + o s + 1 < m) {u : A → ℕ → X} (C : Staged A A) {s}
    (hs : s ≤ S) : Row.seen F i o (fun t k => if k < m then x t k else u t k) a b C s = Row.seen F i o x a b C s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have := below s hs
    simp only [Row.seen, ih (Nat.le_of_succ_le hs), evolve_piecewise below hs, this, show i s < m by omega, ite_true]

/-- What is held need not be printed. -/
private theorem Compiles.holdingIf {rev} {K Γ : Type} {A : K → Type} {C : ∀ k, Staged (A k) (A k)}
    {v : ∀ k, A k → BinaryTree} {q q' lay lay' lay''} (c : Bool) (h : Compiles (Op.ops.hardware Γ rev) q C lay lay')
    (held : Compiles (Op.ops.hardware Γ rev) q' (fun k => .holds (v k)) lay' lay'') :
    Compiles (Op.ops.hardware Γ rev) (q ++ q') (fun k => (C k).holdingIf c (v k)) lay lay'' := by
  classical
  cases c
  exacts [h.after (held.of_idle Op.run_adj_adj (fun _ => trivial) fun _ => mat_holds _), h.seq held]

private theorem carries_seen {rev} {K : Type} {A X : K → Type} [∀ k, Enc (X k)] {F : ∀ k, ℕ → X k × X k → X k × X k}
    {i o : K → ℕ → ℕ} {x : ∀ k, A k → ℕ → X k} {C : ∀ k, Staged (A k) (A k)} {σ τ : ∀ k, Lay (A k)}
    {O : ∀ k, A k → Prop} {z : K → ℕ × (ℕ → Bool) × (ℕ → Bool)} {z₀ l e S} {inp : K → BinaryTree} (hz : ∀ k, z k = z₀)
    (h : Carries rev l e S inp fun k => ⟨σ k, O k, τ k, O k,
      C k ⨾ .iter (S := fun _ => A k) (Row.bothHeld (F k) (i k) (o k) (x k)) (z k).1⟩) :
    Carries rev l e S inp fun k =>
      ⟨σ k, O k, τ k, O k, Row.seen (F k) (i k) (o k) (x k) (z k).2.1 (z k).2.2 (C k) (z k).1⟩ := by
  obtain rfl := funext hz
  obtain ⟨s, a, b⟩ := z₀
  refine h.imp fun φ q lay lay' h => ?_
  clear * - h
  beta_reduce at h ⊢
  induction s generalizing q lay' with
  | zero => exact h.seq_id
  | succ s ih =>
    obtain ⟨_, _, _, rfl, earlier, both⟩ := h.assoc.of_seq fun _ => rfl
    obtain ⟨_, _, _, rfl, first, second⟩ := both.of_seq fun _ => rfl
    exact List.append_assoc .. ▸ ((ih _ _ earlier).holdingIf _ first).holdingIf _ second

end Steps

variable {m e S : Q.par.ι → ℕ} {T : Q.all.ι → Type} {O : ∀ j, T j → Prop} {x y : ∀ j, T j → ℕ → X j}
  {C : ∀ j, Staged (T j) (T j)} {i o : Q.par.ι → ℕ → ℕ} {F : ∀ j, ℕ → X j × X j → X j × X j}

private theorem LStgX.seen {rev H} {σ τ : ∀ j, Lay (T j)} (a b : Q.par.ι → ℕ → Bool)
    (h : LStg Q rev N H e σ O τ O fun j => C j ⨾ .iter (S := fun _ => T j)
      (Row.bothHeld (F j) (i (Q.π j)) (o (Q.π j)) (y j)) (S (Q.π j))) : LStg Q rev N H e σ O τ O fun j =>
      Row.seen (F j) (i (Q.π j)) (o (Q.π j)) (y j) (a (Q.π j)) (b (Q.π j)) (C j) (S (Q.π j)) :=
  h.imp h.win fun u _ _ => carries_seen (K := Q.Over u) (i := fun j => i (Q.π j)) (o := fun j => o (Q.π j))
    (z := fun j => (S (Q.π j), a (Q.π j), b (Q.π j))) fun j => congrArg (fun i => (S i, a i, b i)) j.2

variable (Q m O x y C) in
/-- Reversible circuits of size `m poly` carry out `C` and replace the contents `x` of `m` cells by `y`. What they put
on the trash does not depend on the contents `u` of the cells to the right. -/
structure RWork : Prop where
  fine : Q.Fine
  length : Poly Q.par m
  small : Small Q.all X fun j v => ∃ t, O j t ∧ ∃ k, y j t k = v
  quiet : ∀ j, (C j).Quiet
  laid : ∀ {e : Q.par.ι → ℕ} {γ : ∀ j, Lay (T j)}, Poly Q.par e → (∀ i, 3 * m i ≤ e i) →
    (∀ j, (γ j).w = 0 ∧ (γ j).InjOn (O j)) → ∃ δ : ∀ j, Lay (T j), (∀ j, (δ j).w = 0 ∧ (δ j).InjOn (O j)) ∧
      ∀ u : ∀ j, T j → ℕ → X j, (Small Q.all X fun j v => ∃ t, O j t ∧ ∃ k, u j t k = v) →
        LStg Q True m (fun i => e i) e
          (fun j => .row (3 * m (Q.π j)) (fun t k => if k < m (Q.π j) then x j t k else u j t k) (γ j)) O
          (fun j => .row (3 * m (Q.π j)) (fun t k => if k < m (Q.π j) then y j t k else u j t k) (δ j)) O C

theorem RWork.start (hQ : Q.Fine) (hm : Poly Q.par m) (small : Small Q.all X fun j v => ∃ t, O j t ∧ ∃ k, x j t k = v) :
    RWork Q m O x x fun _ => .map id :=
  ⟨hQ, hm, small, fun _ => trivial, fun he wide hγ => ⟨_, hγ, fun _ _ =>
    (LStgX.idle hQ he fun j => ⟨wide _, (hγ j).2.row (hγ j).1⟩)⟩⟩

theorem RWork.congr (h : RWork Q m O x y C) {y' : ∀ j, T j → ℕ → X j} (same : ∀ j t, O j t → y j t = y' j t) :
    RWork Q m O x y' C := by
  refine ⟨h.fine, h.length, h.small.mono fun j _ ⟨t, ht, cell⟩ => ⟨t, ht, same j t ht ▸ cell⟩, h.quiet,
    fun he wide hγ => ?_⟩
  obtain ⟨δ, flat, laid⟩ := h.laid he wide hγ
  have row {z : ∀ j t, ℕ → X j} j :=
    And.intro (wide (Q.π j)) ((flat j).2.row (n := 3 * m (Q.π j)) (x := z j) (flat j).1)
  exact ⟨δ, flat, fun u hu => (laid u hu).after (.recast h.fine he (fun j => ⟨rfl, fun t _ _ => by
    simp only [Lay.comap, Lay.row, same j _ t.2, id]
    rfl, fun _ _ _ => rfl⟩) row row (fun _ _ => id)
      fun _ _ t ht => ⟨t, ht, fun _ => .rfl⟩)⟩

/-- The cells hold codes. -/
theorem RTrial.coded : RTrial Q N W n R ρ ↔ RTrial Q N W n R fun j y k => enc (ρ j y k) :=
  ⟨fun h => ⟨h.length, h.fits, have ⟨_, hb, le⟩ := h.small
      .of_le hb fun j _ ⟨y, occurs, k, hk, e⟩ => e ▸ le j _ ⟨y, occurs, k, hk, rfl⟩, h.laid⟩,
    fun h => ⟨h.length, h.fits, have ⟨_, hb, le⟩ := h.small
      .of_le hb fun j v ⟨y, occurs, k, hk, e⟩ => le j (enc v) ⟨y, occurs, k, hk, congrArg enc e⟩, h.laid⟩⟩

variable [∀ j, Enc.Injective (X j)]

/-- `S` steps on two places each, the number being given in binary; `P` holds of the contents of all places, `okay` of
those to which `F` is applied. -/
theorem RWork.steps (h : RWork Q m O x y C) {P : ∀ j, X j → Prop} (a b : Q.par.ι → ℕ → Bool) (hS : Poly Q.par S)
    (hP : Small Q.all X P) (first : Poly (Q.par.ext (fun _ => ℕ) fun _ _ => True) fun p => i p.1 p.2.1)
    (gap : Poly (Q.par.ext (fun _ => ℕ) fun _ _ => True) fun p => o p.1 p.2.1)
    {okay : ∀ j, ℕ → X j × X j → Prop} (rule : Poly ((Q.extPar (fun _ => ℕ) fun p s => s < S p).all.ext
      (fun j => X j.1 × X j.1) fun j => okay j.1 j.2.1) fun p => F p.1.1 p.1.2.1 p.2.1)
    (below : ∀ p, ∀ s < S p, i p s + o p s + 1 < m p)
    (short : ∀ j t, O j t → ∀ s ≤ S (Q.π j), ∀ k, P j (evolve (F j) (i (Q.π j)) (o (Q.π j)) (y j t) s k))
    (applies : ∀ j t, O j t → ∀ s < S (Q.π j), let z := evolve (F j) (i (Q.π j)) (o (Q.π j)) (y j t) s
      okay j s (z (i (Q.π j) s), z (i (Q.π j) s + o (Q.π j) s + 1)))
    (hp : PBd Q.par p) (cost : ∀ r, S r ≤ p r * (m r + 1)) :
    RWork Q m O x (fun j t => evolve (F j) (i (Q.π j)) (o (Q.π j)) (y j t) (S (Q.π j)))
      fun j => Row.seen (F j) (i (Q.π j)) (o (Q.π j)) (y j) (a (Q.π j)) (b (Q.π j)) (C j) (S (Q.π j)) := by
  refine ⟨h.fine, h.length, hP.mono fun j _ ⟨t, ht, k, e⟩ => e ▸ short j t ht _ le_rfl k,
    fun j => Row.quiet_seen _ _ _ _ _ _ (h.quiet j) _, fun {e _} he wide hγ => ?_⟩
  obtain ⟨δ, flat, laid⟩ := h.laid he wide hγ
  refine ⟨fun j => (δ j).history (F j) (i (Q.π j)) (o (Q.π j)) (y j) .junk (S (Q.π j)),
    fun j => Lay.history_flat rfl (flat j) _, fun u hu => ?_⟩
  have all := hP.or hu
  have : ∀ j, Fintype {v // P j v ∨ ∃ t, O j t ∧ ∃ k, u j t k = v} := fun j => (all.finite j).fintype
  have stepped := LStgX.steps (rev := True) (R := fun i => e i)
      (x := fun j t k => if k < m (Q.π j) then y j t k else u j t k) h.fine he hS
    wide first gap (okay := okay) (κ := fun _ => .junk)
    (P := fun j v => P j v ∨ ∃ t, O j t ∧ ∃ k, u j t k = v)
    (.replacing (h.fine.extPar ..) all.reg.weaken rule) (fun _ => rfl)
    (fun p s hs => by have := below p s hs; omega) (fun j t ht s hs k => ?_) (fun j t ht s hs => ?_) flat
  · have seen := ((laid u hu).seq (stepped.absorb hp cost)).seen a b
    simp only [Row.seen_piecewise _ _ _ _ _ _ (below _) _ le_rfl, Lay.history_piecewise (below _) le_rfl,
      evolve_piecewise (below _) le_rfl] at seen
    exact seen
  · rw [evolve_piecewise (below _) hs]
    by_cases inside : k < m (Q.π j) <;> simp only [inside, ite_true, ite_false]
    exacts [.inl (short j t ht s hs k), .inr ⟨t, ht, k, rfl⟩]
  · have := below _ s hs
    simp only [evolve_piecewise (below _) hs.le, this, show i (Q.π j) s < m (Q.π j) by omega, ite_true]
    exact applies j t ht s hs

omit [∀ j, Enc.Injective (X j)] in
/-- A pass over the pairs of places `k` and `k + m`, `k < n`; nothing is printed. -/
private theorem LStgX.far {P : ∀ j, X j → Prop} [∀ j, Fintype {v // P j v}] {okay : ∀ j, X j × X j → Prop}
    {F : ∀ j, X j × X j → X j × X j} {κ : ∀ j, Lay (X j × X j)} {γ : ∀ j, Lay (T j)} (hQ : Q.Fine) (he : Poly Q.par e)
    (hm : Poly Q.par m) (hn : Poly Q.par n) (wide : ∀ i, 3 * m i ≤ e i) (le : ∀ i, n i ≤ m i) (pos : ∀ i, 0 < m i)
    (rule : TwoCells Q P okay F κ) (flat : ∀ j, (κ j).w = 0) (short : ∀ j t, O j t → ∀ k, P j (x j t k))
    (applies : ∀ j t, O j t → ∀ k < n (Q.π j), let d := (x j t k, x j t (k + m (Q.π j)))
      okay j d ∧ P j (F j d).1 ∧ P j (F j d).2) (hγ : ∀ j, (γ j).w = 0 ∧ (γ j).InjOn (O j)) :
    LStg Q False m (fun i => e i) e (fun j => .row (3 * m (Q.π j)) (x j) (γ j)) O
      (fun j => .row (3 * m (Q.π j)) (fun t k => if k < n (Q.π j) then (F j (x j t k, x j t (k + m (Q.π j)))).1
        else if m (Q.π j) ≤ k ∧ k < m (Q.π j) + n (Q.π j) then (F j (x j t (k - m (Q.π j)), x j t k)).2 else x j t k)
        ((γ j).history (fun _ => F j) id (fun _ => m (Q.π j) - 1) (x j) (κ j) (n (Q.π j)))) O fun _ => .map id := by
  have gap i : m i - 1 + 1 = m i := Nat.sub_add_cancel (pos i)
  have now j t {s} (hs : s ≤ n (Q.π j)) k := evolve_far (F j) (x j t) ((hs.trans (le _)).trans (gap _).ge) k
  simp only [add_assoc, gap] at now
  have stepped := LStgX.steps (rev := False) (R := fun i => e i) (x := x) (i := fun _ => id) (o := fun i _ => m i - 1)
      (F := fun j _ => F j)
    hQ he hn wide .var (hm.weaken.nat_sub (.const 1)) (okay := fun j _ => okay j)
    (κ := κ) rule.weakenPar flat
    (fun i s hs => by have := le i; have := gap i; simp only [id]; omega)
    (fun j t ht s hs k => ?_) (fun j t ht s hs => ?_) hγ
  · have start : LStg Q False m (fun i => e i) e (fun j => .row (3 * m (Q.π j)) (x j) (γ j)) O _ O fun _ => .map id :=
      (LStgX.idle hQ he fun j => ⟨wide _, (hγ j).2.row (hγ j).1⟩)
    have seen := LStgX.seen (i := fun _ => id) (o := fun i _ => m i - 1) (fun _ _ => false) (fun _ _ => false)
      (start.seq (stepped.size le))
    simpa only [Row.seen_none, funext (now _ _ le_rfl)] using seen
  · rw [now j t hs]
    split_ifs with first second
    · exact (applies j t ht k (first.trans_le hs)).2.1
    · simpa only [Nat.sub_add_cancel second.1] using (applies j t ht (k - m (Q.π j)) (by omega)).2.2
    · exact short j t ht k
  · have := le (Q.π j)
    simp only [id, add_assoc, gap, now j t hs.le, lt_irrefl, ite_false, show ¬m (Q.π j) ≤ s by omega, false_and,
      show ¬s + m (Q.π j) < s by omega, show ¬s + m (Q.π j) < m (Q.π j) + s by omega, and_false]
    exact (applies j t ht s hs).1

omit [Extra] [∀ j, Enc.Injective (X j)] in
/-- The contents of the first `s` places have gone to the trash, on top of `γ`. -/
private theorem tidy_moved {γ : ∀ j, Lay (T j)} {b : ∀ j, X j} {g : Q.par.ι → ℕ} {v : ∀ j, T j → List Bool × ℕ → Bool}
    (hγ : ∀ j, (γ j).w = 0 ∧ (γ j).InjOn (O j)) (hg : ∀ j, (γ j).g = g (Q.π j)) (tidy : Lay.Tidy Q.π γ O v)
    (le : ∀ i, n i ≤ m i)
    (old : ∀ k, BitsOf Q.π (fun j t => k < n (Q.π j) ∧ O j t) (fun j t => (enc (x j t k)).bitAt) v) (s : ℕ) :
    let τ j := (γ j).history (fun _ d => (d.2, b j)) id (fun _ => m (Q.π j) - 1) (x j) (Lay.junk.comap Prod.fst)
    Lay.Tidy Q.π (τ · s) (fun j t => s ≤ n (Q.π j) ∧ O j t) v := by
  intro τ
  have tall j s : (τ j s).g = g (Q.π j) + s := by
    induction s with
    | zero => exact hg j
    | succ s ih => exact congrArg (· + 1) ih
  induction s with
  | zero => exact tidy.mono fun _ _ => And.right
  | succ s ih =>
    refine .leave (g := (g · + s)) (ih.mono fun _ _ o => ⟨Nat.le_of_succ_le o.1, o.2⟩)
      (Lay.Tidy.junk ((old s).congr fun j t o => ?_)) fun j _ _ => ⟨(Lay.history_flat rfl (hγ j) s).1, tall j s⟩
    have inside : s < m (Q.π j) := o.1.trans_le (le _)
    have early : s ≤ m (Q.π j) - 1 + 1 ∧ ¬m (Q.π j) - 1 + 1 ≤ s := by omega
    simp only [id, evolve_far _ _ early.1, lt_irrefl, early.2, false_and, ite_false]

/-- Convention A.9, Classical computations, on a row: the circuit `C'` computes `σ` from `ρ`; the result is copied,
`C'` is undone, and the contents `ρ` go to the trash. The places from `n` on hold `b`, which is blank. What is left
are bits of `v`. -/
theorem RTrial.undone {σ : ∀ j, Y j → ℕ → X j} {C' : ∀ j, Staged (R j).T (R j).T} (h : RTrial Q N W n R ρ)
    (work : RWork Q m (fun j => ((R j).amp · ≠ 0)) (fun j t => ρ j ((R j).out t)) (fun j t => σ j ((R j).out t)) C')
    (le : ∀ i, n i ≤ m i) (pos : ∀ i, 0 < m i) (hp : PBd Q.par p) (few : ∀ i, m i ≤ p i * (n i + 1))
    {b : ∀ j, X j} (hb : Poly Q.all b) (blank : ∀ j, enc (b j) = .nil) (same : ∀ j, (C' j).mat = (Staged.map id).mat)
    (beyond : ∀ j y, (R j).Occurs y → ∀ k, n (Q.π j) ≤ k → ρ j y k = b j ∧ σ j y k = b j)
    {v : ∀ j, (R j).T → List Bool × ℕ → Bool} (hv : BitsOf Q.π (fun j => ((R j).amp · ≠ 0)) (fun j => (R j).kept) v)
    (hρ : ∀ k, BitsOf Q.π (fun j t => k < n (Q.π j) ∧ (R j).amp t ≠ 0)
      (fun j t => (enc (ρ j ((R j).out t) k)).bitAt) v) :
    RTrial Q N W n (fun j => ⟨(R j).T, (R j).circuit ⨾ C' j ⨾ (C' j).adj, (R j).out, v j⟩) σ := by
  obtain ⟨q, hq, fits⟩ := h.fits
  obtain ⟨γ, hγ, tidy, hW, r, hr, laid⟩ := h.laid
  obtain ⟨g, hg⟩ := LStgX.exists_g laid (g := fun _ => 0) fun _ => rfl
  let O j t := (R j).amp t ≠ 0
  let x j t := ρ j ((R j).out t)
  let y j t := σ j ((R j).out t)
  have late j t (ht : O j t) := beyond j _ ⟨t, ht, rfl⟩
  have he := laid.win.nat_add ((Poly.const 3).nat_mul work.length)
  have wide i : 3 * m i ≤ (r i + 2) * (W i + 1) + 3 * m i := Nat.le_add_left ..
  obtain ⟨δ, flat, steps⟩ := work.laid he wide hγ
  let P j v := (∃ t, O j t ∧ ∃ k, x j t k = v) ∨ (∃ t, O j t ∧ ∃ k, y j t k = v) ∨ v = b j
  have hP : Small Q.all X P := ((h.small.or hb.small).or (work.small.or hb.small)).mono <| by
    rintro j _ (⟨t, ht, k, rfl⟩ | rest)
    exacts [.inl ((lt_or_ge k _).imp (⟨_, ⟨t, ht, rfl⟩, k, ·, rfl⟩) fun hk => (late j t ht k hk).1), .inr rest]
  have : ∀ j, Fintype {v // P j v} := fun j => (hP.finite j).fintype
  let u j t k := if k < m (Q.π j) + n (Q.π j) then y j t (k - m (Q.π j)) else b j
  have copies j t (ht : O j t) k : P j (u j t k) := by
    unfold u
    split_ifs
    exacts [.inr (.inl ⟨t, ht, _, rfl⟩), .inr (.inr rfl)]
  have copied := LStgX.far (x := fun j t k => if k < m (Q.π j) then y j t k else b j) h.fine he work.length h.length
    wide le pos (.copying h.fine hP.reg hb fun _ => .inr (.inr rfl)) (fun _ => rfl)
    (fun j t ht k => by split_ifs; exacts [.inr (.inl ⟨t, ht, _, rfl⟩), .inr (.inr rfl)])
    (fun j t ht k hk => by simpa [hk.trans_le (le _)] using .inr (.inl ⟨t, ht, _, rfl⟩)) flat
  have computed :=
    ((steps (fun j _ _ => b j) (hb.small.mono fun _ _ ⟨_, _, _, e⟩ => e.symm)).oneWay False.elim).after copied
  have forward := computed.rerow (n := fun i => 3 * m i)
    (x' := fun j t k => if k < m (Q.π j) then y j t k else u j t k) wide
    (fun j t ht k => by have := le (Q.π j); simp only [u]; split_ifs <;> first | rfl | omega) flat
    fun _ => Lay.history_unit _
  have undone := forward.undo (steps u (hP.mono fun j _ ⟨t, ht, k, e⟩ => e ▸ copies j t ht k))
    (fun _ => ENat.natCast_ne_top _) (fun _ => rfl) work.quiet
  have moved := LStgX.far (x := fun j t k => if k < m (Q.π j) then x j t k else u j t k) h.fine he work.length h.length
    wide le pos (.moving h.fine hP.reg hb fun _ => .inr (.inr rfl)) (fun _ => rfl)
    (fun j t ht k => by split_ifs; exacts [.inl ⟨t, ht, _, rfl⟩, copies j t ht k])
    (fun j t ht k hk => ⟨trivial, by simpa using copies j t ht _, .inr (.inr rfl)⟩) hγ
  have back i : m i + 1 ≤ (r i + 2) * (W i + 1) + 3 * m i := by have := pos i; omega
  have later := LStgX.after (undone.mono (fun _ => le_rfl) (fun _ => le_rfl) fun i => Nat.cast_le.2 (back i)) moved
  have first := LStgX.rerow (x' := fun j t k => if k < m (Q.π j) then x j t k else b j)
    ((laid.mono (fun _ => le_rfl) (fun _ => le_rfl) fun i => Nat.cast_le.2 (Nat.le_add_right _ (3 * m i))).widen he
      fun _ => Nat.le_add_right ..) wide
    (fun j t ht k => by have := le (Q.π j); have := late j t ht k; have := blank j; grind) hγ
    fun _ => ⟨rfl, fun _ _ _ => rfl⟩
  have left := tidy_moved (x := fun j t k => if k < m (Q.π j) then x j t k else u j t k) (b := b) hγ hg
    (tidy.trans hv) le fun k => (hρ k).congr fun j t o => by simp only [o.1.trans_le (le _), ite_true, x]
  have all := LStgX.rerow (n := fun i => 3 * m i) (x' := y)
    (first.seq (later.absorb (hp.mul (hq.add (.const 1))) fun i => le_mul (few i) (fits i).1))
    (fun i => (le i).trans (by omega))
    (fun j t ht k => by have := le (Q.π j); have := late j t ht k; unfold u; grind)
    (fun j => Lay.history_flat rfl (hγ j) _) fun _ => ⟨rfl, fun _ _ _ => rfl⟩
  have amp j : Trial.amp ⟨_, (R j).circuit ⨾ C' j ⨾ (C' j).adj, (R j).out, v j⟩ = (R j).amp :=
    funext fun t => congrFun₂ (mat_seq_undone _ (same j)) t ()
  refine ⟨h.length, h.fits, work.small.mono fun j _ ⟨_, ⟨t, ht, e⟩, k, _, cell⟩ => ⟨t, amp j ▸ ht, k, e ▸ cell⟩, _,
    fun j => amp j ▸ Lay.history_flat rfl (hγ j) _,
    (BitsOf.at_stage left).mono fun j t => (congrFun (amp j) t).symm.trans_ne, ?_⟩
  simp only [amp]
  have window i : (r i + 2) * (W i + 1) + 3 * m i ≤ (r i + 2 + 3 * (p i * (q i + 1))) * (W i + 1) := by
    nlinarith [le_mul (few i) (fits i).2]
  exact all.cjob hW ((hr.bd.add (.const 2)).add ((PBd.const 3).mul (hp.mul (hq.add (.const 1)))))
    (fun i => Nat.cast_le.2 (window i)) window

end QL
