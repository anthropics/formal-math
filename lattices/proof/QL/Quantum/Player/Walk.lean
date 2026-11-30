/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Register
public import Crypto.Lang.Formers.While
public import Crypto.Lang.Program.Layout
import Crypto.Asm.MacroSound
import Crypto.Asm.Alloc
import Crypto.Asm.Lift
import Crypto.Lang.Program.LayoutSound
import Crypto.Circuit.Wiring
import Crypto.Words.Memory
import Mathlib.Tactic.IntervalCases
public import Crypto.Lang.Lib.Nat

/-! # A loop whose body sees three wires at addresses that are loaded from words

Two tapes of `K` cells of `n` wires are taken anew. A round costs the length of an address and not the length of a
tape. -/

public section

namespace QL.Long

open Crypto Crypto.Lang Crypto.Comp Crypto.Asm Asm.Code Asm.Code.Reaches
open Prog (Store awt)

/-! ## The loop: its meaning and its code -/

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W : Ctx} {T K n ω : ℕ}

/-- `K` cells of `n` wires. -/
abbrev Tape (K n : ℕ) : Shape := .vec K (.bits n)

/-- The wires of the machine. -/
abbrev Rings (K n : ℕ) : List Shape := [Tape K n, Tape K n]

theorem numQubits_rings : numQubits (Rings K n) = K * n + K * n := by simp [numQubits, Shape.size]

/-- The wires of a round. -/
abbrev Seen : List Shape := [.one, .one, .one]

/-- The variables of the loop: three addresses in `ω` words each, and others. -/
abbrev Led (ω : ℕ) (W : Ctx) : Ctx := .vec ω :: .vec ω :: .vec ω :: W

/-- The addresses. -/
@[expose] def addresses (w : Ctx.Val (Led ω W)) (j : ℕ) : ℕ :=
  natOfWords (if j = 0 then w.1 else if j = 1 then w.2.1 else w.2.2.1)

/-- They are those of three different wires among `N`. -/
abbrev Aims (N : ℕ) (p : ℕ → ℕ) : Prop := (p 0 < N ∧ p 1 < N ∧ p 2 < N) ∧ p 0 ≠ p 1 ∧ p 0 ≠ p 2 ∧ p 1 ≠ p 2

/-- The wires at the addresses, or the first three. -/
@[expose] def aimed (N : ℕ) (w : Ctx.Val (Led ω W)) : ℕ → ℕ := if Aims N (addresses w) then addresses w else id

theorem isPlacement_aimed (room : 3 ≤ K * n + K * n) (w : Ctx.Val (Led ω W)) :
    IsPlacement (numQubits Seen) (numQubits (Rings K n))
      (placement (aimed (K * n + K * n) w) (numQubits Seen) (numQubits (Rings K n))) := by
  have aims : Aims (K * n + K * n) (aimed (K * n + K * n) w) := by
    unfold aimed; split
    exacts [‹_›, by simp only [Aims, id]; omega]
  rw [numQubits_rings]
  refine isPlacement_placement (fun i (hi : i < 3) j (hj : j < 3) e => ?_) fun i (hi : i < 3) => ?_
  · interval_cases i <;> interval_cases j <;> omega
  · interval_cases i <;> omega

/-- The rounds: `S₁` writes the addresses, and `S₂` sees the wires. -/
@[expose] noncomputable def walkM (S₁ : Stmt Θ R (Led ω W) (Rings K n)) (S₂ : Stmt Θ R (Led ω W) Seen) (r : R.Val) :
    ℕ → Ctx.Val (Led ω W) → Comp Θ (Ctx.Val (Led ω W))
  | 0, w => .done w
  | m + 1, w => (⟦S₁⟧ r w).bind fun w₁ =>
    (place (aimed (K * n + K * n) w₁) (numQubits Seen) (numQubits (Rings K n)) (⟦S₂⟧ r w₁)).bind (walkM S₁ S₂ r m)

/-- The register `E.na` counts the rounds, the next three hold the addresses. -/
@[expose] def keepEnv (E : Env) : Env := { E with na := E.na + 4 }

/-- The wires are found at the addresses in the registers. -/
@[expose] def seeEnv (E : Env) : Env :=
  { keepEnv E with Q := [.mem (.reg (E.na + 1)), .mem (.reg (E.na + 2)), .mem (.reg (E.na + 3))] }

/-- The address number `j` is loaded. -/
abbrev load (iω : ℕ) (E : Env) (j : ℕ) : Atom := .ald (E.na + (j + 1)) (E.W.getD j (.lit 0)).base (E.size iω)

/-- The rounds, until the count is zero. -/
@[expose] def walkLoop (iω : ℕ) (c₁ c₂ : Env → Code Ω Ξ) (E : Env) : Code Ω Ξ :=
  whileNot (.eq (.reg E.na) (.lit 0))
    (c₁ (keepEnv E) ;; atom (load iω E 0) ;; atom (load iω E 1) ;; atom (load iω E 2) ;;
    c₂ (seeEnv E) ;; atom (.asub E.na (.lit 1)))

/-- The new wires begin at the address zero; a register holds where the second tape begins. -/
@[expose] def ringEnv (E : Env) : Env := { E with Q := [.mem (.lit 0), .mem (.reg E.na)], na := E.na + 2 }

/-- This address and the number of new wires are computed. -/
@[expose] def ringSetup (zK zn : AOp) (td a : ℕ) : Code Empty Empty :=
  atom (.aset a (.lit 0)) ;; Macro.mulAdd a zK zn td (a + 2) ;; atom (.acopy (a + 1) (.reg a)) ;;
    Macro.mulAdd (a + 1) zK zn td (a + 2)

/-- On new wires: `c₀`, the loop, and `c₃`. -/
@[expose] def walkCode (iT iK iN iω : ℕ) (c₀ c₁ c₂ c₃ : Env → Code Ω Ξ) (E : Env) : Code Ω Ξ :=
  let E' := ringEnv E
  (ringSetup (E.size iK) (E.size iN) E.nd E.na).lift ;; alloc (.reg (E.na + 1)) (c₀ E' ;;
    atom (.acopy E'.na (E'.size iT)) ;; walkLoop iω c₁ c₂ E' ;; c₃ E')

/-- A bound for the addresses that the loop handles. -/
@[expose] def walkTop (T K n : ℕ) (A : Bounds) : ℕ := A.upTo (T + numQubits (Rings K n) + K + n)

/-! ## The code runs the rounds -/

section Code

variable {E : Env} {A : Bounds} {C D : Store} {k wd X : ℕ} {r : R.Val} {w : W.Val} {Q : List Shape}

private theorem writes_raised {j : ℕ} : ({ E with na := E.na + j } : Env).writes C k W ⊆ E.writes C k W :=
  Set.union_subset_union_right _ (Env.scratch_mono le_rfl (Nat.le_add_right ..) le_rfl le_rfl)

/-- The statements in the loop do not write its registers. -/
private theorem not_mem_raised (hC : E.Models C k A wd Q r w) {a j : ℕ} (lo : E.na ≤ a) (hi : a < E.na + j) :
    (.addr, a) ∉ ({ E with na := E.na + j } : Env).writes C k W := by
  rintro (cell | scratch)
  · exact Set.disjoint_left.1 hC.keptW.out cell (.inl lo)
  · have pos := hC.na_pos
    replace scratch : E.na + j ≤ a ∨ a = 0 := scratch
    omega

/-- The wires that are seen are those at the addresses `p`. -/
private theorem models_seeEnv {p : ℕ → ℕ} (hC : E.Models C k A wd (Rings K n) r w)
    (own : ∀ x < numQubits (Rings K n), window C (Rings K n) E.Q x = x)
      (loaded : ∀ j < 3, C.aregs (E.na + (j + 1)) = p j)
    (placed : IsPlacement (numQubits Seen) (numQubits (Rings K n))
      (placement p (numQubits Seen) (numQubits (Rings K n)))) :
    (seeEnv E).Models C k A wd Seen r w ∧ placement (window C Seen (seeEnv E).Q) (numQubits Seen) wd =
      placement (window C (Rings K n) E.Q) (numQubits (Rings K n)) wd ∘
        placement p (numQubits Seen) (numQubits (Rings K n)) := by
  have lt j (hj : j < 3) : p j < numQubits (Rings K n) := (placement_of_lt hj).symm.trans_lt (placed.lt j hj)
  have same : placement (window C Seen (seeEnv E).Q) (numQubits Seen) wd =
      placement (window C (Rings K n) E.Q) (numQubits (Rings K n)) wd ∘
        placement p (numQubits Seen) (numQubits (Rings K n)) := by
    rw [comp_placement hC.placed.above]
    refine placement_congr (fun i (hi : i < 3) => ?_) _
    rw [Function.comp, placement_of_lt (lt i hi), own _ (lt i hi), ← loaded i hi]
    interval_cases i <;> rfl
  have top : numQubits (Rings K n) ≤ A.wires := by
    have bound := hC.boundQ (.s .z)
    obtain zero | pos := (K * n).eq_zero_or_pos
    · simp [zero]
    have first := window_first (C := C) (Q := Rings K n) (.s .z) hC.lengthQ (j := 0)
      (by simpa only [Shape.size, Nat.mul_one])
    rw [own _ (by simp [Shape.size, pos])] at first
    simp only [Var.first, Shape.size, Nat.mul_one, numQubits_rings] at *
    omega
  have inside j (hj : j < 3) : C.aregs (E.na + (j + 1)) + 1 ≤ A.wires := loaded j hj ▸ (lt j hj).trans_le top
  refine ⟨(hC.raise le_rfl (E.na.le_add_right 4)).wires (L := (seeEnv E).Q) (fun l hl => ?_)
    (fun | .z => inside 0 (by decide) | .s .z => inside 1 (by decide) | .s (.s .z) => inside 2 (by decide)) rfl
    (same ▸ hC.placed.comp placed), same⟩
  simp only [seeEnv, List.mem_cons, List.not_mem_nil, or_false] at hl
  obtain rfl | rfl | rfl := hl <;> rintro _ ⟨⟩ <;> exact not_mem_raised hC (by omega) (by omega)

variable {w : Ctx.Val (Led ω W)} {m : ℕ}

/-- What the statements around and in the loop keep to: `I` holds from the first on, and the addresses are those of
wires. -/
structure Locates (I : Ctx.Val (Led ω W) → Prop) (S₀ S₁ : Stmt Θ R (Led ω W) (Rings K n))
    (S₂ : Stmt Θ R (Led ω W) Seen) : Prop where
  start : ∀ r w, (⟦S₀⟧ r w).All fun _ => I
  place : ∀ r w, I w → (⟦S₁⟧ r w).All fun _ w' => I w' ∧ Aims (K * n + K * n) (addresses w')
  act : ∀ r w, I w → (⟦S₂⟧ r w).All fun _ => I

variable {I} {S₀ S₁ S₃ : Stmt Θ R (Led ω W) (Rings K n)} {S₂ : Stmt Θ R (Led ω W) Seen} {π : Prices Ω Ξ}

private theorem runs_stmt {W : Ctx} {w : W.Val} (S : Stmt Θ R W Q) (hk : S.stack ≤ k) (hC : E.Models C k A wd Q r w)
    {Φ : W.Val → Prop} (all : (⟦S⟧ r w).All fun _ => Φ) {O} (hO : E.writes C k W ⊆ O) :
    (S.code E).Runs Θ π ⟨O, ⊤⟩ wd C (place (window C Q E.Q) (numQubits Q) wd (⟦S⟧ r w)) fun w' D c =>
      (E.Models D k A wd Q r w' ∧ Agree (E.writes C k W) C D ∧ c ≤ S.cost π E A) ∧ Φ w' :=
  ((S.realizes.mono hk le_top fun _ _ _ _ _ _ => le_rfl).runs hC (M := ⟨O, ⊤⟩) ⟨hO, le_rfl⟩).and_all
      (Comp.all_rename.2 all)

private theorem act_load (vω : Var R (.nat ω)) (hC : E.Models C k A wd Q r w) {j} (hj : j < 3) :
    (load vω.ix E j).act C = C.setAddr (E.na + (j + 1)) (addresses w j) ∧ (load vω.ix E j).steps C = 1 + ω := by
  have read {x : Fin ω → Word} (v : Var (Led ω W) (.vec ω)) (e : v.get w = x) :
      readWords C.mem ((E.W.getD v.ix (.lit 0)).base.eval C.aregs) ω = List.ofFn x :=
    List.ext_getElem (by simp [readWords]) fun i _ hi => by
      simpa [readWords, Var.loc, e] using hC.mem_vec v ⟨i, by simpa using hi⟩
  simp only [Atom.act, Atom.steps, (hC.eval_size vω).1, and_true]
  interval_cases j
  exacts [congrArg _ (congrArg _ (read .z rfl)), congrArg _ (congrArg _ (read (.s .z) rfl)),
    congrArg _ (congrArg _ (read (.s (.s .z)) rfl))]

private theorem runs_loop (vω : Var R (.nat ω)) (locates : Locates I S₀ S₁ S₂) (room : 3 ≤ K * n + K * n)
    (h₁ : S₁.stack ≤ k) (h₂ : S₂.stack ≤ k) (hC : E.Models C k A wd (Rings K n) r w)
    (own : ∀ x < numQubits (Rings K n), window C (Rings K n) E.Q x = x) (count : C.aregs E.na = m) (inv : I w) :
    (walkLoop vω.ix S₁.code S₂.code E).Runs Θ π ⟨E.writes C k (Led ω W), ⊤⟩ wd C
      (place (window C (Rings K n) E.Q) (numQubits (Rings K n)) wd (walkM S₁ S₂ r m w)) fun w' D c =>
        Ctx.Holds _ E.W D w' ∧
          c ≤ 1 + m * (10 * (ω + 1) * (1 + awt X) + (S₁.cost π (keepEnv E) A + S₂.cost π (seeEnv E) A)) := by
  induction m generalizing w C with
  | zero => exact .loop_exit count ⟨hC.holdsW, by simp⟩
  | succ m ih =>
    rw [walkM, ← ITree.bind_assoc, place, rename_bind, rename_bind]
    refine .whileNot_body (by simp [count]) (.seq ((runs_stmt (E := keepEnv E) S₁ h₁
      (hC.raise le_rfl (E.na.le_add_right 4)) (locates.place r w inv) writes_raised).mono ?_))
    rintro w₁ D _ ⟨⟨kept, after₁, steps₁⟩, inv₁, aims⟩
    have hD := hC.step (after₁.mono writes_raised) kept.holdsW
    have set {D : Store} j v : Agree (temps E.nd E.na) D (D.setAddr (E.na + j) v) := Agree.setAddr (by simp) _
    have h₀ := act_load vω hD (j := 0) (by decide)
    have h₁ := act_load vω (hD.temps (set 1 (addresses w₁ 0))) (j := 1) (by decide)
    have h₂' := act_load vω ((hD.temps (set 1 (addresses w₁ 0))).temps (set 2 (addresses w₁ 1))) (j := 2) (by decide)
    refine .atom_seq ⟨.inr (.inl (Nat.le_add_right ..)), .inr rfl⟩ ?_
    rw [h₀.1]
    refine .atom_seq ⟨.inr (.inl (Nat.le_add_right ..)), .inr rfl⟩ ?_
    rw [h₁.1]
    refine .atom_seq ⟨.inr (.inl (Nat.le_add_right ..)), .inr rfl⟩ ?_
    rw [h₂'.1, h₀.2, h₁.2, h₂'.2]
    have loaded := (set (D := D) 1 (addresses w₁ 0)).trans ((set 2 (addresses w₁ 1)).trans (set 3 (addresses w₁ 2)))
    generalize hL : Store.setAddr _ (E.na + (2 + 1)) _ = G at loaded ⊢
    have before := (after₁.mono writes_raised).trans
      (hC.writes_eq (after₁.mono writes_raised) _ ▸ loaded.mono Env.temps_subset_writes)
    have hG := hD.temps loaded
    have placed := isPlacement_aimed room w₁
    rw [aimed, ite_eq_left aims] at placed ⊢
    obtain ⟨seen, same⟩ := models_seeEnv (p := addresses w₁) hG (hC.window_eq before ▸ own)
      (fun j hj => by subst hL; interval_cases j <;> simp) placed
    have run := runs_stmt (π := π) S₂ h₂ seen (locates.act r w₁ inv₁) (writes_raised (E := E))
    rw [place, same, ← rename_rename] at run
    refine .seq_done ((hC.seen before run).mono ?_)
    rintro w₂ F _ ⟨⟨seen, after₂, steps₂⟩, inv₂⟩
    have hF := hG.step (after₂.mono (writes_raised (E := E))) seen.holdsW
    have left : F.aregs E.na = m + 1 := by
      rw [after₂.aregs _ (not_mem_raised hG le_rfl (by omega)), ← hL]
      simpa using (after₁.aregs _ (not_mem_raised hC le_rfl (by omega))).trans count
    have counted := set (D := F) 0 m
    have acted := before.trans (hC.writes_eq before _ ▸ after₂.mono (writes_raised (E := E)))
    have moved := acted.trans (hC.writes_eq acted _ ▸ counted.mono Env.temps_subset_writes)
    refine .atom (.inr (.inl le_rfl)) ?_
    rw [Atom.act, left]
    refine (hC.seen moved (ih (hF.temps counted) (hC.window_eq moved ▸ own) (by simp) inv₂)).mono
      fun _ _ _ ⟨holds, steps_rest⟩ => ⟨holds, ?_⟩
    have := Nat.le_mul_of_pos_right (ω + 1) (show 0 < 1 + awt X by omega)
    simp only [Test.size, Atom.steps, Nat.succ_mul m, Nat.mul_assoc] at *
    omega

private theorem reaches_ringSetup {W : Ctx} {w : W.Val} (hC : E.Models C k A wd Q r w) (vK : Var R (.nat K))
    (vn : Var R (.nat n)) (top : numQubits (Rings K n) + K + n ≤ X) :
    Reaches (.temps E.nd E.na) (ringSetup (E.size vK.ix) (E.size vn.ix) E.nd E.na) C fun D m =>
      (D.aregs E.na = K * n ∧ D.aregs (E.na + 1) = numQubits (Rings K n)) ∧
        m ≤ 110 * (K * n + K + n + 1) * (1 + awt X) := by
  rw [numQubits_rings] at *
  have size {D m} (v : Var R (.nat m)) (e : Agree (temps E.nd E.na) C D) := ((hC.temps e).eval_size v).1
  have apart {m} (v : Var R (.nat m)) (j) : ∀ x ∈ insert (E.na + j) (Set.Ici (E.na + 2)), E.size v.ix ≠ .reg x :=
    fun x hx e => (hC.eval_size v).2 x (congrArg _ e) (.inr (.inl (show E.na ≤ x by simp at hx; omega)))
  have add {D j A} (hj : j < 2) (eA : D.aregs (E.na + j) = A) (e : Agree (temps E.nd E.na) C D) :
      Reaches (.addr (E.na + j) E.nd (E.na + 2)) (Macro.mulAdd (E.na + j) (E.size vK.ix) (E.size vn.ix) E.nd (E.na + 2))
        D fun F m => F.aregs (E.na + j) = A + K * n ∧ m ≤ 11 + 17 * (K * n + K + n) :=
    (Macro.reaches_mulAdd (T := K * n + K + n) (N := K * n + K + n) (Nat.add_lt_add_left hj E.na) (apart vK j)
      (apart vn j) eA (size vK e) (size vn e) (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
        (by omega)).mono fun _ _ h => ⟨h.1, by omega⟩
  have a₀ : Agree (temps E.nd E.na) C (C.setAddr E.na 0) := Agree.setAddr (by simp) _
  refine atom_seq (by simp) (seq ((add (j := 0) (A := 0) (by decide) (by simp) a₀).use (by write_set)
    fun D₁ _ ⟨one, steps₁⟩ f₁ => atom_seq (by simp) ?_))
  replace one : D₁.aregs E.na = K * n := one.trans (Nat.zero_add _)
  have a₁ : Agree (temps E.nd E.na) C (D₁.setAddr (E.na + 1) (D₁.aregs E.na)) :=
    (a₀.trans (f₁.mono (by write_set))).trans (Agree.setAddr (by simp) _)
  refine (add (j := 1) (A := K * n) (by decide) (by simp [one]) a₁).use (by write_set)
    fun D₂ _ ⟨two, steps₂⟩ f₂ => ⟨⟨by simp [f₂.aregs E.na (by simp), one], two⟩, ?_⟩
  have price : awt (K * n) ≤ awt X := Prog.awt_mono (by omega)
  simp only [Atom.steps, Operand.eval, one] at *
  linarith [Nat.zero_le ((K * n + K + n) * awt X)]

private theorem runs_walk (vT : Var R (.nat T)) (vK : Var R (.nat K)) (vn : Var R (.nat n)) (vω : Var R (.nat ω))
    (room : 3 ≤ K * n + K * n) (locates : Locates I S₀ S₁ S₂) :
    Realizes [.vec 0 .one] (walkCode vT.ix vK.ix vn.ix vω.ix S₀.code S₁.code S₂.code S₃.code)
      (fun r w => withFresh (numQubits (Rings K n)) 0
        ((⟦S₀⟧ r w).bind fun w => (walkM S₁ S₂ r T w).bind (⟦S₃⟧ r)))
      (max (max S₀.stack S₃.stack) (max S₁.stack S₂.stack)) ⊤ fun E A π _ _ _ =>
      let A' := A.fresh (numQubits (Rings K n))
      150 * (numQubits (Rings K n) + K + n + 1) * (1 + awt (walkTop T K n A')) +
        (S₀.cost π (ringEnv E) A' + S₃.cost π (ringEnv E) A') + T * (10 * (ω + 1) * (1 + awt (walkTop T K n A')) +
          (S₁.cost π (keepEnv (ringEnv E)) A' + S₂.cost π (seeEnv (ringEnv E)) A')) := by
  intro E A π wd C r w hC
  have sizes : T + numQubits (Rings K n) + K + n ≤ walkTop T K n (A.fresh (numQubits (Rings K n))) := Bounds.le_upTo
  have within : (A.fresh (numQubits (Rings K n))).Within (walkTop T K n (A.fresh (numQubits (Rings K n)))) 0 0 :=
    Bounds.within_upTo
  dsimp only
  generalize walkTop T K n _ = X at *
  generalize stack : max (max S₀.stack S₃.stack) (max S₁.stack S₂.stack) = k at *
  obtain ⟨D, _, setup, ⟨second, all⟩, steps⟩ := reaches_ringSetup (X := X) hC vK vn (by omega)
  have inside : (ringEnv E).writes D k (Led ω W) ⊆ E.writes C k (Led ω W) :=
    hC.writes_eq (setup.agree.mono Env.temps_subset_writes) _ ▸ writes_raised
  have placed : placement (window D (Rings K n) (ringEnv E).Q) (numQubits (Rings K n) + 0)
      (numQubits (Rings K n) + wd) = liftAbove (numQubits (Rings K n))
          (placement (window C [.vec 0 .one] E.Q) 0 wd) := by
    refine placement_eq_liftAbove (fun j hj => ?_) nofun
    simp only [numQubits_rings, window, ringEnv, Shape.size, Loc.base, Operand.eval, second, Nat.mul_one] at hj ⊢
    split_ifs <;> omega
  have hD : (ringEnv E).Models D k (A.fresh (numQubits (Rings K n))) (numQubits (Rings K n) + wd) (Rings K n) r w := by
    refine ((hC.temps setup.agree).raise le_rfl (E.na.le_add_right 2)).wires (L := (ringEnv E).Q)
        (fun l hl => ?_) ?_ rfl
      (placed ▸ hC.placed.liftAbove _)
    · simp only [ringEnv, List.mem_cons, List.not_mem_nil, or_false] at hl
      obtain rfl | rfl := hl <;> rintro _ ⟨⟩
      exact not_mem_raised (hC.temps setup.agree) (by omega) (by omega)
    · rintro _ (_ | _ | ⟨⟨⟩⟩) <;>
        simp only [Var.loc, Var.ix, ringEnv, List.getD_cons_zero, List.getD_cons_succ, Loc.base, Operand.eval, second,
          Shape.size, numQubits_rings, Nat.mul_one] <;> omega
  refine .seq_pure (setup.runs temps_le ((Runs.alloc (b := .reg _) (numQubits_rings.symm ▸ by omega) all
    (M := ⟨_, ⊤⟩) (N := ⟨(ringEnv E).writes D k (Led ω W), ⊤⟩) (.inr (.inr rfl)) ⟨inside, le_rfl⟩ le_top
      (s := place (window D (Rings K n) (ringEnv E).Q) (numQubits (Rings K n)) (numQubits (Rings K n) + wd)
        ((⟦S₀⟧ r w).bind fun w => (walkM S₁ S₂ r T w).bind (⟦S₃⟧ r))) ?_).congr ?_))
  · rw [place, rename_bind]
    refine .seq ((runs_stmt S₀ (by omega) hD (locates.start r w) le_rfl).mono ?_)
    rintro w₀ D₀ _ ⟨⟨h₀, after₀, steps₀⟩, inv⟩
    have counted : Agree (temps (ringEnv E).nd (ringEnv E).na) D₀ (D₀.setAddr (ringEnv E).na T) :=
      Agree.setAddr (by simp) _
    have after₁ := after₀.trans (hD.writes_eq after₀ _ ▸ counted.mono Env.temps_subset_writes)
    have h₁ := h₀.temps counted
    have steps₁ : awt T ≤ awt X := Prog.awt_mono (by omega)
    rw [rename_bind]
    refine .atom_seq (.inr (.inl le_rfl)) ?_
    rw [Atom.act, (h₀.eval_size vT).1]
    refine .seq ((hD.seen after₁ (runs_loop vω locates room (by omega) (by omega) h₁ (fun x hx => ?_) (by simp)
      inv (X := X)).frame).mono ?_)
    · have : (D₀.setAddr (ringEnv E).na T).aregs E.na = K * n := by
        simpa [ringEnv] using (after₀.aregs _ (not_mem_raised (hC.temps setup.agree) le_rfl (by omega))).trans second
      simp only [numQubits_rings, window, ringEnv, Shape.size, Loc.base, Operand.eval, Nat.mul_one] at hx this ⊢
      split_ifs <;> omega
    rintro w₂ D₂ _ ⟨⟨holds, steps₂⟩, after₂⟩
    refine (hD.seen (after₁.trans (hD.writes_eq after₁ _ ▸ after₂)) (runs_stmt S₃ (by omega) (h₁.step after₂ holds)
      (Φ := ⊤) ((Stmt.total ..).of_path fun _ _ _ => trivial) le_rfl)).mono ?_
    rintro w₃ D₃ _ ⟨⟨h₃, -, steps₃⟩, -⟩
    refine ⟨(h₃.scratch (Agree.setAddr (.inr rfl) 0)).holdsW, ?_⟩
    have price : allocCost (numQubits (Rings K n)) ≤ 13 * (numQubits (Rings K n) + 1) * (1 + awt X) := by
      have : awt (numQubits (Rings K n)) ≤ awt X := Prog.awt_mono (by omega)
      simp only [allocCost, words_eq]
      linarith [show (numQubits (Rings K n) + 63) / 64 ≤ numQubits (Rings K n) + 1 by omega,
        Nat.zero_le (numQubits (Rings K n) * awt X)]
    have tape := Nat.mul_le_mul_right (1 + awt X)
      (show K * n + K + n + 1 ≤ numQubits (Rings K n) + K + n + 1 by rw [numQubits_rings]; omega)
    have new := Nat.mul_le_mul_right (1 + awt X)
      (show numQubits (Rings K n) + 1 ≤ numQubits (Rings K n) + K + n + 1 by omega)
    have := Nat.le_mul_of_pos_left (1 + awt X) (show 0 < K * n + K + n + 1 by omega)
    simp only [Nat.mul_assoc, Atom.steps, (h₀.eval_size vT).1] at *
    omega
  · generalize ITree.bind (⟦S₀⟧ r w) _ = t
    simp only [withFresh, withQubits, place, rename_bind, rename_alloc, rename_free, rename_done, rename_rename]
    exact congrArg (fun ρ => ITree.bind _ fun _ => ITree.bind (rename ρ _) _) (placed ▸ hC.placed.exchange_comp _)

end Code

/-! ## The loop as a statement -/

variable (vT : Var R (.nat T)) (vK : Var R (.nat K)) (vn : Var R (.nat n)) (vω : Var R (.nat ω))
  (room : 3 ≤ K * n + K * n) {I} {S₀ S₁ : Stmt Θ R (Led ω W) (Rings K n)} {S₂ : Stmt Θ R (Led ω W) Seen}
  (locates : Locates I S₀ S₁ S₂) (S₃ : Stmt Θ R (Led ω W) (Rings K n))

variable (S₁ S₂) in
include room in
theorem behaves_walkM (r : R.Val) (m : ℕ) (w : Ctx.Val (Led ω W)) :
    (walkM S₁ S₂ r m w).Behaves (numQubits (Rings K n)) False (fun π => m * (S₁.calls π + S₂.calls π))
      (max S₁.ancillas S₂.ancillas) := by
  induction m generalizing w with
  | zero => exact .done
  | succ m ih =>
    have act (w) := ((S₂.behaves r w).rename (isPlacement_aimed room w)).mono (fun _ => le_rfl)
      (le_max_right S₁.ancillas _) False.elim
    exact (((S₁.behaves r w).mono (fun _ => le_rfl) (le_max_left ..) False.elim).bind fun _ =>
      (act ..).bind fun _ => ih ..).mono (fun _ => by rw [Nat.succ_mul]; omega) le_rfl

/-- `k` operations, each of which may copy an address. -/
abbrev copying (k : ℕ) : Work ℕ := ⟨k, k, le_rfl⟩

private theorem price_walkTop_le {A : Bounds} {X stack anc : ℕ} (hA : A.Within X stack anc)
    (h : T + numQubits (Rings K n) + K + n ≤ X) (k : ℕ) : k * (1 + awt (walkTop T K n A)) ≤ (copying k).steps X := by
  rw [Work.steps_nat, ← Nat.mul_add]
  exact Nat.mul_le_mul_left k ((Nat.add_comm ..).trans_le (Nat.add_le_add (awt_le_copyCost (hA.upTo_le h)) (by decide)))

/-- On new wires: `S₀`, `T` rounds, and `S₃`. -/
@[expose] def walk : Stmt Θ R (Led ω W) [.vec 0 .one] := .prim
  { code := walkCode vT.ix vK.ix vn.ix vω.ix S₀.code S₁.code S₂.code S₃.code
    den := .mk fun r w => withFresh (numQubits (Rings K n)) 0
      ((⟦S₀⟧ r w).bind fun w => (walkM S₁ S₂ r T w).bind (⟦S₃⟧ r))
    cost E A π := let A' := A.fresh (numQubits (Rings K n))
      150 * (numQubits (Rings K n) + K + n + 1) * (1 + awt (walkTop T K n A')) +
        (S₀.cost π (ringEnv E) A' + S₃.cost π (ringEnv E) A') + T * (10 * (ω + 1) * (1 + awt (walkTop T K n A')) +
          (S₁.cost π (keepEnv (ringEnv E)) A' + S₂.cost π (seeEnv (ringEnv E)) A'))
    calls p := S₀.calls p + S₃.calls p + T * (S₁.calls p + S₂.calls p)
    stack := max (max S₀.stack S₃.stack) (max S₁.stack S₂.stack)
    hosted := ⊤
    ancillas := numQubits (Rings K n) + max (max S₀.ancillas S₃.ancillas) (max S₁.ancillas S₂.ancillas)
    realizes := by rw [Erased.out_mk]; exact runs_walk vT vK vn vω room locates
    behaves := fun r w => by
      rw [Erased.out_mk]
      refine (Behaves.withFresh (w := 0) (((S₀.behaves r w).mono (fun _ => le_rfl) (by omega) False.elim).bind fun _ =>
        ((behaves_walkM room ..).mono (fun _ => le_rfl) (le_max_right ..) id).bind fun _ =>
          (S₃.behaves ..).mono (fun _ => le_rfl) (by omega) False.elim)).mono (fun _ => by omega) le_rfl nofun
    avoids := fun _ => by simp [walkCode, walkLoop, Code.alloc, Stmt.handsNone_code]
    work := copying (150 * (numQubits (Rings K n) + K + n + 1)) + (S₀.work + S₃.work) +
      T • (copying (10 * (ω + 1)) + (S₁.work + S₂.work))
    peak := max (T + numQubits (Rings K n) + K + n) (max (max S₀.peak S₃.peak) (max S₁.peak S₂.peak))
    cost_le := fun E _ p X _ hA h => by
      have within := hA.fresh
      have part {Q} (S : Stmt Θ R (Led ω W) Q) {E' : Env} (len : E'.Q.length = Q.length)
          (stack : S.stack ≤ _) (anc : S.ancillas ≤ _) (peak : S.peak ≤ X) :=
        S.cost_le (p := p) len (within.mono stack anc) peak
      have price := price_walkTop_le within (le_of_max_le_left h)
      have around := Work.add_le (part S₀ (E' := ringEnv E) rfl (by omega) (by omega) (by omega))
        (part S₃ (E' := ringEnv E) rfl (by omega) (by omega) (by omega))
      have round := Work.add_le (part S₁ (E' := keepEnv (ringEnv E)) rfl (by omega) (by omega) (by omega))
        (part S₂ (E' := seeEnv (ringEnv E)) rfl (by omega) (by omega) (by omega))
      exact Work.add_le (Work.cast_add_le (price _) around) (Work.mul_le (Work.cast_add_le (price _) round) T) }

theorem den_walk (r w) : ⟦walk vT vK vn vω room locates S₃⟧ r w = withQubits (numQubits (Rings K n))
    ((⟦S₀⟧ r w).bind fun w => (walkM S₁ S₂ r T w).bind (⟦S₃⟧ r)) := by
  simp only [walk, Stmt.den_prim, Erased.out_mk, withFresh_zero]
  rfl

theorem ops_walk : (walk vT vK vn vω room locates S₃).ops = (150 * (numQubits (Rings K n) + K + n + 1) : ℕ) +
    (S₀.ops + S₃.ops) + T * ((10 * (ω + 1) : ℕ) + (S₁.ops + S₂.ops)) := rfl

end QL.Long
