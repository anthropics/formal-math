/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Device.Main
public import Crypto.Lang.Program.Time

/-! # The program that runs the tree machine, for any device that answers the host's instruction -/

public section

namespace QL.Machine

open Crypto Crypto.Lang Crypto.Comp ITree
open Asm (addendOps addendOps_def opCost)
open QL.BinaryTree hiding id

variable {Ω Ξ : Type}

/-- Oracles of unit price, and handlers with one short text. A program that makes `R` rounds works on `w R` of the
qubits on which it is started. -/
structure Device (Ω : Type) (w : ℕ → ℕ := fun _ => 0) : Type 1 where
  ar : ℕ → Arity Ω Empty
  H : Handlers (fun L => (ar L).qsig) w
  prices : ∀ L, (ar L).prices = 1
  uniform : ∀ L M R T K, (H L M R T K).code = (H 0 0 0 0 0).code
  light : ∀ {L M R x} T K, L ≤ x → M ≤ x → R ≤ x → 1 ≤ x → Light (H L M R T K) x T K
  short : H.Short
  /-- the handler for marked values -/
  N : Handlers (fun L => (ar L).qsig) w := fun _ _ _ _ _ => .skip
  uniformN : ∀ L M R T K, (N L M R T K).code = (N 0 0 0 0 0).code := by exact fun _ _ _ _ _ => rfl
  slightN : ∀ {L M R x} T K, L ≤ x → M ≤ x → R ≤ x → 1 ≤ x → Slight (N L M R T K) x := by
    exact fun _ _ _ _ _ _ => .skip
  shortN : N.Short := by exact Nat.zero_le _
  /-- what follows the handler -/
  E : Handlers (fun L => (ar L).qsig) w := fun _ _ _ _ _ => .skip
  uniformE : ∀ L M R T K, (E L M R T K).code = (E 0 0 0 0 0).code := by exact fun _ _ _ _ _ => rfl
  slightE : ∀ {L M R x} T K, L ≤ x → M ≤ x → R ≤ x → 1 ≤ x → Slight (E L M R T K) x := by
    exact fun _ _ _ _ _ _ => .skip
  shortE : E.Short := by exact Nat.zero_le _
  wires : ∀ R, w R ≤ R + 1 := by exact fun _ => Nat.zero_le _

private theorem code_whole {Θ Θ' : QSig Ω Ξ} {w L R T K w' L' R' T' K' : ℕ} {e e' N N' H H'} (he : e.code = e'.code)
    (hN : N.code = N'.code) (hH : H.code = H'.code) : (whole w L R T K (body (Θ := Θ) w L _ R T K e N H)).code =
      (whole w' L' R' T' K' (body (Θ := Θ') w' L' _ R' T' K' e' N' H')).code := by
  -- `same_code` finds the following facts about the parts of the program among the hypotheses
  have asks {M M'} : (compile (Θ := Θ) M asksEx).code = (compile (Θ := Θ') M' asksEx).code := by kernel_rfl
  have step {M M'} : (compile (Θ := Θ) M stepEx).code = (compile (Θ := Θ') M' stepEx).code := by kernel_rfl
  have push {M M' n n'} : (pushBits (Θ := Θ) M n).code = (pushBits (Θ := Θ') M' n').code := by kernel_rfl
  have last {L L' M M'} : (finish (Θ := Θ) L M).code = (finish (Θ := Θ') L' M').code := by kernel_rfl
  have round : (round N H).code = (round N' H').code := by same_code
  same_code

private theorem code_mainOf {Θ : ℕ → QSig Ω Ξ} {w : ℕ → ℕ} {N H : Handlers Θ w} {e} {Λ : ℕ}
    (h : (mainOf N H e Λ).body.code = (mainOf N H e 0).body.code) : (mainOf N H e Λ).code = (mainOf N H e 0).code := by
  obtain ⟨block, env⟩ := Layout.code_congr (L := (mainOf N H e Λ).layout) (L' := (mainOf N H e 0).layout) rfl 0
  have ret (E) : (mainOf N H e Λ).result.ret E = (mainOf N H e 0).result.ret E := by kernel_rfl
  simp only [Main.code, Layout.wrap, h, block, env [.vec (w (mid.eval Λ)) .one] [.vec (w (mid.eval 0)) .one] rfl, ret]

namespace Device

variable {w : ℕ → ℕ} (D : Device Ω w) (c : BinaryTree)

/-- The oracles for an input of `L` words. -/
abbrev Θ (L : ℕ) : QSig Ω Empty := (D.ar L).qsig

/-- The handler and what follows it. -/
abbrev served : Handlers D.Θ w := fun L M R T K => (D.H L M R T K).seq (D.E L M R T K)

private theorem uniform_served (L M R T K) : (D.served L M R T K).code = (D.served 0 0 0 0 0).code := by
  have handler := D.uniform L M R T K
  have after := D.uniformE L M R T K
  funext E
  simp only [Stmt.code, handler, after]

/-- The program that runs `c`. -/
@[expose] def program : Program (fun Λ => D.Θ (low.eval Λ)) (fun Λ => [.vec (w (mid.eval Λ)) .one]) mid.eval where
  main := mainOf D.N D.served fun _ M => load M c
  uniform _ := by
    exact code_mainOf (code_whole (funext (code_load c _ _)) ((D.uniformN ..).trans (D.uniformN ..).symm)
      ((D.uniform_served ..).trans (D.uniform_served ..).symm))

/-- What it does at the level `Λ` from the memory `μ`. -/
@[expose, irreducible]
noncomputable def den (Λ : ℕ) (μ : ℕ → Word) : Comp (D.Θ (low.eval Λ)) (Fin (mid.eval Λ) → Word) :=
  ((D.program c).main Λ).den μ

/-- The handler at the level `Λ`. -/
abbrev handler (Λ : ℕ) := D.H (low.eval Λ) (rows (mid.eval Λ)) (mid.eval Λ) ((lead .var).eval Λ) (width.eval Λ)

/-- The handler for marked values at the level `Λ`. -/
abbrev marker (Λ : ℕ) := D.N (low.eval Λ) (rows (mid.eval Λ)) (mid.eval Λ) ((lead .var).eval Λ) (width.eval Λ)

/-- The handler and what follows it at the level `Λ`. -/
abbrev server (Λ : ℕ) := D.served (low.eval Λ) (rows (mid.eval Λ)) (mid.eval Λ) ((lead .var).eval Λ) (width.eval Λ)

/-- The handlers host nothing and have no quantum instruction. -/
abbrev Plain : Prop := (((D.N 0 0 0 0 0).code handlerEnv).hostFree && ((D.H 0 0 0 0 0).code handlerEnv).hostFree &&
  ((D.E 0 0 0 0 0).code handlerEnv).hostFree) = true

/-- The device does not record. -/
abbrev Quiet : Prop := (D.N, D.E) = (fun _ _ _ _ _ => .skip, fun _ _ _ _ _ => .skip)

variable {D c} {Λ a b j L : ℕ}

private theorem den_eq (μ : ℕ → Word) : D.den c Λ μ = (⟦body _ _ _ _ _ _ (load _ c) (D.marker Λ) (D.server Λ)⟧
    { x := fun i => μ i } { y := fun i => μ (low.eval Λ + i) }).map (·.1) := by
  have whole {w L R T K S} (x : Fin L → Word) (y : Fin R → Word) :
      ⟦whole (Θ := D.Θ (low.eval Λ)) w L R T K S⟧ { x } { y } = ⟦S⟧ ((), (), (), (), (), x, ()) (y, ()) := by
    run_proc [Machine.whole, place, placement_all, rename_id]
    exact ITree.map_id' _
  rw [den]
  dsimp only [program, mainOf, Main.den]
  generalize body _ _ _ _ _ _ (load _ c) (D.marker Λ) (D.server Λ) = S
  rw [← whole]
  generalize ⟦Machine.whole _ _ _ _ _ S⟧ = φ
  refine congrArg₂ (fun r w => ITree.map (fun w => w.1) (φ r w)) ?_ ?_ <;>
    simp [Layout.readR, Layout.readW, memFrom]

section
universe u
variable {β : Type} {X : Type u} {R : Comp (D.Θ (low.eval Λ)) β → X → Prop} {halt : BinaryTree → X} {stop : X}
  {host : BinaryTree → (BinaryTree → X) → X} {mark : BinaryTree → X → X} {κ : (Fin (mid.eval Λ) → Word) →
    Comp (D.Θ (low.eval Λ)) β} {μ : ℕ → Word} {l : List Word}

/-- The program, then `κ`, is related to the run of `c` from the input `l`. -/
theorem rel_recorded (hH : Handles (D.server Λ) ((), (), (), (), ()) (400 * mid.eval Λ + 400) R host)
    (hN : Marks (D.marker Λ) ((), (), (), (), ()) (400 * mid.eval Λ + 400) R mark)
    (room : low.eval Λ + (3 * textSize c + 5) ≤ mid.eval Λ) (h₁ : ∀ y, R (κ (outWords _ y)) (halt y))
    (h₂ : R (κ fun _ => 0) stop) (hμ : ∀ i < low.eval Λ, μ i = l.getD i 0) :
    R ((D.den c Λ μ).bind κ) (recorded halt stop host mark (mid.eval Λ) (start (low.eval Λ) l) (c ⫶ nil)) := by
  rw [den_eq, ITree.bind_map, funext fun i : Fin (low.eval Λ) => hμ i i.2]
  exact hH.body hN (loads_load c) (by simp only [rows, Nat.mul_add]; omega) h₁ h₂ l _

/-- The same for a device that does not record. -/
theorem rel_den (hH : Handles (D.handler Λ) ((), (), (), (), ()) (400 * mid.eval Λ + 400) R host)
    (room : low.eval Λ + (3 * textSize c + 5) ≤ mid.eval Λ) (h₁ : ∀ y, R (κ (outWords _ y)) (halt y))
    (h₂ : R (κ fun _ => 0) stop) (hμ : ∀ i < low.eval Λ, μ i = l.getD i 0) (quiet : D.Quiet := by rfl) :
    R ((D.den c Λ μ).bind κ) (rounds halt stop host (mid.eval Λ) (start (low.eval Λ) l) (c ⫶ nil)) := by
  obtain ⟨marks, after⟩ := Prod.mk.inj quiet
  refine recorded_id ▸ rel_recorded (hH.seq (after := fun _ x => x) fun _ _ _ _ _ _ _ h => ?_)
    (by rw [marker, marks]; exact marks_skip) room h₁ h₂ hμ
  rw [after]
  exact h

end

private theorem numQubits_wires (w : ℕ) : Lang.numQubits [.vec w .one] = w := by simp [Lang.numQubits, Shape.size]

private theorem behaves_den (μ) : (D.den c Λ μ).Behaves (w (mid.eval Λ)) False ((D.program c).main Λ).body.calls
    ((D.program c).main Λ).body.ancillas := by
  rw [den]
  generalize (D.program c).main Λ = M
  have body := M.body.behaves
  rw [numQubits_wires] at body
  exact ((body ..).map _).mono (fun _ => le_rfl) le_rfl nofun

theorem scoped_den (μ) : (D.den c Λ μ).Scoped (w (mid.eval Λ)) := (behaves_den μ).isScoped

theorem total_den (μ) : (D.den c Λ μ).Total := ((behaves_den μ).calls_le 0).total

/-- The code of the program, started at the level `Λ` on `W` qubits. -/
theorem runs {C : Prog.Store} (hC : C.aregs 1 = Λ) {W : ℕ} (hW : w (mid.eval Λ) ≤ W := by exact Nat.zero_le _) :
    (D.program c).code.Runs (D.Θ (low.eval Λ)) (D.ar (low.eval Λ)).prices ⊤ W C
      (place id (w (mid.eval Λ)) W (D.den c Λ C.mem)) fun x E k =>
        x = E.words (mid.eval Λ) ∧ (D.program c).code.overhead + k ≤ (D.program c).time Λ 1 := by
  rw [D.prices]
  have run := ((D.program c).main Λ).runs hC ((D.program c).wires Λ) ((numQubits_wires _).trans_le hW) 1
  rw [(D.program c).uniform, numQubits_wires, ← den] at run
  exact run.use le_top fun _ _ _ h _ =>
    ⟨h.1.1, Nat.add_le_add ((Nat.le_add_right ..).trans (Nat.le_add_right ..)) h.1.2⟩

/-! ## Time -/

section
variable {Θ : QSig Ω Ξ} {w L M R T K o c p s a : ℕ} {N N' H H' E : MainHandler Θ w L M R T K}

private theorem within_body {x e} (h : Stmt.Within 1 o c p s a e (round N H) (round N' H')) : ∃ e',
    Stmt.Within 1 (R * o) (R * c) p s a e' (body w L M R T K x N H) (body w L M R T K x N' H') :=
  ⟨_, .letR <| .letW <| .letW <| .letW <| .letW <| .letW <| .letW <| .letW <| .letW <| .right <| .left <| .each <|
    .invoke h⟩

private theorem within_handler (h : H.Measured o c p s a) :
    Stmt.Within 1 o c p s a H.code (round N (H.seq E)) (round N (.seq .skip E)) :=
  .right (.ite_right (.right (.left (.left (.hole h)))))

private theorem within_after (h : E.Measured o c p s a) :
    Stmt.Within 1 o c p s a E.code (round N (H.seq E)) (round N (H.seq .skip)) :=
  .right (.ite_right (.right (.left (.right (.hole h)))))

private theorem within_marker (h : N.Measured o c p s a) : Stmt.Within 1 o c p s a N.code (round N H) (round .skip H) :=
  .right (.ite_left (.right (.left (.ite_right (.hole h)))))

end

private theorem measured_whole {Θ : QSig Ω Ξ} {w L R T K o c p s a} {S} (h : Stmt.Measured S o c p s a) :
    (whole (Θ := Θ) w L R T K S).Measured (100 * (2 * rows R + 1) + o) c (2 * rows R + 480 + p) s a := by
  have linear : 400 * R ≤ rows R := by nlinarith [Nat.zero_le (R * R)]
  have peak : S.peak ≤ p := h.peak
  refine ⟨?_, h.calls, ?_, ?_, h.ancillas⟩ <;> simp only [static]
  · rw [← add_assoc, ← Nat.cast_add, Nat.cast_add _ o]
    refine add_le_add (Nat.cast_le.2 ?_) h.ops
    simp only [addendOps_def, rows] at *
    omega
  · unfold rows at *
    omega
  · exact h.stack

/-- The program whose stack is written by the shortest text. -/
private abbrev shortest (D : Device Ω w) (Λ : ℕ) := mainOf D.N D.served (fun _ => loadUnit) Λ

private theorem below_shortest (Λ : ℕ) :
    ((D.program c).main Λ).body.Below (textSize c) (D.shortest Λ).body := by
  have load := below_load (Θ := D.Θ (low.eval Λ)) (M := rows (mid.eval Λ)) c
  dsimp only [program, shortest, mainOf]
  generalize Machine.load (rows _) c = S, loadUnit (rows _) = T at *
  unfold whole body setup
  repeat' first
    | exact load
    | with_reducible exact .refl load.pos
    | apply Stmt.Within.left
    | apply Stmt.Within.letR (e := fun _ => .skip)
    | apply Stmt.Within.letW (e := fun _ => .skip)
    | apply Stmt.Within.invoke (e := fun _ => .skip)

private theorem rows_le {R y : ℕ} (h : R ≤ 2 * y) (hy : 1 ≤ y) : rows R ≤ 2 ^ 12 * y ^ 2 :=
  calc rows R ≤ 2 * y * (2 ^ 11 * y) := Nat.mul_le_mul h (by omega)
    _ = 2 ^ 12 * y ^ 2 := by ring

/-- The measures in `y`, `A`, `B`, if `L ≤ R ≤ 2 y` and `2 B ≤ A`. -/
private theorem measured_sizes {L R y A B : ℕ} (hL : L ≤ R) (hR : R ≤ 2 * y) (hy : 1 ≤ y) (hB : 1 ≤ B)
    (hA : 2 * B ≤ A) :
    (whole _ L R A B (body _ _ _ _ _ _ (loadUnit _) (D.N L (rows R) R A B) (D.served L (rows R) R A B))).Measured
      (2 ^ 170 * (y ^ 19 * A)) (2 ^ 170 * (y ^ 19 * A)) (2 ^ 108 * (y ^ 6 * A)) (2 ^ 77 * y ^ 6)
      (2 ^ 78 * (y ^ 6 * B)) := by
  have hM : rows R ≤ 2 ^ 12 * y ^ 2 := rows_le hR hy
  have square : y ≤ y ^ 2 := Nat.le_self_pow two_ne_zero _
  have handler := D.light (L := L) (R := R) A B (by omega) hM (by omega) (by omega)
  have marker := D.slightN (L := L) (R := R) A B (by omega) hM (by omega) (by omega)
  have after := D.slightE (L := L) (R := R) A B (by omega) hM (by omega) (by omega)
  have bare := tame_bare (Θ := D.Θ L) (w := w R) (L := L) (R := R) A B (by omega) hM (by omega) (by omega)
  have pow (i k) (h : i ≤ k := by decide) : y ^ i ≤ y ^ k := Nat.pow_le_pow_right hy h
  have times (i k) (Z : ℕ) (hZ : 1 ≤ Z) (h : i ≤ k := by decide) : y ^ i ≤ y ^ k * Z :=
    (pow i k h).trans (Nat.le_mul_of_pos_right _ hZ)
  have sum : A + B + 1 ≤ 2 * A := by omega
  replace bare := (within_body (within_marker marker)).choose_spec.measured bare
  replace bare := (within_body (within_after after)).choose_spec.measured bare
  refine (measured_whole ((within_body (within_handler handler)).choose_spec.measured bare)).mono ?_ ?_ ?_ ?_ ?_ <;>
    clear handler marker after bare <;> generalize rows R = M at *
  · have ⟨const, heap, loop⟩ : y ^ 0 ≤ y ^ 19 * A ∧ y ^ 2 ≤ y ^ 19 * A ∧ y ^ 18 ≤ y ^ 19 * A :=
      ⟨times 0 19 A (by omega), times 2 19 A (by omega), times 18 19 A (by omega)⟩
    have marks : y ^ 19 ≤ y ^ 19 * A := times 19 19 A (by omega)
    grw [hM, hR, sum]
    ring_nf at *
    omega
  · have loop : y ^ 12 ≤ y ^ 19 * A := times 12 19 A (by omega)
    have marks : y ^ 13 ≤ y ^ 19 * A := times 13 19 A (by omega)
    have calls : y ^ 13 * A ≤ y ^ 19 * A := Nat.mul_le_mul_right A (pow 13 19)
    grw [hR, show A + 1 ≤ 2 * A by omega]
    ring_nf at *
    omega
  · have ⟨const, heap, loop⟩ : y ^ 0 ≤ y ^ 6 * A ∧ y ^ 2 ≤ y ^ 6 * A ∧ y ^ 6 ≤ y ^ 6 * A :=
      ⟨times 0 6 A (by omega), times 2 6 A (by omega), times 6 6 A (by omega)⟩
    grw [hM, sum]
    ring_nf at *
    omega
  · ring_nf
    omega
  · have loop : y ^ 6 ≤ y ^ 6 * B := times 6 6 B hB
    have cells : y ^ 2 * B ≤ y ^ 6 * B := Nat.mul_le_mul_right B (pow 2 6)
    grw [show B + 1 ≤ 2 * B by omega]
    ring_nf at *
    omega

private theorem measured_shortest (h : Packs a b j L) : (D.shortest (packed a b j L)).body.Measured
    (2 ^ 170 * ((2 ^ j) ^ 19 * 2 ^ a)) (2 ^ 170 * ((2 ^ j) ^ 19 * 2 ^ a)) (2 ^ 108 * ((2 ^ j) ^ 6 * 2 ^ a))
    (2 ^ 77 * (2 ^ j) ^ 6) (2 ^ 78 * ((2 ^ j) ^ 6 * 2 ^ b)) := by
  obtain ⟨acts, cells, rounds, words⟩ := h.eval
  have small : L < 2 ^ j := h.low_lt
  dsimp only [shortest, mainOf]
  generalize low.eval _ = L', mid.eval _ = R, (lead .var).eval _ = T, width.eval _ = K at *
  subst acts cells words
  exact measured_sizes (by omega) (by omega) j.two_pow_pos b.two_pow_pos h.two_mul_width

/-- The further qubits of the handler are linear in `2 ^ b`. -/
theorem ancillas_handler (h : Packs a b j L) :
    (D.handler (packed a b j L)).ancillas ≤ 2 ^ 78 * ((2 ^ j) ^ 6 * 2 ^ b) := by
  obtain ⟨-, cells, rounds, words⟩ := h.eval
  have small : L < 2 ^ j := h.low_lt
  have hM : rows (mid.eval (packed a b j L)) ≤ 2 ^ 12 * (2 ^ j) ^ 2 := rows_le (by omega) j.two_pow_pos
  have square : 2 ^ j ≤ (2 ^ j) ^ 2 := Nat.le_self_pow two_ne_zero _
  refine (D.light _ _ (by omega) hM (by omega) (by omega)).ancillas.trans ?_
  have fixed : (2 ^ j) ^ 6 ≤ (2 ^ j) ^ 6 * 2 ^ b := Nat.le_mul_of_pos_right _ b.two_pow_pos
  have linear : (2 ^ j) ^ 2 * 2 ^ b ≤ (2 ^ j) ^ 6 * 2 ^ b :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right j.two_pow_pos (by decide))
  grw [cells, show 2 ^ b + 1 ≤ 2 * 2 ^ b by have := b.two_pow_pos; omega]
  clear * - fixed linear
  generalize 2 ^ j = y, 2 ^ b = B at *
  ring_nf at *
  omega

/-- The further qubits are those of the handler. -/
private theorem ancillas_le : ((D.program c).main Λ).body.ancillas ≤ (D.handler Λ).ancillas := by
  have bare {Θ : QSig Ω Empty} {w L M R T K} :
      (body (Θ := Θ) w L M R T K (loadUnit M) .skip (.seq .skip .skip)).ancillas = 0 := by
    kernel_rfl
  let x := low.eval Λ + rows (mid.eval Λ) + mid.eval Λ + 1
  have handler : Light (D.handler Λ) x _ _ := D.light _ _ (by omega) (by omega) (by omega) (by omega)
  have marker : Slight (D.marker Λ) x := D.slightN _ _ (by omega) (by omega) (by omega) (by omega)
  have after : Slight (D.E _ (rows (mid.eval Λ)) (mid.eval Λ) ((lead .var).eval Λ) (width.eval Λ)) x :=
    D.slightE (L := low.eval Λ) _ _ (by omega) (by omega) (by omega) (by omega)
  have shortest : (D.shortest Λ).body.ancillas ≤ (D.handler Λ).ancillas := by
    have plus := (within_body (x := loadUnit _) (within_handler { handler with ancillas := le_rfl })).choose_spec
      |>.ancillas.trans (add_le_add_left ((within_body (within_after after)).choose_spec.ancillas.trans
        (within_body (within_marker marker)).choose_spec.ancillas) _)
    rwa [bare, zero_add, zero_add] at plus
  exact (below_shortest Λ).ancillas.trans (Nat.add_le_add_right shortest 0)

theorem qubitsWithin_den {q : ℕ} (h : (D.handler Λ).ancillas ≤ q) (μ) :
    QubitsWithin (w (mid.eval Λ) + q : ℕ) (w (mid.eval Λ)) (D.den c Λ μ) :=
  (behaves_den μ).qubitsWithin.mono (Nat.cast_le.2 (Nat.add_le_add_left (ancillas_le.trans h) _))

private theorem wires_le (D : Device Ω w) (h : Packs a b j L) : w (mid.eval (packed a b j L)) ≤ 2 ^ a := by
  have rounds := h.eval.2.2.1
  have := D.wires (mid.eval (packed a b j L))
  have := h.low_lt
  have := h.two_mul_mid
  have := h.two_mul_width
  omega

/-- The largest number that the program handles. -/
private theorem peak_le (h : Packs a b j L) :
    ((D.program c).main (packed a b j L)).peak ≤ 2 ^ 110 * ((2 ^ j) ^ 6 * 2 ^ a) := by
  have below := below_shortest (D := D) (c := c) (packed a b j L)
  have unit := measured_shortest (D := D) h
  have level : packed a b j L < 2 * 2 ^ a := h.packed_lt
  have wires := wires_le D h
  generalize packed a b j L = Λ at *
  have layout : ((D.program c).main Λ).layout.r.peak + ((D.program c).main Λ).layout.w.peak ≤
      100 * (Λ + 1) := by
    refine Eq.trans_le (b := low.peak Λ + (mid.peak Λ + ((lead .var).peak Λ + (width.peak Λ + (low.peak Λ + 0)))) +
      (mid.peak Λ + 0)) (by kernel_rfl) ?_
    simp only [low, mid, width, rest, lead, LenExpr.peak, Magnitude.num_nat]
    omega
  have result : ((D.program c).main Λ).result.demand.peak = 0 := by kernel_rfl
  obtain ⟨-, -, peak, stack, ancillas⟩ := below.measured unit
  have cells : (2 ^ j) ^ 6 * 2 ^ b ≤ (2 ^ j) ^ 6 * 2 ^ a :=
    Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ two_pos).trans h.two_mul_width)
  have acts : 2 ^ a ≤ (2 ^ j) ^ 6 * 2 ^ a := Nat.le_mul_of_pos_left _ (by positivity)
  have fixed : (2 ^ j) ^ 6 ≤ (2 ^ j) ^ 6 * 2 ^ a := Nat.le_mul_of_pos_right _ a.two_pow_pos
  rw [Main.peak, result, numQubits_wires]
  omega

theorem below_code :
    Asm.Code.Within (textSize c) .skip (D.program c).code (mainOf D.N D.served (fun _ => loadUnit) 0).code :=
  have below := below_shortest (D := D) (c := c) 0
  ((below.code _).left (.refl below.pos)).andThen _

section Text

variable {Θ : ℕ → QSig Ω Ξ} {N N' H H' : Handlers Θ w}

/-- The handler at the level 0. -/
private abbrev atZero (H : Handlers Θ w) :=
  H (low.eval 0) (rows (mid.eval 0)) (mid.eval 0) ((lead .var).eval 0) (width.eval 0)

/-- No handler. -/
private abbrev absent : Handlers Θ w := fun _ _ _ _ _ => .skip

private theorem within_mainOf {o c p s a e}
    (h : Stmt.Within 1 o c p s a e (round (atZero N) (atZero H)) (round (atZero N') (atZero H'))) :
    Asm.Code.Within 1 (e handlerEnv) (mainOf N H (fun _ => loadUnit) 0).code
      (mainOf N' H' (fun _ => loadUnit) 0).code := by
  have whole := (.letR <| .invoke <| .letR <| .letW <| .letW <| .letW <| .letW <| .letW <| .letW <| .letW <| .letW <|
    .right <| .left <| .each <| .invoke h : Stmt.Within 1 _ _ p s a _ (mainOf N H (fun _ => loadUnit) 0).body
      (mainOf N' H' (fun _ => loadUnit) 0).body)
  refine (congrArg (Asm.Code.Within 1 · _ _) (congrArg e ?_)).mpr (((whole.code _).left (.refl one_pos)).andThen _)
  kernel_rfl

end Text

/-- The text is the text without handlers with the three handlers put in. -/
theorem fills_shortest : ∃ c d : Asm.Code Ω Empty,
    ((D.N 0 0 0 0 0).code handlerEnv).Within 1 (mainOf D.N D.served (fun _ => loadUnit) 0).code c ∧
      ((D.H 0 0 0 0 0).code handlerEnv).Within 1 c d ∧ ((D.E 0 0 0 0 0).code handlerEnv).Within 1 d
        (mainOf (Θ := D.Θ) (w := w) (fun _ _ _ _ _ => .skip) (fun _ _ _ _ _ => .seq .skip .skip)
          (fun _ => loadUnit) 0).code := by
  let x := low.eval 0 + rows (mid.eval 0) + mid.eval 0 + 1
  have marker := within_mainOf (N := D.N) (N' := absent) (H := D.served) (H' := D.served)
    (within_marker (D.slightN (x := x) _ _ (by omega) (by omega) (by omega) (by omega)))
  have handler := within_mainOf (N := absent) (N' := absent) (H := D.served)
    (H' := fun L M R T K => .seq .skip (D.E L M R T K))
    (within_handler (D.light (x := x) _ _ (by omega) (by omega) (by omega) (by omega)))
  have after := within_mainOf (N := absent) (N' := absent) (H := fun L M R T K => .seq .skip (D.E L M R T K))
    (H' := fun _ _ _ _ _ => .seq .skip .skip)
    (within_after (D.slightE (x := x) _ _ (by omega) (by omega) (by omega) (by omega)))
  rw [D.uniformN] at marker
  rw [D.uniform] at handler
  rw [D.uniformE] at after
  exact ⟨_, _, marker, handler, after⟩

private theorem overhead_shortest : (D.shortest 0).code.overhead ≤ 10000000 := by
  obtain ⟨_, _, marker, handler, after⟩ := fills_shortest (D := D)
  have := marker.overhead
  have := handler.overhead
  have := after.overhead
  have bare := (code_bare (Θ := D.Θ) (w := w)).1
  have ⟨shortN, short, shortE⟩ : D.N.Short ∧ D.H.Short ∧ D.E.Short := ⟨D.shortN, D.short, D.shortE⟩
  unfold shortest Handlers.Short at *
  omega

private theorem overhead_le : (D.program c).code.overhead ≤ 2 * textSize c * 10000000 :=
  below_code.overhead.trans ((Nat.add_zero _).trans_le (Nat.mul_le_mul_left _ overhead_shortest))

private theorem setup_le : ((D.program c).main Λ).setup ≤ 200 :=
  calc _ = (mainOf (w := w) (Θ := D.Θ) (fun _ _ _ _ _ => .skip) (fun _ _ _ _ _ => .skip)
        (fun _ => loadUnit) 0).setup := by
        kernel_rfl
    _ ≤ 200 := Nat.le_of_ble_eq_true (by kernel_rfl)

/-- The time is linear in `2 ^ a`. -/
theorem time_le (h : Packs a b j L) :
    (D.program c).time (packed a b j L) 1 ≤ 2 ^ 200 * textSize c * ((2 ^ j) ^ 19 * (2 ^ a * (a + 1))) := by
  have below := below_shortest (D := D) (c := c) (packed a b j L)
  have unit := measured_shortest (D := D) h
  have calls := (below.measured unit).calls
  have cost := ((D.program c).main _).cost_le setup_le (below.measured unit).ops (peak_le h) 1
  have price : opCost (2 ^ 110 * ((2 ^ j) ^ 6 * 2 ^ a)) ≤ 2 ^ 13 * (a + 1) := by
    have digits : j < a := h.mid_lt.trans h.width_lt
    rw [← pow_mul, ← pow_add, ← pow_add, Asm.opCost_pow]
    omega
  have addend : addendOps (2 ^ 110 * ((2 ^ j) ^ 6 * 2 ^ a)) ≤ 2 ^ 111 * ((2 ^ j) ^ 19 * 2 ^ a) := by
    have power : (2 ^ j) ^ 6 * 2 ^ a ≤ (2 ^ j) ^ 19 * 2 ^ a :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right j.two_pow_pos (by decide))
    have pos : 0 < (2 ^ j) ^ 6 * 2 ^ a := by positivity
    rw [addendOps_def]
    omega
  have low : 2 ^ a ≤ (2 ^ j) ^ 19 * 2 ^ a := Nat.le_mul_of_pos_left _ (by positivity)
  have wires := ((numQubits_wires _).trans_le (wires_le D h)).trans low
  have level : Prog.wt (packed a b j L) ≤ 2 * ((2 ^ j) ^ 19 * 2 ^ a) + 1 := by
    have below : packed a b j L < 2 * 2 ^ a := h.packed_lt
    have words := Prog.wt_le_succ (packed a b j L)
    omega
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add overhead_le wires) level) cost).trans ?_
  grw [price, addend, calls]
  rw [← mul_assoc _ (2 ^ a)]
  have pos : 0 < (2 ^ j) ^ 19 * 2 ^ a := by positivity
  have text : 0 < textSize c := textSize_pos c
  generalize (2 ^ j) ^ 19 * 2 ^ a = Z, textSize c = k at *
  have once : k ≤ k * Z := Nat.le_mul_of_pos_right _ pos
  have plain : k * Z ≤ k * Z * (a + 1) := Nat.le_mul_of_pos_right _ a.succ_pos
  have fixed : Z * (a + 1) ≤ k * (Z * (a + 1)) := Nat.le_mul_of_pos_left _ text
  have small : Z ≤ k * Z := Nat.le_mul_of_pos_left _ text
  clear * - once plain fixed small text
  ring_nf at *
  omega

end Device

end QL.Machine
