/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Stacks.Serving
import QL.Run.Long.Stack.Moves.Trees

/-! # The host carries out a text on short data

The input is any list of words, which the text knows as a string of bits, beside the number that the program is told;
the output is any string of bits. -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg Tape Crypto

/-- The bits of the input and the number `L` are known. -/
abbrev Tape.fed {ι : Type} (sz L : ι → ℕ) (input : ι → List Word) : Ctx :=
  (bare sz).ext (fun _ => List Bool × UnaryNumber) fun i a => a = (unpack (input i), ⟨L i⟩)

variable {ι : Type} {sz L : ι → ℕ} {input : ι → List Word}

theorem Tape.poly_fed : Poly (fed sz L input) fun p => (unpack (input p.1), UnaryNumber.mk (L p.1)) :=
  Poly.var.congr fun p => p.2.2

theorem Tape.small_fed_bits (hin : PBd (bare sz) fun i => 64 * (input i).length) (hL : PBd (bare sz) L) :
    Small (bare sz) (fun _ => List Bool × UnaryNumber) fun i a => a = (unpack (input i), ⟨L i⟩) := by
  refine ⟨_, (((PBd.const 2).mul hin).add hL).add (.const 2), ?_⟩
  rintro i _ rfl
  have := leafCount_bits_le (unpack (input i))
  simp [leafCount] at this ⊢
  omega

theorem Tape.small_fed (hin : PBd (bare sz) fun i => (input i).length) (hL : PBd (bare sz) L) :
    Small (bare sz) (fun _ => List Bool × UnaryNumber) fun i a => a = (unpack (input i), ⟨L i⟩) :=
  small_fed_bits ((PBd.const 64).mul hin) hL

/-- Both are read off the stack for calls. -/
private theorem Errand.fed (hin : PBd (bare sz) fun i => (input i).length) (hL : PBd (bare sz) L) :
    Move (bare sz)
      (fun i => tab [[], laid (unpack (input i)) ++ none :: ((List.replicate (L i) false).map some ++ [none])])
      (fun _ => tab []) (fun _ => 0) fun i => (unpack (input i), UnaryNumber.mk (L i)) := by
  refine .bind (.loadBits 1 (fun i => (unpack (input i)).reverse)
    (r := fun i => (List.replicate (L i) false).map some ++ [none]) (fun _ => by simp [Tape.tab, laid])
    (((PBd.const 64).mul hin).of_le fun _ => by simp)) ?_
  refine .bind (a := fun p : Σ _, _ => List.replicate (L p.1) false) (.loadBits 1 _ (r := fun _ => [])
    (fun _ => by simp) (hL.weaken.of_le fun _ => by simp)) ?_
  refine .ends (.give (.mk ?_ ?_)) fun _ => by stacks []
  · exact Poly.var.weaken.list_reverse.congr fun p => by rw [p.1.2.2, List.reverse_reverse]
  · exact Poly.var.un_length.congr fun p => congrArg _ ((congrArg _ p.2.2).trans List.length_replicate)

/-- One program for texts on short data whose calls are answered by `h`; an event takes `z` steps. Words after the
input do not matter. -/
theorem Feas.exists_hosted {S : ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {t : ∀ i, Alg (S i) (List Bool)} {G : ι → Type} {rans : ∀ i, AllowedAnswers (rawSig (G i))}
    {h : ∀ i q, Alg (rawSig (G i)) ((S i).Answer q)} {a : ι → ℕ}
    (ht : Feas (fed sz L input) (fun p => ans p.1) fun p => t p.1) (hin : PBd (bare sz) fun i => (input i).length)
    (hL : PBd (bare sz) L) (ha : PBd (bare sz) a)
    (hh : Server (fed sz L input) (fun p => (t p.1).Asked (ans p.1)) (fun p => rans p.1) fun p => h p.1)
    (sure : ∀ i q, (t i).Asked (ans i) q → (h i q).Sure (rans i) (ans i q)) :
    ∃ᵈ s : Source, ∃ z, PBd (bare sz) z ∧ ∀ i, ∃ ρ : ℕ, 30 ≤ ρ ∧ bodyConst s.width s.code + 10 ≤ z i ∧
      ∀ (Ω : Type) (ar : Arity Ω Empty) (xc : Ext (Adjoin Ω)) (ω : Type) (_ : Marking (ω → ℝ≥0∞))
        (V : FnT (effSig (Machine.Rec ar)) ω) (O : FnT outerSig ω) τ E F μ Sx N whole, V.Good ⊤ →
        Serves xc recordC V τ O Sx ⊤ N → Marks O → Repays O (τ * ρ) (ans i) (t i) (h i) (rans i) (a i) E →
        Lies (Prog.memOf whole) 0 (input i) →
        Goes V τ (shownBy F) ⊤ 0 (s.voiced xc) (.start [(input i).length, L i] whole) μ
          (z i * τ + (t i).wp (E.price (z i * τ)) (z i * τ) F μ) := by
  let Γ := fed sz L input
  have answered : InFrame Γ (fun _ => []) (fun _ => ⊤) (fun _ => tab []) (fun p => rans p.1) (fun _ _ => tab [])
      fun p => (t p.1).inr.answer (h p.1) :=
    (InFrame.feas (ht.inr (ans := fun p : Γ.ι => (rans p.1).add (ans p.1)))
      (fun _ _ o => have ⟨_, _, e⟩ := asked_subst o; e ▸ ⟨rfl, fun _ => rfl⟩) .nil).answer
      (ht.asks.imp fun _ _ short q o => short q o.of_inr)
      ((InFrame.le hh (Δ := Γ.query _ fun p q => (t p.1).inr.Asked ((rans p.1).add (ans p.1)) (.inr q))
        (Ctx.Le.refl.ext.cut .var fun p => p.2.2.of_inr)).mono .top) fun _ q o => sure _ q o.of_inr
  let text i : Alg (rawSig (G i)) (Hid (List Bool × St)) :=
    after 0 (((t i).inr.answer (h i)).bind fun l => charge 0 ⟨(l, tab [])⟩)
  have program : InFrame (bare sz) (fun _ => []) (fun _ => ⊤) _ rans (fun _ b => b.val.leaves) text :=
    .afterGiven (Errand.fed hin hL) (answered.andThen (.of_enc (b := fun _ => ()) (.ends
      (.pushAll 1 ((Poly.var.list_map (f := fun _ => some) Poly.var.some).list_append (.const [none])).list_reverse)
      fun _ => by simp [Prod.leaves])
      fun _ => rfl))
  obtain ⟨w, kit⟩ := exists_kit (π := id) program
  obtain ⟨R, Z, hZ, kit⟩ := kit (2 + w) le_rfl
  obtain ⟨m, hm, short⟩ := ht.small.of_ext (small_fed hin hL)
  let many i := 64 * (input i).length + L i + m i + a i + 10
  refine ⟨⟨R, 2 + w⟩, fun i => many i * Z i,
    ((((((PBd.const 64).mul hin).add hL).add hm).add ha).add (.const 10)).mul hZ, fun i => ?_⟩
  obtain ⟨κ, fits, carries⟩ := kit i _ le_rfl
  refine ⟨κ.ρ, le_trans (by omega) fits.rate, ?_,
    fun Ω ar xc ω _ V O τ E F μ Sx N whole hV hx marks ⟨good, E', good', le, calls⟩ reads => ?_⟩
  · have := fits.event
    have := Nat.mul_pos fits.pos fits.rate_le.1
    exact le_trans (by dsimp only; omega) (Nat.mul_le_mul_right _ (show 2 ≤ many i by simp only [many]; omega))
  obtain ⟨fast, cheap⟩ := fits.paid τ
  generalize hy : κ.k * (τ * κ.ρ) = y at fast cheap
  have spent : (text i).wp (E'.price y) y (fun b μ => y * (1 + b.val.1.length : ℕ) + F b.val.1 μ) μ ≤
      (m i + 3 : ℕ) * y + (t i).wp (E.price ((a i + 1 : ℕ) * y)) ((a i + 1 : ℕ) * y) F μ := by
    rw [wp_after_apply, wp_bind, Alg.answer, wp_subst, Alg.inr, wp_subst, show m i + 3 = 0 + 1 + (m i + 2) by omega,
      Nat.cast_add (0 + 1), add_mul _ ((m i + 2 : ℕ) : ℝ≥0∞), Nat.cast_succ 0, add_assoc (_ * y)]
    refine add_le_add_right (wp_le_apply (good.price _) (le_mul_of_one_le_left' (Nat.one_le_cast.2 (a i).succ_pos))
      (fun q o f μ => ?_) (fun l o μ => ?_) μ) _
    · simp only [wp_ask, wp_bind, wp_tick_apply]
      refine (add_le_add_right (calls y fast q o f μ) y).trans_eq ?_
      change y + ((a i * (0 + 1) : ℕ) * y + E q f μ) = (a i + 1 : ℕ) * y + E q f μ
      push_cast; ring
    · have := (length_lt_leafCount l).trans_le (short i _ rfl l o)
      rw [wp_charge_apply, ← add_assoc, mul_comm y, ← add_mul]
      exact add_le_add_left (mul_le_mul_left (by norm_cast; dsimp only; omega) _) _
  have rounds := carries i rfl _ inferInstance O _ y (F ·.1) μ _ hx.good marks hy.le ⟨E', good', le, spent⟩
  rw [placed_tab, fits.code] at rounds
  refine (goes_hostProgram (d := { Kit.dims _ _ (L i) 0 (input i) Sx N with told := L i, whole }) (g := ⊤)
    (M := ⊤) (M' := ⊤) { Kit.suits (w := 2 + w) (L := L i) (m := 0) (N := N) with } hx hV fits.large le_rfl
    (.of_check rfl) fits.dear (fun _ _ => le_top) le_top rfl
    (fun n => add_le_add_right (by rw [add_top]; exact rounds n) _) reads).mono ?_
  have event {n : ℕ} (le : n ≤ many i) : n * y ≤ (many i * Z i : ℕ) * τ := by
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul' (Nat.cast_le.2 le) ((le_mul_of_one_le_left' (Nat.one_le_cast.2 (by decide))).trans cheap)
  grw [fast, ← add_assoc, ← add_assoc, mul_comm y, ← add_one_mul, ← add_mul, ← Nat.cast_succ, ← Nat.cast_add]
  exact add_le_add (event (by simp only [many]; omega))
    (wp_price_mono_apply good (event (by simp only [many]; omega)) μ)

end QL
