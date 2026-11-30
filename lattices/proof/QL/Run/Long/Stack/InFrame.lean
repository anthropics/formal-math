/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Stack.Frame
public import QL.Run.Short.Refine
import QL.Comb.List.Basic

/-! # Programs that work in a frame

`InFrame`: one program carries out an algorithm above the contents of a frame, in memory `(M + 1) · poly`. -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg Tape

/-- One program carries out `t i` in any frame that holds `V i`, in memory `(M i + 1) · poly`. The stacks with local
numbers hold `L i` at the start and `L' i b` when `b` is returned. -/
structure InFrame (Γ : Ctx) (V : Γ.ι → List BinaryTree) (M : Γ.ι → ℕ∞) (L : Γ.ι → St) {S : Γ.ι → Interface}
    [∀ i, InterfaceCode (S i)]
    [∀ i, SigBig (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)] (ans : ∀ i, AllowedAnswers (S i)) (L' : ∀ i, β i → St)
    (t : ∀ i, Alg (S i) (β i)) : Prop where
  run : ∃ᵈ w : ℕ, ∃ A, FitM (Γ.frame V) (fun p => M p.1) A ∧
    Stk (Γ.frame V) (fun p => p.2.1.over (L p.1)) (fun p => p.2.1.top + w) (fun p => p.2.1.h + A p) (fun p => ans p.1)
      (fun p b => p.2.1.over (L' p.1 b)) fun p => t p.1

/-- The stacks `L i` have the height `O((M i + 1) · poly)`. -/
@[expose] def Shallow (Γ : Ctx) (M : Γ.ι → ℕ∞) (L : Γ.ι → St) : Prop := ∃ n, Fit Γ M n ∧ ∀ i c, (L i c).length ≤ n i

variable {Γ Δ : Ctx} {V W : Γ.ι → List BinaryTree} {M M' : Γ.ι → ℕ∞} {L L₁ L₂ : Γ.ι → St} {N N' n : Γ.ι → ℕ}
  {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] [∀ i, InterfaceCode (S' i)]
  [∀ i, SigBig (S' i)] {α β γ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)]
  {ans : ∀ i, AllowedAnswers (S i)} {ans' : ∀ i, AllowedAnswers (S' i)} {L' : ∀ i, β i → St} {t : ∀ i, Alg (S i) (β i)}
  {R R' : Γ.ι → Prop} {a : ∀ i, α i} {b : ∀ i, β i}

protected theorem Fit.prefixCode {v : Γ.ι → BinaryTree} (h : Fit Γ M fun i => (v i).size) :
    Fit Γ M fun i => (v i).prefixCode.length :=
  (h.mul (.const 2)).of_le fun _ => length_prefixCode_le _

theorem Fit.seg {v : Γ.ι → BinaryTree} (h : Fit Γ M fun i => (v i).size) : Fit Γ M fun i => (seg (v i)).length :=
  (h.mul (.const 2)).of_le fun _ => (length_seg _).le

namespace Shallow

theorem nil : Shallow Γ M fun _ => tab [] := ⟨_, .const 0, fun _ _ => le_rfl⟩

theorem put (h : Shallow Γ M L) (c : ℕ) {x : Γ.ι → List Sym} (hx : Fit Γ M fun i => (x i).length) :
    Shallow Γ M fun i => (L i).put c (x i) := by
  obtain ⟨n, hn, low⟩ := h
  refine ⟨_, hx.add hn, fun i k => ?_⟩
  have := low i k
  beta_reduce
  rw [St.put_apply]
  split <;> simp <;> omega

local_rules [weaken] Shallow

theorem putSeg (h : Shallow Γ M L) (c : ℕ) {v : Γ.ι → BinaryTree} (hv : Fit Γ M fun i => (v i).size) :
    Shallow Γ M fun i => (L i).put c (seg (v i)) := h.put c hv.seg

theorem putLaid (h : Shallow Γ M L) (c : ℕ) {v : Γ.ι → BinaryTree} (hv : Fit Γ M fun i => (v i).size) :
    Shallow Γ M fun i => (L i).put c (laid (v i).prefixCode) :=
      h.put c (hv.prefixCode.of_le fun _ => (length_laid _).le)

/-- All entries of the table are short. -/
theorem tab {l : Γ.ι → List (List Sym)} (hn : Fit Γ M n) (h : ∀ i, ∀ x ∈ l i, x.length ≤ n i) :
    Shallow Γ M fun i => tab (l i) := ⟨n, hn, fun i => List.getD_of_forall (h i) (Nat.zero_le _)⟩

end Shallow

namespace InFrame

/-- The program is run in a frame that is computed. -/
theorem use (h : InFrame Γ V M L ans L' t) {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) {F : Δ.ι → Frame} (hF : Poly Δ F)
    (ok : ∀ j, (F j).Ok (V (φ j))) : ∃ᵈ w : ℕ, ∃ A, FitM Δ (fun j => M (φ j)) A ∧
      Stk Δ (fun j => (F j).over (L (φ j))) (fun j => (F j).top + w) (fun j => (F j).h + A j) (fun j => ans (φ j))
        (fun j b => (F j).over (L' (φ j) b)) fun j => t (φ j) :=
  have ⟨w, _, hA, run⟩ := h
  have placed := hφ.cut (α := fun _ => Frame) (P := fun i F => F.Ok (V i)) hF ok
  ⟨w, _, hA.le placed, run.le placed⟩

theorem le (h : InFrame Γ V M L ans L' t) {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) :
    InFrame Δ (fun j => V (φ j)) (fun j => M (φ j)) (fun j => L (φ j)) (fun j => ans (φ j)) (fun j => L' (φ j))
      fun j => t (φ j) := ⟨h.use hφ.ext .var fun p => p.2.2⟩

theorem starts (h : InFrame Γ V M L₁ ans L' t) (e : ∀ i, L₁ i = L i) : InFrame Γ V M L ans L' t := funext e ▸ h

theorem ends {L'' : ∀ i, β i → St} (h : InFrame Γ V M L ans L'' t) (e : ∀ i b, (t i).Out (ans i) b → L'' i b = L' i b) :
    InFrame Γ V M L ans L' t :=
  have ⟨w, A, hA, run⟩ := h
  ⟨w, A, hA, run.congr (fun _ => rfl) (fun _ => rfl) fun p b o => congrArg _ (e p.1 b o)⟩

theorem mono (h : InFrame Γ V M L ans L' t) (hM : FitM Γ M' M) : InFrame Γ V M' L ans L' t :=
  have ⟨w, A, hA, run⟩ := h
  ⟨w, A, hA.mono hM.weaken, run⟩

/-- The long variables are found in another list of stacks. -/
theorem reframe (h : InFrame Γ V M L ans L' t) (g : List ℕ → List ℕ) (hg : Poly (Γ.frame W) fun p => g p.2.1.vars)
    (ok : ∀ i (F : Frame), F.Ok (W i) → Frame.Ok { F with vars := g F.vars } (V i)) : InFrame Γ W M L ans L' t :=
  ⟨h.use (Δ := Γ.frame W) (F := fun p => { p.2.1 with vars := g p.2.1.vars }) Ctx.Le.refl.ext
    (hg.frame_mk (Frame.poly_dst Poly.var) (Frame.poly_top Poly.var)) fun p => ok _ _ p.2.2⟩

/-- The long variables are not used. -/
theorem dropVars (h : InFrame Γ (fun _ => []) M L ans L' t) : InFrame Γ V M L ans L' t :=
  h.reframe (fun _ => []) .nil fun _ _ ok => ok.pick (ix := []) .nil .nil

theorem pure (h : Poly Γ b) (e : ∀ i, L' i (b i) = L i) : InFrame Γ V M L ans L' fun i => .pure (b i) :=
  ⟨0, _, .of_bd (.const 0), .pure h.weaken fun p => congrArg _ (e p.1)⟩

/-- An algorithm on short data. -/
theorem feas (h : Feas Γ ans t) (short : ∀ i, (t i).Asks (ans i) SigBig.Small) (low : Shallow Γ M L) :
    InFrame Γ V M L ans (fun i _ => L i) t :=
  have ⟨_, hn, low⟩ := low
  ⟨0, _, hn.weaken, .feas h.weaken (fun p => short p.1) fun p => p.2.2.over_le (low p.1)⟩

/-- The long part of the query lies on the stack `1` and is replaced by that of the answer. -/
theorem ask {q : ∀ i, (S i).Query} (h : PolyT Γ fun i => InterfaceCode.q (q i))
    (small : Small Γ (fun i => (S i).Answer (q i)) fun i => ans i (q i))
    (low : Shallow Γ M fun i => (L i).put 1 (SigBig.q (q i))) :
    InFrame Γ V M (fun i => (L i).put 1 (SigBig.q (q i))) ans (fun i a => (L i).put 1 (SigBig.a (q i) a))
      fun i => .ask (q i) := by
  obtain ⟨n, hn, low⟩ := low
  refine ⟨0, _, hn.weaken, (Stk.ask (Γ := Γ.frame V) (σ := fun p => p.2.1.over (L p.1)) (h.le Ctx.Le.refl.ext)
    small.weaken fun p => ?_).congr (fun _ => rfl) (fun p => (p.2.2.over_put (c := 1)).symm)
      fun p _ _ => (p.2.2.over_put (c := 1)).symm⟩
  exact (p.2.2.over_put (c := 1)).subst (motive := fun s : St => s.Le _) (p.2.2.over_le (low p.1))

/-- The value that lies on the stack `1` is recorded. -/
theorem stamp {v : Γ.ι → BinaryTree} (hN : Fit Γ (fun i => N i) fun i => (v i).size) :
    InFrame Γ V M (fun i => (L i).put 1 (cur (v i))) ans (fun i (_ : Unit) => L i)
      fun i => after (N i) (.note (v i)) := by
  obtain ⟨K, hK, le⟩ := (hN.mul (.const 2)).exists_nat
  refine ⟨1, _, .of_bd (.const 0), (Stk.stamp (Γ := Γ.frame V) (σ := fun p => p.2.1.over (L p.1)) hK.weaken
    (fun p => (length_prefixCode_le _).trans (le p.1)) fun _ => Nat.succ_pos _).congr (fun _ => rfl)
      (fun p => (p.2.2.over_put (c := 1)).symm) fun _ _ _ => rfl⟩

theorem bind {k : ∀ i, β i → Alg (S i) (γ i)} {L'' : ∀ i, γ i → St} (h : InFrame Γ V M L ans L' t)
    (hk : InFrame (Γ.ext β fun i => (t i).Out (ans i)) (fun p => V p.1) (fun p => M p.1) (fun p => L' p.1 p.2.1)
      (fun p => ans p.1) (fun p => L'' p.1) fun p => k p.1 p.2.1) :
    InFrame Γ V M L ans L'' fun i => (t i).bind (k i) := by
  obtain ⟨w₁, A, hA, first⟩ := h
  obtain ⟨w₂, B, hB, second⟩ := hk.use (Δ := (Γ.frame V).ext _ fun p => (t p.1).Out (ans p.1))
    (Ctx.Le.refl.ext.ext.cut .var fun p => p.2.2) (.weaken .var) fun p => p.1.2.2
  obtain ⟨K, hK, le⟩ := hB.of_ext first.small
  refine ⟨max w₁ w₂, _, hA.max (.scale hK), .bind (first.mono (fun _ => ?_) fun _ => ?_)
    (second.mono (fun _ => ?_) fun p => ?_)⟩
  · omega
  · gcongr; exact le_max_left ..
  · omega
  · gcongr; exact le_max_of_le_right (le p)

theorem cond {c : Γ.ι → BinaryTree} (hc : Computes Γ c) (hR : TellsApart c R R')
    (h : InFrame (Γ.sub R) (fun p => V p.1) (fun p => M p.1) (fun p => L p.1) (fun p => ans p.1) (fun p => L' p.1)
      fun p => t p.1)
    (h' : InFrame (Γ.sub R') (fun p => V p.1) (fun p => M p.1) (fun p => L p.1) (fun p => ans p.1) (fun p => L' p.1)
      fun p => t p.1) : InFrame Γ V M L ans L' t := by
  obtain ⟨w₁, A, ⟨_, hK, le⟩, yes⟩ := h.use (Δ := (Γ.frame V).sub fun p => R p.1)
    (Ctx.Le.refl.ext.sub.toSub fun p => p.2) (.weakenSub .var) fun p => p.1.2.2
  obtain ⟨w₂, B, ⟨_, hK', le'⟩, no⟩ := h'.use (Δ := (Γ.frame V).sub fun p => R' p.1)
    (Ctx.Le.refl.ext.sub.toSub fun p => p.2) (.weakenSub .var) fun p => p.1.2.2
  refine ⟨max w₁ w₂, _, .scale (hK.of_sub.max hK'.of_sub), .cond hc.weaken (fun p => hR p.1)
    (yes.mono (fun _ => ?_) fun p => ?_) (no.mono (fun _ => ?_) fun p => ?_)⟩
  · omega
  · exact add_le_add_right ((le p).trans (scale_mono (by simp [p.2]) _)) _
  · omega
  · exact add_le_add_right ((le' p).trans (scale_mono (by simp [p.2]) _)) _

theorem loop {r : ∀ i, α i → Alg (S i) (α i ⊕ β i)} {s : ∀ i, α i} {La : ∀ i, α i → St} (hs : Poly Γ s)
    (e : ∀ i, La i (s i) = L i)
    (round : InFrame (Γ.ext α fun i => Reach (ans i) (r i) (s i)) (fun p => V p.1) (fun p => M p.1)
      (fun p => La p.1 p.2.1) (fun p => ans p.1) (fun p => Sum.elim (La p.1) (L' p.1)) fun p => r p.1 p.2.1)
    (small : Small Γ α fun i => Reach (ans i) (r i) (s i)) : InFrame Γ V M L ans L' fun i => .loop (r i) (s i) := by
  obtain ⟨w, A, hA, run⟩ := round.use (Δ := (Γ.frame V).ext _ fun p => Reach (ans p.1) (r p.1) (s p.1))
    (Ctx.Le.refl.ext.ext.cut .var fun p => p.2.2) (.weaken .var) fun p => p.1.2.2
  obtain ⟨K, hK, le⟩ := hA.of_ext small.weaken
  refine ⟨w, _, .scale hK, .loop (sa := fun p x => p.2.1.over (La p.1 x)) hs.weaken (fun p => congrArg _ (e p.1))
    ((run.mono (fun _ => le_rfl) fun p => add_le_add_right (le p) _).congr (fun _ => rfl) (fun _ => rfl) ?_)
    small.weaken⟩
  rintro p (_ | _) - <;> rfl

/-- Another algorithm that pays for this one and whose outputs are not longer. -/
theorem refine {u : ∀ i, Alg (S i) (α i)} {Lu : ∀ i, α i → St} (h : InFrame Γ V M L ans Lu u) (φ : ∀ i, β i → α i) {K}
    (hK : PBd Γ K) (r : ∀ i, Alg.Refines (ans i) (K i) (u i) (t i) (φ i))
    (e : ∀ i b, (t i).Out (ans i) b → enc (φ i b) = enc b ∧ Lu i (φ i b) = L' i b)
    (out : ∀ i b, (t i).Out (ans i) b → (u i).Out (ans i) (φ i b)) : InFrame Γ V M L ans L' t := by
  obtain ⟨w, A, hA, run⟩ := h
  obtain ⟨m, hm, small⟩ := run.small
  exact ⟨w, A, hA,
    run.refine (fun p => φ p.1) hK.weaken (fun p => r p.1) (fun p b o => (e p.1 b o).imp_right (congrArg _))
    ⟨m, hm, fun p b o => (congrArg size (e p.1 b o).1).ge.trans (small p _ (out p.1 b o))⟩⟩

/-- The same for outputs that stay hidden. -/
theorem refineHid {β : Γ.ι → Type} {t : ∀ i, Alg (S i) (Hid (β i))} {L' : ∀ i, Hid (β i) → St}
    {u : ∀ i, Alg (S i) (α i)} {Lu : ∀ i, α i → St} (h : InFrame Γ V M L ans Lu u) (φ : ∀ i, Hid (β i) → α i) {K}
    (hK : PBd Γ K) (r : ∀ i, Alg.Refines (ans i) (K i) (u i) (t i) (φ i))
    (e : ∀ i b, (t i).Out (ans i) b → enc (φ i b) = enc b ∧ Lu i (φ i b) = L' i b := by exact fun _ _ _ => ⟨rfl, rfl⟩) :
    InFrame Γ V M L ans L' t :=
  have ⟨w, A, hA, run⟩ := h
  ⟨w, A, hA, run.refine (fun p => φ p.1) hK.weaken (fun p => r p.1) (fun p b o => (e p.1 b o).imp_right (congrArg _))
    .hid⟩

/-- The oracles do not matter if they are not called. -/
theorem lift {u : ∀ i, Alg (S' i) (β i)} (h : InFrame Γ V M L ans' L' u)
    (e : ∀ i ω (_ : Marking (ω → ℝ≥0∞)) (E : FnT (S i) ω) (E' : FnT (S' i) ω) y f μ,
        (u i).wp E' y f μ ≤ (t i).wp E y f μ)
    (out : ∀ i b, (t i).Out (ans i) b → (u i).Out (ans' i) b) : InFrame Γ V M L ans L' t :=
  have ⟨w, A, hA, run⟩ := h
  ⟨w, A, hA, run.lift (fun p => e p.1) fun p => out p.1⟩

/-- An inner computation, with further variables on the stacks `xs`, puts its result on the stack `d`. -/
theorem inner {x : ∀ i, β i → List Sym}
    (h : InFrame Γ (fun i => W i ++ V i) M (fun _ => tab []) ans (fun i b => tab [x i b]) t)
    (xs : List ℕ) (d : ℕ) (holds : ∀ i, List.Forall₂ (fun c v => L i c = seg v) xs (W i)) (low : Shallow Γ M L)
    (apart : Distinct (1 :: d :: xs) := by decide) : InFrame Γ V M L ans (fun i b => (L i).put d (x i b)) t := by
  obtain ⟨n, hn, low⟩ := low
  obtain ⟨w, A, hA, run⟩ := h.use (Δ := Γ.frame V) Ctx.Le.refl.ext (Poly.var.frame_inner xs d)
    fun p => p.2.2.inner apart (holds p.1) (low p.1)
  exact ⟨9 + w, _, FitM.add hn.weaken hA, (run.mono (fun _ => (add_assoc ..).le) fun _ => (add_assoc ..).le).congr
    (fun _ => rfl) (fun _ => Frame.over_nil) fun p _ _ => p.2.2.inner_result⟩

/-- The calls to `S'` are answered by a program that finds the long part of the query on its stack `1`. -/
theorem answer {t : ∀ i, Alg (S i ⊞ S' i) (β i)} {h : ∀ i, ∀ q : (S' i).Query, Alg (S i) ((S' i).Answer q)}
    (ht : InFrame Γ V M L (fun i => (ans i).add (ans' i)) L' t)
    (asks : Γ.Bdd fun i K => ∀ q, (t i).Asked ((ans i).add (ans' i)) (.inr q) → (InterfaceCode.q q).size ≤ K)
    (hh : InFrame (Γ.query S' fun i q => (t i).Asked ((ans i).add (ans' i)) (.inr q)) (fun _ => []) (fun p => M p.1)
      (fun p => tab [[], SigBig.q p.2.1]) (fun p => ans p.1) (fun p a => tab [[], SigBig.a p.2.1 a])
      fun p => h p.1 p.2.1)
    (sure : ∀ i q, (t i).Asked ((ans i).add (ans' i)) (.inr q) → (h i q).Sure (ans i) (ans' i q)) :
    InFrame Γ V M L ans L' fun i => (t i).answer (h i) := by
  obtain ⟨w, A, hA, caller⟩ := ht
  obtain ⟨a, ha, asks⟩ := asks
  let Δ := ((Γ.frame V).query (fun p => S' p.1) fun p q => (t p.1).Asked ((ans p.1).add (ans' p.1)) (.inr q)).hid
    (fun _ => St) fun p s => (s.put 0 (SigBig.q p.2.1)).Le (p.1.2.1.h + A p.1)
  have ok (p : Δ.ι) : Frame.Ok ⟨[], 1, 2, p.2.1.val, p.1.1.2.1.h + A p.1.1⟩ [] := ⟨.nil, by simp, by simp, p.2.2.of_put⟩
  obtain ⟨w', B, hB, handler⟩ := hh.use (Δ := Δ) (Ctx.Le.refl.ext.ext.ext.cut (Poly.weaken .var) fun p => p.1.2.2)
    (.frame_mk .nil (.const 1) (.const 2)) ok
  obtain ⟨_, hK, le⟩ := hB
  obtain ⟨_, hK, le₁⟩ := hK.of_hid
  obtain ⟨K, hK, le₂⟩ := hK.of_ext ⟨_, ha.weaken, fun p => asks p.1⟩
  refine ⟨w + (2 + w'), _, hA.add (.scale hK), .answer (caller.mono (fun _ => by omega) fun _ => le_rfl)
    ⟨_, ha.weaken, fun p => asks p.1⟩ ((handler.mono (fun _ => ?_) fun p => ?_).congr (fun _ => rfl)
      (fun p => (ok p).over_call) fun p _ _ => (ok p).over_call) (fun p => sure p.1) fun _ => ?_⟩
  · dsimp only; omega
  · have room := (le p).trans (scale_mono ((le₁ ..).trans (le₂ ..)) _)
    exact (add_le_add_right room _).trans_eq (add_assoc ..)
  · gcongr; exact le_self_add

end InFrame

local_rules InFrame

end QL
