/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Problems.DetClose
public import QL.Close.Letters.Close
import QL.Tree.Bits

/-! # Deterministic reductions between lattice problems as programs that are not told the approximation factor -/

public section

open scoped ENNReal

namespace QL.Common

open Alg

/-- With any oracle that answers instances by solutions with probability at least `p`. -/
theorem Det.prob_spec {I α : Type} {O : I → Type} {t : Alg (askSig I O) α} {B : Search I O} {m : ℕ} {P : α → Prop}
    (h : Det t B m P) (p : ℝ) : t.prob (B.spec p) (¬P ·) ≤ m * .ofReal (1 - p) := by
  refine (congrArg (prob _ · _) (subst_ask t).symm).trans_le (h _ _ _ _ fun q inst => prob_ask_le fun μ hμ => ?_)
  calc _ = 1 - μ.prob {o | ∃ y ∈ o, B.IsSolution q y} := μ.pr_compl _
    _ ≤ 1 - p := sub_le_sub_left (hμ inst) _

variable {I I' : ℕ → ℕ → Type} {O : ∀ d n, I d n → Type} {e : ℕ → ℕ} {r : ℕ}
  [∀ d n, Enc (I d n)] [∀ d n, Enc (I' d n)] [∀ d n x, Enc (O d n x)]

/-- The dimension `d`, a rank `n ≥ r`, and a factor `γ` with `1 ≤ γ ≤ 2^g`. -/
private structure RedPar (r : ℕ) : Type where
  (d n g : ℕ)
  γ : ℝ
  le_rank : r ≤ n
  one_le : 1 ≤ γ
  le : γ ≤ 2 ^ g

/-- The text `t` reduces `A` to `B` in every dimension `d` and rank `n ≥ r`; it is fast if the answers solve `B`. -/
structure SoundRed (r : ℕ) (A : ∀ n (_ : ℝ) d, Search (I d n) (O d n))
    (B : ∀ n (_ : ℝ) d, Search (I' d n) fun _ => RatVector (e d))
    (t : ∀ {d n} x, Alg (askSig (I' d n) fun _ => RatVector (e d)) (Option (O d n x)))
    (ok : ∀ n (_ : ℝ) d, I d n → I' d n → Prop) : Prop where
  sound {d n : ℕ} {γ : ℝ} {x : I d n} : r ≤ n → 1 ≤ γ → (A n γ d).IsInstance x →
    (t x).Abides (B n γ d).ans (ok n γ d x) fun o => ∃ y ∈ o, (A n γ d).IsSolution x y
  posed {d n : ℕ} {γ : ℝ} {x : I d n} {q} : ok n γ d x q → (B n γ d).IsInstance q
  fits {d n g : ℕ} {γ : ℝ} : γ ≤ 2 ^ g → (B n γ d).Fits (solBd g)
  dim {Γ : Ctx} {d n : Γ.ι → ℕ} {γ : Γ.ι → ℝ} {x : ∀ i, I (d i) (n i)} :
    Poly Γ x → (∀ i, (A (n i) (γ i) (d i)).IsInstance (x i)) → PolyU Γ fun i => e (d i)
  time {Γ : Ctx} {d n g : Γ.ι → ℕ} {γ : Γ.ι → ℝ} {x : ∀ i, I (d i) (n i)} {ans} :
    Short Γ ⊤ ans → (∀ i q o, ans i q o → (B (n i) (γ i) (d i)).ans q o) → PBd Γ g →
    Poly Γ x → (∀ i, r ≤ n i) → (∀ i, 1 ≤ γ i) → (∀ i, γ i ≤ 2 ^ g i) → (∀ i, (A (n i) (γ i) (d i)).IsInstance (x i)) →
    Brisk Γ ans fun i => t (x i)

variable [∀ d n, Enc.Injective (I' d n)] [∀ d n x, Enc.Injective (O d n x)] {A : ∀ n (_ : ℝ) d, Search (I d n) (O d n)}
  {B : ∀ n (_ : ℝ) d, Search (I' d n) fun _ => RatVector (e d)}
  {t : ∀ {d n} x, Alg (askSig (I' d n) fun _ => RatVector (e d)) (Option (O d n x))}
  {ok : ∀ n (_ : ℝ) d, I d n → I' d n → Prop} (h : SoundRed r A B @t ok)
include h

/-- The text that stops at a call without an answer is fast if the answers that come are solutions. -/
private theorem SoundRed.brisk_answered {Γ : Ctx} {d n g : Γ.ι → ℕ} {γ : Γ.ι → ℝ} {x : ∀ i, I (d i) (n i)}
    {ans : ∀ i, AllowedAnswers (askSig (I' (d i) (n i)) fun _ => RatVector (e (d i)))}
    (solved : ∀ i q y, ans i q (some y) → (B (n i) (γ i) (d i)).ans q (some y)) (hg : PBd Γ g) (hx : Poly Γ x)
    (short : Short Γ ⊤ ans) (rank : ∀ i, r ≤ n i) (one : ∀ i, 1 ≤ γ i)
    (le : ∀ i, γ i ≤ 2 ^ g i) (inst : ∀ i, (A (n i) (γ i) (d i)).IsInstance (x i)) :
    Brisk Γ ans fun i => answered (t (x i)) := by
  let given i : AllowedAnswers (askSig (I' (d i) (n i)) fun _ => RatVector (e (d i))) :=
    fun q o => ans i q o ∧ (B (n i) (γ i) (d i)).ans q o
  have fast : Brisk Γ given fun i => t (x i) :=
    h.time (Small.mono (by exact short) fun _ _ => And.left) (fun _ _ _ => And.right) hg hx rank one le inst
  exact Common.brisk_answered fast (fun _ _ _ => trivial) short fun i q y answer => ⟨answer, solved i q y answer⟩

omit [∀ d n, Enc.Injective (I' d n)] [∀ d n x, Enc.Injective (O d n x)] in
/-- The solutions of the instances that are asked have polynomial size. -/
theorem SoundRed.exists_short :
    ∃ᵈ k : ℕ, ∀ (d n g : ℕ) (γ : ℝ), r ≤ n → 1 ≤ γ → γ ≤ 2 ^ g → ∀ x, (A n γ d).IsInstance x →
    (t x).Asks (B n γ d).ans fun q => ∀ y, (B n γ d).IsSolution q y → leafCount y ≤ (g + leafCount x + 2) ^ k := by
  let ι := Σ k : RedPar r, {x // (A k.n k.γ k.d).IsInstance x}
  let ans (i : ι) : AllowedAnswers (askSig (I' i.1.d i.1.n) fun _ => RatVector (e i.1.d)) :=
    fun q o => (∀ y ∈ o, leafCount y ≤ solBd i.1.g q) ∧ (B i.1.n i.1.γ i.1.d).ans q o
  let Γ := untoldCtx (fun i : ι => i.1.g) fun i => i.2.1
  have factor : PBd Γ fun i => i.1.g := pbd_untold
  have short : Short Γ ⊤ ans :=
    (Small.of_le (pbd_solBd factor.weaken Poly.var.leafCount) fun _ _ => id).option.mono fun _ _ => And.left
  obtain ⟨K, hK, query_le⟩ := (h.time short (fun _ _ _ => And.right) factor poly_untold (·.1.le_rank) (·.1.one_le)
    (·.1.le) (·.2.2)).asks
  obtain ⟨k, hk⟩ := (by poly : PBd Γ fun i => 32 * (K i + i.1.g) ^ 3).exists_le
  refine ⟨k, fun d n g γ rank one le x hx q asked y sol => ?_⟩
  let i : ι := ⟨⟨d, n, g, γ, rank, one, le⟩, x, hx⟩
  have posed {q} (asked : (t x).Asked (B n γ d).ans q) := h.posed ((h.sound rank one hx).asks q asked)
  have fitting : (t x).Asked (ans i) q := by
    refine (mono_of_asked_both fun q asked _ o answer => ⟨?_, answer⟩).2 q asked
    obtain ⟨_, rfl, sol⟩ := answer (posed asked)
    rintro _ ⟨⟩
    exact h.fits le q _ (posed asked) sol
  calc leafCount y ≤ 32 * (leafCount q + g) ^ 3 := h.fits le q y (posed asked) sol
    _ ≤ 32 * (K i + g) ^ 3 := by
      gcongr
      exact query_le i q fitting
    _ ≤ (g + leafCount x + 2) ^ k := hk i

/-- One program, which reads the answers bit by bit and is told neither the factor nor their length. -/
theorem SoundRed.exists_asker : ∃ᵈ s : Tape.Source × ℕ, ∀ (d n g : ℕ) (γ : ℝ), r ≤ n → 1 ≤ γ → γ ≤ 2 ^ g →
    ∀ x, (A n γ d).IsInstance x → (asker s).Converses (g + 1) x ((B n γ d).spec 1) (answered (t x)) ∧
      (asker s).FindsWithEvery x ((B n γ d).spec 1) 1 fun o : Option (O d n x) =>
        ∃ y ∈ o, (A n γ d).IsSolution x y := by
  let ι := Σ k : RedPar r, {x // (A k.n k.γ k.d).IsInstance x}
  let ans (i : ι) (b : ℕ) : AllowedAnswers (askSig (I' i.1.d i.1.n) fun _ => RatVector (e i.1.d)) :=
    fun q o => ∀ y ∈ o, leafCount y ≤ b ∧ (B i.1.n i.1.γ i.1.d).IsInstance q ∧ (B i.1.n i.1.γ i.1.d).IsSolution q y
  let Γ := untoldCtx (fun p : ι × ℕ => p.1.1.g + p.2) fun p => p.1.2.1
  have factor : PBd Γ fun p => p.1.1.g := pbd_untold.of_le fun _ => Nat.le_add_right ..
  have longest : PBd Γ fun p => p.2 := pbd_untold.of_le fun _ => Nat.le_add_left ..
  have short : Short Γ ⊤ fun p => ans p.1 p.2 :=
    (Small.of_le longest.weaken fun _ _ => id).option.mono fun _ _ answer y hy => (answer y hy).1
  have dim : PolyU Γ fun p => e p.1.1.d := h.dim poly_untold (·.1.2.2)
  obtain ⟨s, closes⟩ := exists_converser (ans := ans) (u := fun i => i.1.g) (x := fun i => i.2.1)
    (t := fun i => answered (t i.2.1))
    (h.brisk_answered (fun _ _ y answer _ => ⟨y, rfl, (answer y rfl).2.2⟩) factor poly_untold short (·.1.1.le_rank)
      (·.1.1.one_le) (·.1.1.le) (·.1.2.2))
    (polyDec_vec (.fin dim.weaken))
    (fun _ _ _ le _ _ answer y hy => (answer y hy).imp_left (·.trans le)) fun _ _ => nofun
  refine ⟨s, fun d n g γ rank one le x hx => ?_⟩
  let i : ι := ⟨⟨d, n, g, γ, rank, one, le⟩, x, hx⟩
  have solved {q o} (possible : Laws.ans (S := askSig _ _) ((B n γ d).spec 1) q o) : (B n γ d).ans q o := fun inst =>
    have ⟨_, hμ, ne⟩ := possible
    PMF.mem_of_one_le_pr (A := {o | ∃ y ∈ o, (B n γ d).IsSolution q y}) (hμ inst) ne
  have sound := h.sound rank one hx
  have allowed : Allowed (ans i) (answered (t x)) ((B n γ d).spec 1) := by
    rintro b q asked μ hμ o possible brief y rfl
    have inst := h.posed (asks_answered (fun _ y answer _ => ⟨y, rfl, (answer y rfl).2.2⟩) sound.asks q asked)
    obtain ⟨_, ⟨⟩, sol⟩ := solved ⟨μ, hμ, possible⟩ inst
    exact ⟨(leafCount_le_length_bitsOf _).trans (brief _ rfl), inst, sol⟩
  have halts : Brisk ⟨Unit, fun _ => .nil, fun _ => 0⟩ (fun _ => ⨆ b, ans i b) fun _ => answered (t x) := by
    have some {q y} (answer : (⨆ b, ans i b) q (some y)) : (B n γ d).IsInstance q ∧ (B n γ d).IsSolution q y := by
      simp only [iSup_apply, iSup_Prop_eq] at answer
      exact answer.elim fun _ answer => (answer y rfl).2
    refine h.brisk_answered (γ := fun _ => γ) (fun _ _ y answer _ => ⟨y, rfl, (some answer).2⟩) (.const g) (.const x) ?_
      (fun _ => rank) (fun _ => one) (fun _ => le) fun _ => hx
    refine (Small.of_le (pbd_solBd (.const g) Poly.var.leafCount) fun _ _ => id).option.mono ?_
    rintro ⟨_, q, _⟩ _ answer y rfl
    exact h.fits le q y (some answer).1 (some answer).2
  obtain ⟨text, finds⟩ := closes i (g + 1) ((B n γ d).spec 1) le_rfl allowed
  refine ⟨text, finds (ne_top_of_le_ne_top (halts.events_ne_top ()) (wp_mono_laws (fun _ _ => id) le_rfl zero_le))
    1 _ le_rfl ((prob_eq_zero ?_).trans_le zero_le)⟩
  refine (sure_answered (fun _ _ => solved) (fun q asked none => ?_) sound.sure).mono fun _ => not_not.2
  obtain ⟨_, ⟨⟩, -⟩ := solved none (h.posed (sound.asks q asked))

end QL.Common
