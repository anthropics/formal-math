/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Party.AsText
public import QL.Data.Sizes.Unary
public import QL.Run.Short.Stacks
import QL.Data.Number.Fin
public import QL.Text.Alg.Memory.Keeper.Beside
public import QL.Data.Basic.Compare

/-! # The configurations of the tree machine between two messages of a party

At the host's instruction the value `nil ⫶ nil` asks for a fair bit and `(nil ⫶ nil) ⫶ q` puts the query `q`. A program
that carries out an algorithm plays the party to which it unfolds (`Unfolds.played`). -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree

/-- The size of the situation, and a bound for every polynomial in its parts, are computed in unary. -/
class Ctx.Metered (Γ : Ctx) : Prop where
  sz : PolyU Γ Γ.sz
  unary : Γ.Unary

theorem Ctx.Metered.of_sz {Γ : Ctx} (h : PolyU Γ Γ.sz) : Γ.Metered := ⟨h, .of_sz h⟩

instance {Γ : Ctx} [Γ.Metered] {α : Γ.ι → Type} {_ : ∀ i, Enc (α i)} {P : ∀ i, α i → Prop} :
    (no_index (Γ.ext α P)).Metered :=
  ⟨Poly.un_add (Poly.weaken Ctx.Metered.sz) Poly.var.un_leafCount, Ctx.Metered.unary.ext α P⟩

/-- A polynomial bound is below one that is computed. -/
theorem PBd.exists_unary {Γ : Ctx} [Γ.Metered] {n : Γ.ι → ℕ} (h : PBd Γ n) : ∃ m, PolyU Γ m ∧ ∀ i, n i ≤ m i :=
  Ctx.Metered.unary n h

namespace Cryptography

/-- From `(v, l)` the machine acts as the party `t` and reaches the stack `k` with the output, within `n` steps, as long
as the answers lie in `ans`. -/
inductive Plays {S : Interface} [InterfaceCode S] {α : Type} [Enc α] (ans : AllowedAnswers S) (k : BinaryTree) :
    ℕ → BinaryTree → BinaryTree → Process S α → Prop
  | ret {n v l a} : Loose n v l (enc a) k → Plays ans k n v l (.ret a)
  | coin {n m v l l' f} : Loose n v l (nil ⫶ nil) (circ ⫶ l') → (∀ b : Bool, Plays ans k m (enc b) l' (f b)) →
      Plays ans k (n + m + 1) v l (.draw fair f)
  | ask {n m v l l' q f} : Loose n v l ((nil ⫶ nil) ⫶ InterfaceCode.q q) (circ ⫶ l') →
      (∀ a, ans q a → Plays ans k m (enc a) l' (f a)) → Plays ans k (n + m + 1) v l (.ask q f)

namespace Plays

open Process

variable {S : Interface} [InterfaceCode S] {α : Type} [Enc α] {ans : AllowedAnswers S}
  {t : Process S α} {k v v' l l' c d : BinaryTree} {m n s : ℕ}

theorem mono (h : Plays ans k n v l t) (e : n ≤ m) : Plays ans k m v l t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' e
  cases h with
  | ret h => exact .ret (h.mono e)
  | coin h h' => simpa only [add_assoc] using Plays.coin (h.mono (Nat.le_add_left _ m)) h'
  | ask h h' => simpa only [add_assoc] using Plays.ask (h.mono (Nat.le_add_left _ m)) h'

theorem toFair (h : Plays ans k n v l t) : t.Fair ans n := by
  induction h with
  | ret => exact .ret
  | coin _ _ ih => exact (Fair.coin ih).mono (by omega)
  | ask _ _ ih => exact (Fair.ask ih).mono (by omega)

theorem loose (h : Plays ans k n v' l' t) (p : Loose s v l v' l') : Plays ans k (s + n) v l t := by
  cases h with
  | ret h => exact .ret ((p.trans h).mono (by omega))
  | coin h h' => exact (Plays.coin (p.trans h) h').mono (by omega)
  | ask h h' => exact (Plays.ask (p.trans h) h').mono (by omega)

theorem pre (h : Plays ans k n v' l' t) (p : Steps s v l v' l') : Plays ans k (s + n) v l t := h.loose p.loose

theorem via (h : Plays ans k n v' (c ⫶ k) t) (e : Eval d v v' s) : Plays ans k (s + 1 + n) v (comp d c ⫶ k) t :=
  h.pre (e.andThen c k)

end Plays

end Cryptography

open Cryptography Process Alg Tape

/-! ## Values that follow a party -/

section
variable {T : Interface} {γ : Type}

open Classical in
/-- What remains of a party after the exchanges, the earliest first. -/
private noncomputable def remains : Process T γ → History T → Option (Process T γ)
  | u, [] => some u
  | .ask q k, e :: l => if h : e.1 = q then remains (k (h ▸ e.2)) l else none
  | _, _ :: _ => none

private theorem remains_snoc {u : Process T γ} {l q k} (h : remains u l = some (.ask q k)) (a) :
    remains u (l ++ [⟨q, a⟩]) = some (k a) := by
  induction l generalizing u with
  | nil => cases u <;> cases h; simp [remains]
  | cons e l ih =>
    cases u <;> simp only [remains, List.cons_append, reduceCtorEq] at h ⊢
    split at h
    exacts [(dite_eq_left ‹_›).trans (ih h), nomatch h]

variable (A : AllowedAnswers T) (u : Process T γ)

/-- A query is allowed where the party puts it, and costs one step. -/
private noncomputable def follow : FnT T (History T) := fun q f l =>
  ⨅ _ : ∃ k, remains u l = some (.ask q k), 1 + ⨆ (a) (_ : A q a), f a (l ++ [⟨q, a⟩])

private theorem good_follow : (follow A u).Good A := .of_apply fun q f g c le l => by
  simp only [follow, ENNReal.add_iInf]
  refine iInf_mono fun _ => le_trans (add_le_add_right (iSup₂_le fun a ha => ?_) _) (add_left_comm ..).le
  exact (le a ha _).trans (add_le_add_right (le_iSup₂ (f := fun a _ => g a (l ++ [⟨q, a⟩])) a ha) _)

variable {A u}

private theorem wp_follow_ask {x q} {κ : T.Answer q → Process T γ} {l g} {G : T.Answer q → ℝ≥0∞}
    (here : remains u l = some (.ask q κ)) (le : ∀ a, A q a → ∀ l', remains u l' = some (κ a) → g a l' ≤ G a) :
    (follow A u).price x q g l ≤ (Laws.on A).fn (fun _ => x + 1) q G := by
  refine (add_le_add_right (iInf_le _ ⟨κ, here⟩) x).trans ((add_assoc ..).ge.trans (add_le_add_right ?_ _))
  exact iSup₂_le fun a ha => (le a ha _ (remains_snoc here a)).trans
    ((zero_add _).ge.trans ((Laws.le_fn_on (p := 0) (f := G) ha).trans_eq (zero_add _)))

end

section
variable {S : Interface} {α γ : Type} {ans : AllowedAnswers S} {t : Alg S α} {w : Text S α} {u : Text S γ}

/-- A record is allowed where the party makes it. -/
@[instance_reducible] private noncomputable def tracking (u : Text S γ) : Marking (History (S ⊞ markSig) → ℝ≥0∞) where
  mark v f l := ⨅ _ : ∃ k, remains u l = some (.ask (S := S ⊞ markSig) (.inr v) k), f (l ++ [⟨.inr v, ()⟩])
  le _ _ _ _ le l := by
    simp only [Payoff.add_apply, ENNReal.add_iInf]
    exact iInf_mono fun _ => le _
  add_le _ _ _ l := by simp only [Payoff.add_apply, ENNReal.add_iInf, le_refl]

private theorem good_calls : Fn.Good (fun q => follow (ans.add ⊤) u (.inl q)) ans :=
  ⟨fun q => (good_follow (ans.add ⊤) u).le (Sum.inl q)⟩

/-- Along the party, the algorithm costs what its calls and rounds cost. -/
private theorem Alg.Unfolds.wp_follow (h : t.Unfolds ans w) {x} {κ : α → Text S γ} {l g} {G : α → ℝ≥0∞}
    (here : remains u l = some (w.bind κ)) (le : ∀ a, t.Out ans a → ∀ l', remains u l' = some (κ a) → g a l' ≤ G a) :
    @wp _ _ _ _ (tracking u) (Fn.price (fun q => follow (ans.add ⊤) u (.inl q)) x) x _ t g l ≤
      t.wp ((Laws.on ans).fn fun _ => x + 1) x G := by
  induction h generalizing l with
  | pure a => exact le a rfl l here
  | ask q => exact wp_follow_ask here le
  | note v => exact (iInf_le _ ⟨_, here⟩).trans (le () rfl _ (remains_snoc here ()))
  | bind _ _ ih ih' =>
    exact ih (here.trans (congrArg some (bind_assoc' ..))) fun a o l' next => ih' a o next fun b o' => le b ⟨a, o, o'⟩
  | loop _ ih =>
    rw [wp_round (good_calls.price x), wp_round (good_on ..)]
    exact add_le_add_right (ih here fun a o => le a (out_round.1 o)) x

variable [InterfaceCode S] {P : ℕ → BinaryTree → BinaryTree → Text S γ → Prop} {κ v l : BinaryTree} {M m n : ℕ}
  {h : History (S ⊞ markSig)}

variable (ans P κ M) in
/-- `P m v l w` says that from `(v, l)` the text `w` is played in `m` steps,
  if `κ` answers the calls and records cost at
most `M`. -/
structure Cryptography.Played : Prop where
  mono : ∀ {m n v l w}, P m v l w → m ≤ n → P n v l w
  step : ∀ {m v c l w}, c.Own → c.Quiet → P m (next v c l).1 (next v c l).2 w → P (m + 1) v (c ⫶ l) w
  call : ∀ {m q l f}, (∀ a, ans q a → P m (enc a) l (f a)) →
    P (m + 1) (InterfaceCode.q q) (κ ⫶ l) (.ask (S := S ⊞ markSig) (.inl q) f)
  note : ∀ {m x l f}, noteCost x ≤ M → P m nil l (f ()) →
    P (m + 1) (enc x.prefixCode) (noteC ⫶ l) (.ask (S := S ⊞ markSig) (.inr x) f)

variable (P u) in
/-- The rest of the party is played. -/
private def Finishes (m : ℕ) (v l : BinaryTree) (h : History (S ⊞ markSig)) : Prop :=
  ∃ w, remains u h = some w ∧ P m v l w

omit [InterfaceCode S] in
private theorem Finishes.next {q f a} (here : remains u h = some (.ask q f))
    (rest : Finishes u P m v l (h ++ [⟨q, a⟩])) :
    P m v l (f a) :=
  have ⟨_, next, played⟩ := rest
  Option.some.inj (next.symm.trans (remains_snoc here a)) ▸ played

variable (H : Played ans P κ M)
include H

private theorem finishes_of_lt {x : ℝ≥0∞} (le : min (n : ℝ≥0∞) (⨅ (m : ℕ) (_ : Finishes u P m v l h), (m : ℝ≥0∞)) ≤ x)
    (lt : x < m + 1) (far : m < n) : Finishes u P m v l h := by
  obtain lt | lt := min_lt_iff.1 (le.trans_lt lt)
  · norm_cast at lt; omega
  · simp only [iInf_lt_iff] at lt
    obtain ⟨j, ⟨w, here, e⟩, lt⟩ := lt
    exact ⟨w, here, H.mono e (by norm_cast at lt; omega)⟩

variable (u) in
/-- The number of steps in which the rest of the party is played, if it is at most `n`. -/
private noncomputable def playing : Tape.World (History (S ⊞ markSig)) where
  T n v l _ h := min n (⨅ (m : ℕ) (_ : Finishes u P m v l h), m)
  τ := 1
  most := M
  marking := tracking u
  zero := by simp
  mono _ _ _ _ _ := min_le_min_right _ (by simp)
  step n v c l _ h hc plain _ := by
    rw [add_min, Nat.cast_add_one, add_comm 1]
    simp only [ENNReal.add_iInf]
    exact min_le_min_left _ (le_iInf₂ fun m ⟨w, here, e⟩ => iInf₂_le_of_le (m + 1) ⟨w, here, H.step hc plain e⟩
      (by simp [add_comm]))
  note n x l _ h _ short := by
    refine le_trans ?_ (add_le_add_left (show (1 : ℝ≥0∞) ≤ _ by norm_cast; unfold noteCost; omega) _)
    change _ ≤ 1 + ⨅ _, _
    rw [ENNReal.add_iInf]
    refine le_iInf fun ⟨f, here⟩ => ?_
    rw [add_min, Nat.cast_add_one, add_comm 1]
    simp only [ENNReal.add_iInf]
    exact min_le_min_left _ (le_iInf₂ fun m rest => iInf₂_le_of_le (m + 1)
      ⟨_, here, H.note (mod_cast short) (rest.next here)⟩ (by simp [add_comm]))

private theorem answers_playing {space : Space} :
    (playing u H).Answers κ (fun q => follow (ans.add ⊤) u (.inl q)) 0 := by
  intro q n l σ h _
  refine le_iInf fun ⟨f, here⟩ => ?_
  generalize e : ⨆ (a) (_ : ans.add ⊤ (.inl q) a), (playing u H).T n (enc a) l σ (h ++ [⟨.inl q, a⟩]) = x
  obtain far | near := le_or_gt (n : ℝ≥0∞) x
  · exact (min_le_left ..).trans (le_add_left far)
  lift x to NNReal using near.ne_top
  have floor : (⌊x⌋₊ : ℝ≥0∞) ≤ x := by exact_mod_cast Nat.floor_le x.2
  refine (min_le_right ..).trans (iInf₂_le_of_le (⌊x⌋₊ + 1) ⟨_, here, H.call fun a ha => Finishes.next here ?_⟩
    (by simpa [add_comm] using add_le_add_right floor 1))
  exact finishes_of_lt H ((le_iSup₂_of_le a ha le_rfl).trans_eq e) (by exact_mod_cast Nat.lt_floor_add_one x)
    (by exact_mod_cast floor.trans_lt near)

/-- The program of an algorithm plays the party to which the algorithm unfolds. -/
theorem Alg.Unfolds.played [Enc γ] {space : Space} {t : Alg S γ} (h : t.Unfolds ans u) {c x k : BinaryTree}
    {K L Z E : ℕ} (sim : SimY ans c x t K L Z) (events : t.events (.on ans) ≤ E) (room : 16 * Z ≤ M)
    (halt : ∀ a, P 0 (enc a) k (.ret a)) : P (K + (L + 1) * E) (κ ⫶ x) (c ⫶ k) u := by
  let W := playing u H
  have run := sim.run (W := W) good_calls le_rfl (answers_playing H) (K + (L + 1) * E + 1) k .nil []
    ⟨le_top, Nat.cast_le.2 room, fun _ => rfl⟩
  have halted a l (here : remains u l = some (.ret a)) : W.T (K + (L + 1) * E + 1) (enc a) k .nil l ≤ 0 :=
    (min_le_right ..).trans (iInf₂_le_of_le 0 ⟨_, here, halt a⟩ (by simp))
  have cost := h.wp_follow (x := L * 1) (κ := .ret) (l := []) (G := 0) (by rw [bind_ret, remains]) fun a _ => halted a
  have count : t.wp ((Laws.on ans).fn fun _ => L * 1 + 1) (L * 1) 0 ≤ (L + 1) * E :=
    (wp_le_mul_events (by simp) (by simp)).trans (mul_le_mul_right events _)
  obtain ⟨_, whole, played⟩ := finishes_of_lt H (run.trans (add_le_add_right (cost.trans count) _))
    (by simp [W, playing, ENNReal.lt_add_right, ENNReal.mul_ne_top]) (Nat.lt_succ_self _)
  exact Option.some.inj ((remains.eq_1 _).symm.trans whole) ▸ played

end

namespace Cryptography

/-! ## The calls of the text of a party go to the host -/

/-- A call for one coin asks the host for a bit; a query is passed on. -/
@[expose] def toHost : BinaryTree := comp (pair fst id)
  (cond (comp (quote (nil ⫶ nil)) (comp circ (pair (pair (quote nil) id) (quote nil)))) circ)

theorem played_asking {S : Interface} [InterfaceCode S] {α : Type} [Enc α] (ans : AllowedAnswers S) (k M) :
    Played ans.coins (fun m v l w => ∀ t : Process S α, t.asking = w → Plays ans k (m * 30) v l t) toHost M where
  mono h le t e := (h t e).mono (by gcongr)
  step hc plain h t e := ((h t e).pre (.step hc plain (.refl (n := 0)))).mono (by omega)
  call {m q l f} h t e := by
    induction t using coin_induction with
    | ret => cases e
    | ask q k =>
      cases e
      exact (Plays.ask (S := S) (Eval.branch .fst).loose fun a ha => h a ha _ rfl).mono (by omega)
    | coin f =>
      cases (asking_coin f).symm.trans e
      refine (Plays.coin ((Eval.branch .fst).trans ((Eval.quote.andThen ..).trans (.tag (.refl (n := 0))))).loose
        fun b => (h (fun _ => b) trivial _ rfl).pre ((Eval.quote.pair .id).pair .quote l)).mono (by omega)
    | other _ _ o => cases (asking_other _ o).symm.trans e
  note _ _ _ e := (not_noted_asking (A := ⊤) (by rw [e]; exact .inl rfl)).elim

end Cryptography

end QL
