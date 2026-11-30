/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Model.Crypto
public import PaperDetails.Common.Text

/-! TRUSTED; no machine here. Beyond `PaperDetails/Common/Text`: the records of a text. -/

public section

namespace QL.Cryptography

namespace Process

variable {S S' : Interface} {α σ : Type}

/-- The queries of the text are answered by the texts `h`, which pass on a state; the records of both are kept. -/
@[expose] def served (h : ∀ q, σ → Text S' (S.Answer q × σ)) (t : Text S α) : σ → Text S' (α × σ) :=
  t.simulate (S := S ⊞ markSig) fun
    | .inl q => h q
    | .inr v => fun s => ask (S := S' ⊞ markSig) (.inr v) fun u => ret (u, s)

/-- In `do` notation, a text without queries is run inside a text. -/
instance : MonadLift (Text silent) (Text S) := ⟨inside⟩

/-- The joint law of the records, the first one first, and of the output: that of `recorded` (`traced_eq_call`). -/
@[expose] noncomputable def traced : Text silent α → PMF (List BinaryTree × α)
  | ret a => .pure ([], a)
  | ask (.inr v) k => (traced (k ())).map fun p => (v :: p.1, p.2)
  | draw μ k => μ.bind fun b => traced (k b)

/-- The party that returns the records, the first one first, with the output. -/
@[expose] def recorded : Text S α → Process S (List BinaryTree × α)
  | ret a => ret ([], a)
  | ask (.inl q) k => ask q fun a => recorded (k a)
  | ask (.inr v) k => (recorded (k ())).bind fun p => ret (v :: p.1, p.2)
  | draw μ k => draw μ fun b => recorded (k b)

open Classical in
/-- For a text that draws nothing (`Certain`) and exchanges `l` of its own, the EARLIEST first: all it records from the
start while `l` is played again, and the query or output that follows. At a draw an arbitrary possible value is taken;
at an exchange that is not its own it stops. -/
@[expose] noncomputable def upTo : Text S α → History S → List BinaryTree × (S.Query ⊕ α)
  | ret a, _ => ([], .inr a)
  | ask (.inl q) _, [] => ([], .inl q)
  | ask (.inl q) k, e :: l => if h : e.1 = q then upTo (k (h ▸ e.2)) l else ([], .inl q)
  | ask (.inr v) k, l => (v :: (upTo (k ()) l).1, (upTo (k ()) l).2)
  | draw μ k, l => upTo (k μ.support_nonempty.some) l

/-- With a tape `r` of `m` fair bits in the place of its draws, `t` is `u r`, within `ε` and as long as the answers lie
in `ans`. -/
@[expose] def Taped (ans : AllowedAnswers S) (ε : ℝ) (t : Text S α) (m : ℕ) (u : List Bool → Text S α) : Prop :=
  (∀ r, (u r).Certain) ∧ Near (ans.add ⊤) ε (draw (coins m) u) t

end Process

end QL.Cryptography
