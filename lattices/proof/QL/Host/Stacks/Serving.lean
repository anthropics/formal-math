/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Stacks.Ready
public import QL.Host.Stacks.Serve
public import QL.Text.Alg.Cost.Unpaid

/-! # The rounds of the machine with stacks answer the calls of a guest -/

public section

open scoped ENNReal

namespace QL.Tape

open QL.BinaryTree Crypto Asm Asm.Code
open Prog (Store)

variable {Ω Ξ Ω' κ ω ω' : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Empty} {x : Wiring Ω Ω' κ}

variable (x Θ') in
/-- The registers give the widths of the names of the guest; the calls that are answered have at most `L` words. -/
structure Wiring.Fitted (L : ℕ) : Prop where
  widths : ∀ C : Store, C.aregs 10 = 64 → C.aregs 11 = 0 → x.sig C = Θ'
  block : ∀ o a, x.names o = .inr a → Θ'.inW o ≤ 64 * L ∧ Θ'.outW o ≤ 64 * L

variable [Fintype Ω'] [DecidableEq Ω'] {R : κ → BinaryTree} {xc : κ → Ext Ω Ξ} {rc : Code Ω Ξ} {a₀ a₁ : κ}
  {G : Prog Ω' Empty} {V : FnT (effSig Θ) ω} {E : FnT (callSig Θ') ω'}
  {O : κ → FnT outerSig ω} {τ τ' y B : ℝ≥0∞} {μ : ω} {Sx N m : ℕ} {S : ω' → St → ω → Prop} {φ : ω' → ℝ≥0∞}
  {F : List Bool → ω → ℝ≥0∞}

section
variable {d : Dims} {ρ cap : κ → ℕ} {r : ℕ} {X : List Word → ω' → ℝ≥0∞}

private theorem result_eq {D : Store} {o : List Bool} {W : ℕ} (zero : D.aregs 0 = 0) (lies : Lies D.mem 0 (pack o))
    (len : W ≤ o.length) : D.result W = Common.word W o := BitVec.eq_of_getLsbD_eq fun i hi => by
  rw [Store.result, getLsbD_readBits _ _ _ _ hi, zero, lies.shows i (by omega), getLsbD_word]
  simp [hi]

private theorem write_eq (D : Store) {a L : ℕ} {q : List Word} (le : q.length ≤ L) :
    ∃ ws, ws.length = L ∧ q <+: ws ∧ D.write a q = D.write a ws := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨q ++ readWords D.mem (a + q.length) k, by simp, List.prefix_append ..,
      congrArg (fun mem => { D with mem }) ?_⟩
  rw [← writeAt_append]
  ext1 i
  simp only [writeAt_apply, readWords]
  grind

/-- The program that answers the calls of the guest `G`, which need not halt. `S` ties the state of `E` to the stacks
and to the state of `V`. The rounds do what `E` says of a call, as do the names that are handed on; the difference of
the prices `τ ≤ τ'` of a step and the savings `φ` pay for them. The result of the guest is worth `X`. -/
theorem goes_servingProgram (fit : d.Suits Sx) (hx : ∀ a, Serves (xc a) rc V τ (O a) Sx d.E N) (hV : V.Good ⊤)
    (hE : E.Good ⊤) (large : 5000 ≤ r) (hN : r * (1 + d.Y) + 30 * N ≤ d.N) (hr : Tame 20 rc)
    (hρ : ∀ a, roundCost d.w (R a) (cap a) + 2 * 99 ≤ ρ a) (wide : 2 * d.L ≤ d.Y)
    (reads : Lies (Prog.memOf d.whole) 0 d.input) (high : 64 * d.input.length + d.told + m + 3 ≤ d.Y)
    (fitted : x.Fitted Θ' d.L) (le : τ + y ≤ τ') (handed : x.HandsOn V τ τ' E φ S)
    (first : ∀ n, τ * ρ a₀ * (1 + 64 * d.input.length + d.told + m : ℕ) +
      rounds (O a₀) (τ * ρ a₀) d.w (cap a₀) ⊤ (fun p μ => ⨅ (_ : p.1.length = 64 * d.L) (ν)
      (_ : S ν p.2 μ) (B) (_ : Goes (byCalls E) τ' (fun D => X (readWords D.mem (D.aregs 0) d.L)) ⊤ 0 G
        (Store.start [d.L] (pack p.1)).forget ν B), φ ν + B) n (extC ⫶ nil) (R a₀ ⫶ nil)
      ((firstSt d.input d.told).put 0 (.replicate m (some false) ++ [none])) μ ≤ B)
    (serve : ∀ o a q ws ν σ μ Y n, x.names o = .inr a → ws.length = d.L → toWords q <+: ws → S ν σ μ →
      τ * ρ a * (d.L + 1 : ℕ) +
      rounds (O a) (τ * ρ a) d.w (cap a) ⊤ (fun p μ => ⨅ (_ : p.1.length = 64 * d.L) (ν') (_ : S ν' p.2 μ),
        φ ν' + Y (Common.word _ p.1) ν') n (extC ⫶ nil) (R a ⫶ nil) (σ.arrived ws) μ ≤ φ ν + (y + E ⟨o, q⟩ Y ν))
    (last : ∀ ws ν σ μ n, ws.length = d.L → S ν σ μ → τ * ρ a₁ * (d.L + 1 : ℕ) +
      rounds (O a₁) (τ * ρ a₁) d.w (cap a₁) ⊤ (F ·.1) n (extC ⫶ nil) (R a₁ ⫶ nil) (σ.arrived ws) μ ≤ φ ν + X ws ν) :
    Goes V τ (shownBy F) ⊤ 0 (servingProgram d.w m R xc rc a₀ a₁ x G) d.first μ
      (τ * (Prog.entryCost Θ'.inW Θ'.outW 0 d.L d.L 0 d.L + 1 : ℕ) + B) := by
  have ten := d.ten_le
  have input := fit.input
  have plenty : 5000 * (1 + d.Y) ≤ d.N := le_trans (by gcongr) (le_of_add_le_left hN)
  have dear a : 5000 * d.unit ≤ ρ a :=
    (Nat.mul_le_mul_right _ (by decide)).trans (le_roundCost.trans (le_of_add_le_left (hρ a)))
  have many (y) {k} (hk : k ≤ 99 * (d.L + 1)) : k ≤ (d.tall r y).N * (d.tall r y).unit :=
    le_trans (by omega) (Nat.mul_le_mul (le_add_right plenty) ten)
  have room : d.Roomy r ⊤ ⊤ := fun _ _ => le_top
  rw [← add_top (d.Y : ℕ∞)] at first serve last
  have paid a {x} : τ * ((410 * d.L + 480) * d.unit : ℕ) + x ≤ τ * ρ a * (d.L + 1 : ℕ) + x := by
    rw [mul_assoc, ← Nat.cast_mul]
    exact add_le_add_left (mul_le_mul_right (Nat.cast_le.2 (le_trans (by nlinarith)
      (Nat.mul_le_mul_right _ (dear a)))) τ) _
  have once {o} : y ≤ y * Θ'.callSteps (.inl o) := le_mul_of_one_le_right' (Nat.one_le_cast.2 (Nat.le_add_left ..))
  have fits {W} (le : W ≤ 64 * d.L) (q : BitVec W) : (toWords q).length ≤ d.L := by
    rw [length_toWords, words_eq]; omega
  obtain ⟨B', first, paying⟩ := exists_between first (c := τ * (65 : ℕ))
    (e := τ * ((501 * (1 + 64 * d.input.length + d.told) + (m + 3)) * d.unit : ℕ)) (by
      rw [← mul_add, ← Nat.cast_add, mul_assoc τ, ← Nat.cast_mul]
      refine mul_le_mul_right (Nat.cast_le.2 (le_trans ?_ (Nat.mul_le_mul_right _ (dear a₀)))) τ
      nlinarith [Nat.zero_le (d.unit * d.input.length), Nat.zero_le (d.unit * d.told), Nat.zero_le (d.unit * m)])
  have fit₀ : Dims.Suits { d with L := d.told } Sx := { fit with input := by dsimp only; omega }
  unfold servingProgram
  refine (Dims.goes_assemble hV (tame_servingC (fun a => (hx a).tame) hr) (by omega) room (value_phase
    (d := { d with L := d.told }) fit₀ (hx a₀) hV large hN (hρ a₀) room le_top
    (tame_startC.seq (tame_idle _)) zero_le (by dsimp only; omega)
    (fun y _ => by exact Dims.run_told (fit₀.tall r y) rfl reads (le_add_right high))
    (fun y' o σ s C μ low rep halted => ?_)
    fun n => (add_le_add_right (rounds_add (hx _).good n) _).trans ((add_left_comm ..).trans_le
      (add_le_add_right (first n) _))) fun _ _ => le_rfl).mono ((add_left_comm ..).trans_le (add_le_add_right paying _))
  simp only [ENNReal.add_iInf]
  refine .of_iInf fun len => .of_iInf₂ fun ν tied => .of_iInf₂ fun B guest => ?_
  have words : (pack o).length = d.L := by rw [length_pack, len]; omega
  refine .seq_least (Dims.climb low fun y le low => (Zone.Exec.value (k := 99 * (d.L + 1))
    (y := fun μ' => ⨅ _ : μ' = μ, τ * (Prog.entryCost Θ'.inW Θ'.outW 0 d.L d.L 0 d.L + 1 : ℕ) + (φ ν + B))
    (.seq (k₁ := 32 * d.L + 15) ((Dims.run_parkC (d := d.tall r y) (rep.taller le) halted len).mono
      (fun _ D parked => parked.1.run_widthC.mono (fun _ D ⟨parked, ten⟩ μ' => le_iInf ?_)
        (by omega)) le_rfl)) hV Dims.admits (tame_parkC.seq tame_widthC) (many _ le_rfl)).le
    (by rw [iInf_pos rfl, words]))
  rintro rfl
  obtain ⟨reads, lies, -⟩ := parked.reads
  let tie ν D μ := ∃ y : ℕ, y ≤ (⊤ : ℕ∞) ∧ ∃ o σ, (d.tall r y).Parked o σ D ∧ S ν σ μ
  replace handed := handed.of_represents (S' := tie) hV fun _ _ _ ⟨y, low, o, σ, parked, tied⟩ =>
    ⟨σ, tied, fun _ _ tied => ⟨y, low, o, σ, parked, tied⟩⟩
  refine Value.least_le (.seq_least (.le (Value.host (Z' := d.growing r ⊤ _ ⊤) (ℓ := d.L) (n := d.L) (lv := d.L)
    (space := ⊤) (B := τ + B) (X := fun D => X (readWords D.mem (D.aregs 0) d.L)) hV
    ⟨reads, fitted.widths D ten reads.base⟩ rfl le_top (fun _ => id) (fun o _ own D q holds => ?_)
    (fun D ws len holds => Dims.growing_write room holds (by omega)) (le_of_add_le_left ‹τ + _ ≤ τ'›)
    ⟨y, low, o, σ, parked, tied⟩ ?_ (fun o o₀ own => handed o o₀ (Wiring.of_same own))
    (Goes.of_le (good_byCalls hE) (x := τ) ?_ (fun _ _ => le_rfl) le_rfl) ?_) ?_))
  · obtain ⟨a, answered, -⟩ := Wiring.of_code own
    exact Dims.growing_write room holds (by have := fits (fitted.block o a answered).1 q; omega)
  · intro o' code own q ν D μ Y ⟨y, low, o, σ, parked, tied⟩
    obtain ⟨a, answered, rfl⟩ := Wiring.of_code own
    obtain ⟨inW, outW⟩ := fitted.block o' a answered
    obtain ⟨ws, whole, asked, same⟩ := write_eq D (a := d.L + d.L) (fits inW q)
    rw [Nat.zero_add, same]
    refine ⟨_, value_phase fit (hx a) hV large hN (hρ a) room le_top
      (Tame.seq tame_short (tame_idle _)) low (by omega) (fun y' le => (parked.taller le).run_asked whole)
      (fun y out σ s C μ low rep halted => ?_)
      fun n => (paid a).trans (serve o' a q ws ν σ μ Y n answered whole asked tied), ?_⟩
    swap
    · grw [← ‹τ + _ ≤ τ'›, add_left_comm, add_mul, add_assoc, ← once]
    simp only [ENNReal.add_iInf]
    refine .of_iInf fun len => .of_iInf₂ fun ν' tied => Dims.climb low fun y le low => ?_
    refine (Zone.Exec.value (y := fun μ' => ⨅ _ : μ' = μ, τ + (φ ν' + Y (Common.word _ out) ν'))
      ((Dims.run_parkC (d := d.tall r y) (rep.taller le) halted len).mono
        (fun _ D ⟨parked, zero⟩ μ' => le_iInf ?_) le_rfl) hV Dims.admits tame_parkC
      (many _ (by dsimp only; omega))).le ?_
    · rintro rfl
      rw [result_eq zero parked.reads.2.1 (outW.trans_eq len.symm)]
      exact (iInf_le _ ν').trans (iInf_le (fun _ : tie ν' D μ' => _) ⟨y, low, out, σ, parked, tied⟩)
    · rw [iInf_pos rfl, ← add_assoc, ← mul_add_one, ← Nat.cast_add_one, length_pack, len,
        show (64 * d.L + 63) / 64 = d.L by omega]
      exact add_le_add_left (mul_le_mul_right (Nat.cast_le.2 (by dsimp only; omega)) τ) _
  · rwa [Store.guest, ← words, lies, words]
  · intro ν D μ G ⟨y, low, o, σ, parked, tied⟩
    rw [Nat.zero_add]
    exact Value.least_le (value_phase fit (hx a₁) hV large hN (hρ a₁) room le_top
      (Tame.seq tame_short (tame_idle _)) low (by omega)
      (fun y' le => (parked.taller le).run_ended (length_readWords ..))
      (fun _ _ _ _ _ _ low rep halted => value_finishC hV large hN (by decide) low rep halted)
      fun n => (paid a₁).trans (last _ ν σ μ n (length_readWords ..) tied))
  · exact le_of_eq (by push_cast; ring)

end

/-! ## Texts on the stacks -/

section
open Alg
variable {τ : ℝ≥0∞}

theorem Spends.of_le [Marking (ω → ℝ≥0∞)] {O : FnT outerSig ω} {G β : Type} {x y c B ans} {t : Alg (rawSig G) β}
    {f f' μ} (h : Spends O x y ans t f μ B) (le : ∀ b μ, f' b μ ≤ c + f b μ) : Spends O x y ans t f' μ (c + B) :=
  have ⟨E, good, called, cost⟩ := h
  ⟨E, good, called, (wp_le_apply (good.price y) le_rfl (fun _ _ _ _ => le_rfl) (fun b _ => le b) μ).trans
    (add_le_add_right cost c)⟩

theorem Spends.mono [Marking (ω → ℝ≥0∞)] {O : FnT outerSig ω} {G β : Type} {x y B B' ans} {t : Alg (rawSig G) β} {f μ}
    (h : Spends O x y ans t f μ B) (le : B ≤ B') : Spends O x y ans t f μ B' :=
  have ⟨E, good, called, cost⟩ := h
  ⟨E, good, called, cost.trans le⟩

theorem Spends.charge [Marking (ω → ℝ≥0∞)] {O : FnT outerSig ω} (hO : O.Good ⊤) {β : Type} {x y n} {b : β} {f μ} :
    Spends O x y (rawAns (G := Unit) ⊤) (charge n b) f μ ((n + 1) * y + f b μ) :=
  ⟨_, good_calledIf (P := ⊤) hO, le_calledIf hO, (wp_charge_apply ..).le⟩

/-- A small machine with its sizes: cells, rounds for an event, steps for a round. -/
structure Kit : Type where
  c : BinaryTree
  (cap k ρ : ℕ)

/-- The machine runs the code `R`; `z` steps pay for an event. -/
structure Kit.Fits (κ : Kit) (R : BinaryTree) (w z : ℕ) : Prop where
  code : κ.c = R
  rate : roundCost w R (16 * κ.cap) + 2 * 99 ≤ κ.ρ
  pos : 1 ≤ κ.k
  event : 500 * (κ.k * κ.ρ) + bodyConst w R ≤ z

/-- The machine carries out the text `t` on the stacks `σ`. -/
abbrev Kit.Carries (κ : Kit) (w : ℕ) (σ : St) {G : Type} (ans : AllowedAnswers (rawSig G))
    (t : Alg (rawSig G) (Hid (List Bool × St))) : Prop := Tape.Carries κ.c w κ.cap κ.k σ ans t

theorem exists_kit {ι ι' : Type} {sz : ι → ℕ} {π : ι' → ι} {σ : ι' → St} {G : ι' → Type} {ans}
    {t : ∀ j, Alg (rawSig (G j)) (Hid (List Bool × St))}
    (h : InFrame (bare fun j => sz (π j)) (fun _ => []) (fun _ => ⊤) σ ans (fun _ b => b.val.leaves) t) :
    ∃ᵈ w₀ : ℕ, ∀ w, 2 + w₀ ≤ w → ∃ᵈ R : BinaryTree, ∃ Z, PBd (bare sz) Z ∧ ∀ i z, Z i ≤ z →
      ∃ κ : Kit, κ.Fits R w z ∧ ∀ j, π j = i → κ.Carries w (σ j) (ans j) (t j) := by
  obtain ⟨c, w₀, _, each, run⟩ := h.exists_carries
  obtain ⟨m, hm, le⟩ := each.of_fiber (Γ := bare sz) π .sz fun _ => le_rfl
  refine ⟨w₀, fun w wide => ?_⟩
  let cap i := 2 * c.size + 40 + 16 * (m i + 1)
  have hk : PBd (bare sz) fun i => m i + 1 := hm.add (.const 1)
  have hcap : PBd (bare sz) cap := by poly [cap]
  let ρ i := roundCost w c (16 * cap i) + 2 * 99
  exact ⟨c, _, ((PBd.const 500).mul (hk.mul ((((PBd.const 16).mul hcap).roundCost w c).add (.const (2 * 99))))).add
    (.const (bodyConst w c)), fun i z within => ⟨⟨c, cap i, m i + 1, ρ i⟩, ⟨rfl, le_rfl, (m i).succ_pos, within⟩,
      fun j here => run j _ _ _ wide (here ▸ (le j).trans (Nat.le_succ _)) le_rfl⟩⟩

/-- The layout of the memory, if an event takes at most `z` steps. -/
abbrev Kit.dims (w z L m : ℕ) (l : List Word) (S N : ℕ) : Dims :=
  let Y := z + 64 * l.length + m + 2 * L + 70
  ⟨w, Y, z * (1 + Y) + 30 * N, S, L, l, ⊤, 0, l⟩

variable {w z : ℕ} {κ : Kit} {R : BinaryTree}

theorem Kit.Fits.large (h : κ.Fits R w z) : 5000 ≤ z := by
  have := le_roundCost.trans (le_of_add_le_left h.rate)
  nlinarith [h.event, h.pos]

theorem Kit.Fits.dear (h : κ.Fits R w z) : roundCost w R (16 * κ.cap) + 20 ≤ κ.ρ := le_trans (by omega) h.rate

theorem Kit.suits {L m l S N} : (dims w z L m l S N).Suits S := ⟨by dsimp only; omega, by dsimp only; omega, le_rfl⟩

theorem Kit.Fits.paid (h : κ.Fits R w z) (τ : ℝ≥0∞) :
    τ * κ.ρ ≤ κ.k * (τ * κ.ρ) ∧ (500 : ℕ) * (κ.k * (τ * κ.ρ)) ≤ z * τ := by
  refine ⟨le_mul_of_one_le_left' (Nat.one_le_cast.2 h.pos), ?_⟩
  rw [mul_left_comm (κ.k : ℝ≥0∞), mul_left_comm, mul_comm τ, ← Nat.cast_mul, ← Nat.cast_mul]
  exact mul_le_mul_left (Nat.cast_le.2 (le_of_add_le_left h.event)) τ

theorem Kit.Fits.rate_le (h : κ.Fits R w z) : 1 ≤ κ.ρ ∧ κ.ρ ≤ z :=
  ⟨le_trans (by omega) h.rate, by nlinarith [h.event, h.pos]⟩

/-- The least value of a text that the machine carries out. -/
@[expose] noncomputable def Kit.worth [Marking (ω → ℝ≥0∞)] (κ : Kit) (w z : ℕ) (O : FnT outerSig ω) (τ : ℝ≥0∞) (σ : St)
    (f : Hid (List Bool × St) → ω → ℝ≥0∞) (μ : ω) : ℝ≥0∞ :=
  ⨅ (B) (_ : ∃ (G : Type) (ans : AllowedAnswers (rawSig G)), ∃ t, κ.Carries w σ ans t ∧
    Spends O (τ * κ.ρ) (z * τ) ans t f μ B), B

theorem Kit.worth_le [Marking (ω → ℝ≥0∞)] {O : FnT outerSig ω} {σ f μ B} {G : Type} {ans} {t : Alg (rawSig G) _}
    (carries : κ.Carries w σ ans t) (spends : Spends O (τ * κ.ρ) (z * τ) ans t f μ B) :
    κ.worth w z O τ σ f μ ≤ B := iInf₂_le B ⟨_, _, _, carries, spends⟩

theorem Kit.worth_le_add [Marking (ω → ℝ≥0∞)] {O : FnT outerSig ω} {σ f f' μ c} (le : ∀ b μ, f' b μ ≤ c + f b μ) :
    κ.worth w z O τ σ f' μ ≤ c + κ.worth w z O τ σ f μ := by
  simp only [worth, ENNReal.add_iInf]
  exact le_iInf₂ fun B ⟨_, _, _, carries, spends⟩ => worth_le carries (spends.of_le le)

/-- The stacks at the start: the number `m` lies above the input. -/
@[expose] def started (m : ℕ) (input : List Word) : St :=
  tab [[], .replicate m (some false) ++ none :: (laid (unpack input) ++ [none, none])]

/-- What an answer of `L` words and the stacks after it are worth. -/
@[expose] noncomputable def replied (L : ℕ) (S : ω' → St → ω → Prop) (φ : ω' → ℝ≥0∞) (Y : List Bool → ω' → ℝ≥0∞)
    (b : Hid (List Bool × St)) (μ : ω) : ℝ≥0∞ := ⨅ _ : b.val.1.length = 64 * L, tiedBy S φ (Y b.val.1) b.val.2 μ

end

/-- The host whose rounds carry out texts. An event takes `z a` steps on the occasion `a`; input and result of the guest
and the calls that are answered have `L` words. -/
theorem goes_served [mark : Marking (ω → ℝ≥0∞)] {w L : ℕ} {k : κ → Kit} {z : κ → ℕ} {input : List Word}
    {X : List Bool → ω' → ℝ≥0∞} (fits : ∀ a, (k a).Fits (R a) w (z a)) (hV : V.Good ⊤) (hE : E.Good ⊤)
    (hr : Tame 20 rc) (hx : ∀ a, Serves (xc a) rc V τ (O a) Sx ⊤ N ∧ Marks (O a)) (fitted : x.Fitted Θ' L)
    (le : τ + y ≤ τ') (handed : x.HandsOn V τ τ' E φ S)
    (first : (k a₀).worth w (z a₀) (O a₀) τ (started m input) (replied L S φ fun q ν => ⨅ (B) (_ : Goes (byCalls E) τ'
      (fun D => X (unpack (readWords D.mem (D.aregs 0) L))) ⊤ 0 G (Store.start [L] (pack q)).forget ν B), B) μ ≤ B)
    (serve : ∀ o a q ws ν σ μ Y, x.names o = .inr a → ws.length = L → toWords q <+: ws → S ν σ μ →
      z a * τ * (65 * L + 3 : ℕ) + (k a).worth w (z a) (O a) τ (σ.put 1 (laid (unpack ws) ++ [none]))
        (replied L S φ fun l => Y (Common.word _ l)) μ ≤ φ ν + (y + E ⟨o, q⟩ Y ν))
    (last : ∀ ws ν σ μ, ws.length = L → S ν σ μ → z a₁ * τ * (L + 3 : ℕ) + (k a₁).worth w (z a₁) (O a₁) τ
      (σ.put 1 (laid (unpack ws) ++ [none])) (fun b μ => z a₁ * τ * b.val.1.length + F b.val.1 μ) μ ≤
        φ ν + X (unpack ws) ν) :
    Goes V τ (shownBy F) ⊤ 0 (servingProgram w m R xc rc a₀ a₁ x G) (.start [input.length] input) μ
      (τ * (Prog.entryCost Θ'.inW Θ'.outW 0 L L 0 L + 1 : ℕ) +
        (z a₀ * τ * (64 * (input.length + L) + m + 3 : ℕ) + B)) := by
  have paid a : (k a).k * (τ * (k a).ρ) ≤ z a * τ :=
    (le_mul_of_one_le_left' (Nat.one_le_cast.2 (by decide))).trans ((fits a).paid τ).2
  have cheap a : τ * (k a).ρ ≤ z a * τ := ((fits a).paid τ).1.trans (paid a)
  obtain rfl : (fun a => (k a).c) = R := funext fun a => (fits a).code
  -- The start of the rounds on an occasion takes `j` rounds, their output `i` events.
  have attend {a σ f μ F'} {i j m : ℕ} (sum : j + i + 1 = m)
      (le : ∀ b μ, z a * τ * (1 + b.val.1.length : ℕ) + F' (b.val.1, b.val.2.placed) μ ≤ z a * τ * i + f b μ) (n) :
      τ * (k a).ρ * j + rounds (O a) (τ * (k a).ρ) w (16 * (k a).cap) ⊤ F' n (extC ⫶ nil) ((k a).c ⫶ nil) σ.placed μ ≤
        z a * τ * m + (k a).worth w (z a) (O a) τ σ f μ := by
    subst sum
    simp only [Kit.worth, ENNReal.add_iInf]
    refine le_iInf₂ fun B ⟨_, _, _, carries, spends⟩ => ?_
    grw [carries _ mark _ _ _ _ _ _ (hx a).1.good (hx a).2 (paid a) (spends.of_le le) n, cheap]
    exact le_of_eq (by push_cast; ring)
  have back {Y : List Bool → _} {b μ a} : z a * τ * (1 + b.val.1.length : ℕ) + ⨅ _ : b.val.1.length = 64 * L,
      tiedBy (fun ν σ' μ => ∃ σ, S ν σ μ ∧ σ' = σ.placed) φ (Y b.val.1) b.val.2.placed μ ≤
        z a * τ * (64 * L + 1 : ℕ) + replied L S φ Y b μ := by
    simp only [replied, ENNReal.add_iInf (f := fun _ : b.val.1.length = 64 * L => _)]
    exact iInf_mono fun len => add_le_add (by rw [len, add_comm]) (iInf_mono fun _ => iInf_mono' fun tied =>
      ⟨⟨_, tied, rfl⟩, le_rfl⟩)
  rw [← Store.start_append_zero]
  refine goes_servingProgram (d := Kit.dims w (z a₀) L m input Sx N) (X := fun ws => X (unpack ws)) Kit.suits
    (fun a => (hx a).1) hV hE (fits a₀).large le_rfl hr (fun a => (fits a).rate) (by dsimp only; omega) (lies_memOf _)
    (by dsimp only; omega) fitted le (handed.of_represents (S' := fun ν σ' μ => ∃ σ, S ν σ μ ∧ σ' = σ.placed) hV
      fun _ _ _ ⟨σ, tied, e⟩ => ⟨σ, tied, fun _ _ tied => ⟨σ, tied, e⟩⟩) (fun n => ?_) ?_ ?_
  · rw [show (firstSt input 0).put 0 _ = (started m input).placed by rw [started, placed_tab, firstSt]; simp]
    refine (attend (by dsimp only; omega) (fun b μ => le_trans (le_of_eq ?_) back) n).trans (add_le_add_right first _)
    simp only [tiedBy, ENNReal.add_iInf]
  · rintro o a q ws ν _ μ Y n named len asked ⟨σ, tied, rfl⟩
    rw [St.arrived, ← St.placed_put]
    exact (attend (by dsimp only; omega) (fun _ _ => back (Y := fun l => Y (Common.word _ l))) n).trans
      (serve o a q ws ν σ μ Y named len asked tied)
  · rintro ws ν _ μ n len ⟨σ, tied, rfl⟩
    rw [St.arrived, ← St.placed_put]
    exact (attend (i := 1) rfl (fun _ _ => le_of_eq (by push_cast; ring)) n).trans (last ws ν σ μ len tied)

end QL.Tape
