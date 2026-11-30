/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Staged.Long.CStg
import QL.Num.ZMod.Basic
import QL.Quantum.Staged.Long.Spell
import QL.Quantum.Stream.Rules.Box
import QL.Comb.Fun
import QL.Quantum.Stream.Rules.Moves
public import QL.Quantum.Staged.LongRules.Basic
import QL.Quantum.Stages.Rules.Mat
public import QL.Quantum.Stages.Cut
public import QLStatement.Base.Tie.Circuit.Purified

/-! # The unitary circuit that belongs to a long staged circuit with measurements (P01 Definition A.8) -/

public section

namespace QL

open Crypto Matrix QL.BinaryTree
open scoped Kronecker

variable [Extra]

/-! ## The register is loaded into a box -/

/-- The first `g` cells lie on the trash, the next `e` on the work tape. -/
private def spreadLay (g e n b : ℕ) : Lay (Fin n → Bits b) :=
  ⟨e, g, fun z k => (Lay.raw n b).trash z (g + k), (Lay.raw n b).trash⟩

private instance {g e b : ℕ} : (spreadLay g e (g + e) b).Faithful := by
  refine ⟨fun _ _ h h' => Lay.inj_raw _ _ _ _ nofun fun k (hk : k < g + e) => ?_⟩
  obtain lt | le := lt_or_ge k g
  · exact h' k lt
  · exact Nat.add_sub_cancel' le ▸ h (k - g) (show _ < e by omega)

/-- The top `T` cells of the trash are exchanged with the local tapes `1, …, T`. -/
private def loadList (T : ℕ) : List Ins := (List.range T).flatMap fun t => [.move false, .swap none (t + 1)]

private def loadTm (T : ℕ) : Tm := (fun k => ((Tm.move false).seq (.swap none)).seq (k.lift (⟨1⟩, 0)))^[T] (.gates [])

omit [Extra] in
private theorem unf_loadTm (T : ℕ) : Tm.Unf 0 0 0 0 0 T (loadTm T) (loadList T ++ [.gates []]) (5 * T + 1) := by
  induction T with
  | zero => exact .skip
  | succ T ih =>
    rw [loadTm, Function.iterate_succ_apply', show loadList (T + 1) ++ [.gates []] =
      ([.move false] ++ [.swap none 1]) ++ (loadList T ++ [Ins.gates []]).map (.lift 1 0) by
        simp [loadList, List.range_succ_eq_map, List.flatMap_map, List.map_flatMap, Ins.onto, Circ.on]]
    exact (Tm.Unf.seq (.seq (.move (n := 0)) (.swap (n := 0))) (.lift ih (Nat.zero_le _))).steps
      (by omega)

omit [Extra] in
private theorem poly_loadTm {Γ : Ctx} {T : Γ.ι → ℕ} (hT : PolyU Γ T) : Poly Γ fun i => loadTm (T i) :=
  .iterate_add (m := fun _ => 100) hT (.const _) (.tm_seq (.const _) (.tm_lift (.const _) .var)) (.const _) fun _ x =>
      by
    simp only [leafCount, enc, Tm.raw, size_cons, size_ofUnary, _root_.cond, size_nil, Option.elim, Nat.zero_bits,
        bit, list, List.map, List.foldr]; omega

private def exch (H T : ℕ) : Zone × ℕ → Zone × ℕ
  | (.loc, t) => if 1 ≤ t ∧ t ≤ T then (.trash, H - t) else (.loc, t)
  | (.trash, c) => if H - T ≤ c ∧ c < H then (.loc, H - c) else (.trash, c)
  | z => z

private theorem run_loadList {H T : ℕ} (hT : T ≤ H) (e : ℕ) (y : Site → Bool) :
    Ins.last (loadList T) H = H - T ∧ Ins.Keeps e (loadList T) H ∧
      Ins.run (loadList T) H (.ket y) = .ket (y ∘ Prod.map (exch H T) id) := by
  induction T with
  | zero =>
    refine ⟨rfl, trivial, congrArg Amp.ket (funext fun ⟨⟨z, c⟩, k⟩ => ?_)⟩
    cases z <;> simp [exch] <;> rw [ite_eq_right (by omega)]
  | succ T ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (by omega)
    rw [show loadList (T + 1) = loadList T ++ [.move false, .swap none (T + 1)] by simp [loadList, List.range_succ]]
    simp only [Ins.last_append, Ins.keeps_append, Ins.run_append, h₁, h₂, h₃, Ins.run_move, Ins.run_nil,
      Ins.run_swap_ket]
    refine ⟨rfl, ⟨trivial, ?_⟩, congrArg Amp.ket (funext fun ⟨⟨z, c⟩, k⟩ => congrArg (fun w => y (w, k)) ?_)⟩
    · simp [Ins.Inside]; omega
    · cases z <;> simp only [Ins.next, Ins.cell, _root_.cond, Equiv.swap_apply_def, Prod.mk.injEq, reduceCtorEq,
        false_and, true_and, ite_false, exch] <;> grind [exch]

/-- Where the cells of the register lie while the circuit runs. -/
private def spot (G T : ℕ) {n : ℕ} : Option (Fin n) → Zone × ℕ
  | none => (.work, 0)
  | some c => if c < G then (.trash, c) else if c < G + T then (.loc, G + T - 1 - c) else (.work, c - (G + T) + 1)

omit [Extra] in
private theorem spot_injective {G T n : ℕ} : (spot G T (n := n)).Injective := by
  rintro (_ | a) (_ | c) e <;> simp only [spot] at e <;> grind

/-- The content of these cells; the input is added to the tape that the circuit takes for its input register. -/
private def filling (G T : ℕ) {n b : ℕ} (x : BinaryTree) :
    Bits b × (Fin n → Bits b) ≃ (Option (Fin n) × Fin b → Bool) where
  toFun w k := decide (k.1.elim w.1 w.2 k.2 = 1) ^^ (decide (spot G T k.1 = (.loc, 0)) && Lay.code x k.2)
  invFun u := (fun k => bif u (none, k) then 1 else 0,
    fun c k => bif u (some c, k) ^^ (decide (spot G T (some c) = (.loc, 0)) && Lay.code x k) then 1 else 0)
  left_inv w :=
    Prod.ext (funext fun k => by obtain h | h := ZMod.two_cases (w.1 k) <;> simp [spot, h])
      (funext₂ fun c k => by
        simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        obtain h | h := ZMod.two_cases (w.2 c k) <;> simp [h])
  right_inv u := funext fun ⟨c, k⟩ => by
    cases c
    · cases h : u (none, k) <;> simp [h, spot]
    · rename_i c
      cases h : u (some c, k) <;> cases h' : (decide (spot G T (some c) = (.loc, 0)) && Lay.code x k) <;>
        simp only [Option.elim, h, h'] <;> rfl

section
omit [Extra]

private theorem spot_range (G T e : ℕ) : (∀ t < T, (Zone.loc, t) ∈ Set.range (spot G T (n := G + T + e))) ∧
    (∀ c < e + 1, (Zone.work, c) ∈ Set.range (spot G T (n := G + T + e))) ∧
    ∀ c < G, (Zone.trash, c) ∈ Set.range (spot G T (n := G + T + e)) := by
  refine ⟨fun t ht => ⟨some ⟨G + T - 1 - t, by omega⟩, ?_⟩, ?_, fun c hc => ⟨some ⟨c, by omega⟩, by simp [spot, hc]⟩⟩
  · simp only [spot]; grind
  · rintro (_ | c) hc
    exacts [⟨none, rfl⟩, ⟨some ⟨G + T + c, by omega⟩, by simp only [spot]; grind⟩]

private theorem not_mem_box {G T e b : ℕ} {z c k} (hk : ∀ d, boxSite (spot G T (n := G + T + e)) b d ≠ ((z, c), k)) :
    b ≤ k ∨ (z = .loc → T ≤ c) ∧ (z = .work → e < c) ∧ (z = .trash → G ≤ c) := by
  refine (le_or_gt b k).imp_right fun lt => ?_
  have missed (m : (z, c) ∈ Set.range (spot G T (n := G + T + e))) : False :=
    have ⟨d, hd⟩ := m; hk (d, ⟨k, lt⟩) (Prod.ext hd rfl)
  obtain ⟨loc, work, trash⟩ := spot_range G T e
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> by_contra hc
  exacts [missed (loc _ (by omega)), missed (work _ (by omega)), missed (trash _ (by omega))]

private theorem code_of_le {x : BinaryTree} {b k : ℕ} (hx : 2 * x.size ≤ b + 1) (hk : b ≤ k) :
    Lay.code x k = false := by
  have := x.length_prefixCode
  simp [Lay.code, show x.prefixCode.length ≤ k by omega]

private theorem lay_succ (x : BinaryTree) (t k : ℕ) : lay (tapes [x]) ⟨t + 1, k⟩ = false := by cases k <;> rfl

end

private def copyGate (b : ℕ) : Gate Wire := .xor .id 1 (tapeRow 0 b) (tapeRow 1 b)

/-- The first local tape is added to the second. -/
private theorem act_copyGate {b : ℕ} {x : BinaryTree} (hx : 2 * x.size ≤ b + 1) {z : Site → Bool}
    (first : ∀ k, z ((.loc, 0), k) = Lay.code x k) : (Circ.on [copyGate b] Wire.loc).act (.ket z) =
      .ket fun s => z s ^^ (decide (s.1 = (.loc, 1)) && Lay.code x s.2) := by
  have wf : (copyGate b).WF := wf_tapeRow zero_ne_one
  refine Circ.act_loc_ket ?_ fun _ _ _ ne => by simp [ne]
  rw [Circ.act_cons, Circ.act_nil, copyGate, Gate.act_xor_ket wf, flip_tapeRow (y := pad b x) _ (by simp [pad])]
  · refine congrArg _ (funext fun ⟨t, k⟩ => ?_)
    rcases lt_or_ge k b with hk | hk
    · simp [Wire.loc, pad, hk, Lay.code]
    · simp [Wire.loc, pad, hk, code_of_le hx hk]
  · rw [Eval.id.answer_eq, unbits_bits]
    simp [tapeRow, pad, Wire.loc, first, Lay.code]

/-- The local tapes are fetched from the trash, the input is copied, and the head on the trash goes back. -/
private def preList (G T b : ℕ) : List Ins :=
  (loadList T ++ [.gates []]) ++ ([.gates [copyGate b]] ++ .gates [] :: Ins.moves G false)

/-- The box, one local tape further up; the first tape holds the input. -/
private noncomputable abbrev lifted (G T : ℕ) {n b : ℕ} (x : BinaryTree) (a : Bits b × (Fin n → Bits b)) :
    Site → Bool :=
  Function.extend (Site.shift 1 (0 + ·) 0)
    (Function.extend (boxSite (spot G T) b) (filling G T x a) fun _ => false) (Lay.unit.seat (tapes [x]) ())

private theorem run_preList {G T e b : ℕ} {x : BinaryTree} (hT : 0 < T) (hx : 2 * x.size ≤ b + 1)
    (a : Bits b × (Fin (G + T + e) → Bits b)) :
    Ins.last (preList G T b) (G + T) = 0 ∧ Ins.Keeps (e + 1) (preList G T b) (G + T) ∧
      Ins.run (preList G T b) (G + T) (.ket (((rawCell b).prod (spreadLay (G + T) e _ b)).seat (tapes [x]) a)) =
        .ket (lifted G T x a) := by
  obtain ⟨last, keeps, run⟩ := run_loadList (H := G + T) (T := T) (by omega) (e + 1)
    (((rawCell b).prod (spreadLay (G + T) e _ b)).seat (tapes [x]) a)
  have wf : Circ.Ok [copyGate b] := List.forall_mem_singleton.2 (wf_tapeRow zero_ne_one : (copyGate b).WF)
  rw [Nat.add_sub_cancel] at last
  refine ⟨by simp [preList, last], by simp [preList, last, keeps, Ins.Inside, wf, Ins.keeps_moves_back], ?_⟩
  simp only [preList, Ins.run_append, run, Ins.run_gates, Ins.run_nil, Ins.run_moves]
  generalize hz : _ ∘ _ = z
  refine (act_copyGate (z := z) hx fun k => hz ▸ rfl).trans (congrArg _ (Site.extend_shift (add_right_injective 0)
    (congrFun ((boxSite_injective spot_injective).extend_eq (z := fun w => _) ?_ ?_).symm) ?_
      (fun n off => (off ⟨n, n.zero_add⟩).elim) fun _ h => absurd h (Nat.not_lt_zero _)).symm) <;> subst hz
  · rintro ⟨c, k⟩
    have := k.2
    rcases c with _ | c
    · simp [boxSite, spot, Cell.shift, exch, Lay.seat, Lay.prod, rawCell, spreadLay, filling]; rfl
    have := c.2
    by_cases trash : c < G
    · simp [boxSite, spot, Cell.shift, exch, Lay.seat, Lay.prod, rawCell, spreadLay, filling, trash, Lay.raw,
        trash.not_ge, show c < G + T by omega]; rfl
    by_cases tape : c < G + T
    · simp [boxSite, spot, Cell.shift, exch, Lay.seat, Lay.prod, rawCell, spreadLay, filling, trash, tape, Lay.raw,
        show G + T - 1 - c + 1 ≤ T by omega, show G + T - (G + T - 1 - c + 1) = c by omega]; rfl
    · simp [boxSite, spot, Cell.shift, exch, Lay.seat, Lay.prod, rawCell, spreadLay, filling, trash, tape, Lay.raw,
        show c - (G + T) + 1 < 1 + e by omega, show G + T + (c - (G + T)) = c by omega,
        show c - (G + T) < e by omega]; rfl
  · rintro ⟨⟨w, c⟩, k⟩ hk
    replace hk := not_mem_box hk
    have blank t (ht : 0 < t) : lay (tapes [x]) ⟨t, k⟩ = false := Nat.sub_add_cancel ht ▸ lay_succ x _ k
    cases w <;> simp only [Function.comp, Prod.map, Cell.shift, exch, id_eq] <;> (try split) <;>
      simp [Lay.seat, Lay.prod, rawCell, spreadLay, Lay.raw] at hk ⊢
    · simp [code_of_le hx (by omega : b ≤ k), show ¬k < b by omega]
    · simp [blank, show c ≠ 0 by omega]
    · intro
      split <;> simp [show ¬k < b by omega]
    · exact blank _ (by omega)
    · omega
  · rintro (_ | _) h i <;> first | omega | simp [exch, Lay.seat]

private def coreList (G T b : ℕ) (l : List Ins) : List Ins :=
  preList G T b ++ ((l.map Ins.mute).map (.lift 1 0) ++ (Ins.adj (l.map Ins.ghost) ++ Ins.adj (preList G T b)))

omit [Extra] in
/-- The input on the first local tape, all else blank. -/
private theorem start_eq {G T e b : ℕ} {x : BinaryTree} (hT : 0 < T) (hx : 2 * x.size ≤ b + 1) :
    Lay.unit.seat (tapes [x]) () =
      Function.extend (boxSite (spot G T (n := G + T + e)) b) (filling G T x 0) fun _ => false := by
  refine ((boxSite_injective spot_injective).extend_eq (fun ⟨c, k⟩ => ?_) fun ⟨⟨w, c⟩, k⟩ hk => ?_).symm
  · cases c with
    | none => simp [boxSite, spot, Lay.seat, Lay.unit, filling]
    | some c =>
      simp only [boxSite, filling, Equiv.coe_fn_mk, Option.elim, Prod.snd_zero, Pi.zero_apply, Prod.map]
      rcases spot G T (some c) with ⟨_ | _ | _, _ | t⟩ <;> simp [Lay.seat, Lay.unit, lay_succ]; rfl
  · have := not_mem_box hk
    cases w <;> try rfl
    cases c
    exacts [code_of_le hx (by simpa [hT.ne'] using this), lay_succ ..]

omit [Extra] in
/-- The first work cell. -/
private theorem load_eq {G T n b : ℕ} (x : BinaryTree) (w : Bits b × (Fin n → Bits b)) : load w.1 = parse (List.ofFn
    fun k : Fin b => Function.extend (boxSite (spot G T) b) (filling G T x w) (fun _ => false) ((.work, 0), k)) :=
  congrArg (fun l => parse (List.ofFn l)) (funext fun k => ((boxSite_injective spot_injective).extend_apply
    (filling G T x w) (fun _ => false) (none, k)).trans (by simp [filling, spot]; rfl)).symm

section
variable {Q : QCtx} {N W e b : Q.par.ι → ℕ}

/-- The cells are fetched from the trash. -/
private theorem LOp.fetch {g : Q.par.ι → ℕ} (hQ : Q.Fine) (hb : PolyU Q.par b) (he : Poly Q.par e) :
    LOp Q (fun i => N i + e i) (fun _ => ⊤) (fun i => e i + 2)
      (fun j => (Lay.cell (A := Bits (b (Q.π j)))).prod (.raw (g (Q.π j) + e (Q.π j)) (b (Q.π j))))
      (fun j => (QL.rawCell (b (Q.π j))).prod (spreadLay (g (Q.π j)) (e (Q.π j)) (g (Q.π j) + e (Q.π j)) (b (Q.π j))))
      fun _ => 1 := by
  have two : Poly Q.par fun i => e i + 2 := he.nat_add (.const 2)
  have conv : LOp Q (fun i => N i + e i) (fun _ => ⊤) (fun i => e i + 2)
      (fun j => Lay.cell.prod (.raw (g (Q.π j) + e (Q.π j)) (b (Q.π j)))) (fun j => (QL.rawCell _).prod (.raw _ _))
        fun _ => 1 :=
    (((LOp.rawCell hQ hb).beside (fun _ => ⟨rfl, le_rfl⟩) (fun _ => ⟨rfl, le_rfl⟩) fun _ => rfl).fit (p := 0)
      (fun _ => le_rfl) (fun _ => le_top) two fun _ => by omega).congr fun _ => one_kronecker_one
  have drop : LOp Q e (fun _ => 0) e (fun j => spreadLay (g (Q.π j)) (e (Q.π j)) (g (Q.π j) + e (Q.π j)) (b (Q.π j)))
      (fun j => .raw (g (Q.π j) + e (Q.π j)) (b (Q.π j))) fun _ => 1 := by
    refine ((LOpX.drop (β := fun j => spreadLay (g (Q.π j)) (e (Q.π j)) (g (Q.π j) + e (Q.π j)) (b (Q.π j))) hQ he
      fun _ => rfl).tgt_map (γ := fun j => .raw (g (Q.π j) + e (Q.π j)) (b (Q.π j))) (f := fun _ x => x)
      (fun j => ⟨rfl, fun _ _ _ => by simp [Lay.dropped, Lay.raw], fun x k _ => ?_⟩) fun _ => Nat.zero_le _).congr
      fun _ => Matrix.mul_one _
    change (if k < g _ then _ else (Lay.raw ..).trash x (g _ + (k - g _))) = _
    split
    · rfl
    · rw [Nat.add_sub_cancel' (by omega)]
  replace drop : LOp Q (fun i => N i + e i) (fun _ => ⊤) (fun i => e i + 2) _ _ fun _ => 1 :=
    ((((drop.second (γ := fun j => QL.rawCell (b (Q.π j))) (o := fun _ => 1) (.const 1) fun _ => rfl).absorb
      (.const 1) fun _ => by omega).mono (fun _ => le_rfl) (fun _ => le_rfl) fun _ => le_top).widen two
      fun _ => by omega).congr fun _ => one_kronecker_one
  exact ((drop.adj (by simp)).mul conv).congr fun _ => by simp

omit [Extra] in
/-- The steps `l i`, at most `(N i + 1) g i`, work in a box of `T i` tapes and cells of `b i` qubits; the term that
loads the box, carries them out, and moves the head back. -/
private theorem exists_core (hQ : Q.Fine) (hN : Poly Q.par N) {m z : Q.par.ι → ℕ} {l : Q.par.ι → List Ins}
    (hm : PBd Q.par m) (hz : PolyU Q.par z) (unf : Unfolds Q.par (fun _ => 0) (fun _ => 0) N m l) :
    ∃ b T g m' : Q.par.ι → ℕ, PolyU Q.par b ∧ PolyU Q.par T ∧ PolyU Q.par g ∧ PBd Q.par m' ∧
      (∀ i, 2 * z i < b i ∧ 0 < T i ∧ (∀ s ∈ l i, s.Below (T i) (b i)) ∧ (l i).length ≤ (N i + 1) * g i) ∧
      Unfolds Q.par (fun _ => 0) (fun _ => 0) N m' fun i => coreList ((N i + 1) * g i) (T i) (b i) (l i) := by
  obtain ⟨P, _, hP, ⟨hτ, hs, hv, hd, hx, hu, -⟩, within⟩ := unf.elim
  obtain ⟨b, hb, wide⟩ := hQ.ok.unary _ (hv.max (((PBd.const 2).mul hz.bd).add (.const 1)))
  obtain ⟨T, hT, many⟩ := hQ.ok.unary _ (hu.add (.const 2))
  obtain ⟨g, hg, pace⟩ := hQ.ok.unary _ hm
  replace hs := hs.max hP.leafCount
  have load : Unfolds Q.par (fun _ => 0) (fun _ => 0) N (fun i => 5 * T i + 1) fun i => loadList (T i) ++ [.gates []] :=
    .intro (poly_loadTm hT) (.const 0) (.const 0) (.const 0) (.const 0) (.const 0) hT.bd fun i =>
      (unf_loadTm _).steps (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have copy : Unfolds Q.par (fun _ => 0) (fun _ => 0) N (fun _ => 1) fun i => [.gates [copyGate (b i)]] :=
    .gates_of_lt (.cons (.gate_xor (.const BinaryTree.id) (.const (UnaryNumber.mk 1)) (.tapeRow 0 hb) (.tapeRow 1 hb))
      .nil) (.const 2)
      hb.bd fun i w hw => by
        simp only [copyGate, Circ.wires, Gate.wires, tapeRow, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append, List.mem_map, List.mem_range] at hw
        rcases hw with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> simp [hk]
  have back : Unfolds Q.par (fun _ => 0) (fun _ => 0) N (fun i => 5 * g i + 5)
      fun i => .gates [] :: Ins.moves ((N i + 1) * g i) false :=
    (Unfolds.moves ((hN.nat_add (.const 1)).nat_mul hg.toPoly) false).steps fun i => by ring_nf; omega
  have ghost : Unfolds Q.par (fun _ => 0) (fun _ => 0) N (fun i => 2 * m i) fun i => (l i).map Ins.ghost :=
    .intro (.tm_call (.const _) hP.enc) (hτ.add (.const _)) (hs.add (.const _)) hv (hP.leafCount.add (hd.mul hs))
      (by poly) hu
      fun i => (((within i).mono le_rfl (le_max_left ..) le_rfl le_rfl le_rfl le_rfl le_rfl).ghost
        (le_max_right ..)).steps (mul_left_comm ..).le
  have pre := load.seq (copy.seq back)
  refine ⟨b, T, g, fun i => 10 * (T i + g i) + 3 * m i + 26, hb, hT, hg,
    (((PBd.const 10).mul (hT.bd.add hg.bd)).add ((PBd.const 3).mul hm)).add (.const 26), fun i => ?_,
    (pre.seq ((unf.mute.lift 1).seq (ghost.adj.seq pre.adj))).mono (fun _ => le_rfl) (fun _ => le_rfl) fun _ =>
        by omega⟩
  have := wide i
  have := many i
  exact ⟨by omega, by omega, fun s hs => ((within i).all_below s hs).mono (many i) (by omega),
    (within i).length_le.trans (Nat.mul_le_mul_left _ (pace i))⟩

omit [Extra] in
private theorem sizes_le {T g q : Q.par.ι → ℕ} (hT : PolyU Q.par T) (hg : PolyU Q.par g) (hq : PolyU Q.par q) :
    Q.par.Bdd fun i p => (N i + 1) * g i + T i + (q i + 2) * (W i + 1) ≤ p * (N i + W i + 1) ∧
      1 ≤ (q i + 2) * (W i + 1) + 2 ∧ (q i + 2) * (W i + 1) + 2 ≤ p * (W i + 1) :=
  ⟨_, ((hg.bd.add hT.bd).add hq.bd).add (.const 4), fun i => by ring_nf; omega⟩

end

open Ins Op Staged

/-! ## Steps in a box -/

section Box

variable {ι K W : Type} [Fintype ι] [Fintype W] [DecidableEq W] {b : ℕ} {site : ι → Cell}
  (inj : site.Injective) (F : K → W ≃ (ι × Fin b → Bool))

variable (site) in
/-- All basis states of the box occur. -/
private noncomputable def filled : Seats (Site → Bool) fun _ : K => W :=
  fun k w => some (Function.extend (boxSite site b) (F k w) fun _ => false)

variable (site) in
/-- The operations `q` without their measurements, carried out on all basis states of the box, are the circuit `V`. -/
private abbrev Whole (q : List Op) (V : K → Staged W W) : Prop :=
  ops.Enacts True (ops.adj (ops.adj q)) (fun _ => ()) V (filled site F) (filled site F)

variable (site) in
/-- A basis state that is blank outside the box. -/
private noncomputable def boxed (y : Ops.Place K Site) : Option (K × W) :=
  (y.inside (boxSite site b)).map fun u => (u.1, (F u.1).symm u.2)

include inj

omit [Fintype W] [DecidableEq W] [Fintype ι] [Extra] in
private theorem mem_boxed {o : Option (Ops.Place K Site)} {k w} : o.bind (boxed site F) = some (k, w) ↔
    o = some (k, Function.extend (boxSite site b) (F k w) fun _ => false) := by
  simp only [boxed, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Ops.Place.inside_eq_some (boxSite_injective inj), Prod.mk.injEq]
  constructor
  · rintro ⟨_, rfl, u, rfl, rfl, rfl⟩
    simp
  · rintro rfl
    exact ⟨_, rfl, (k, F k w), rfl, rfl, by simp⟩

omit [Fintype W] [DecidableEq W] [Fintype ι] [Extra] in
private theorem apart_filled : (filled site F).Apart fun _ => () :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun k _ _ _ e e' => (F k).injective
    (Function.extend_injective (boxSite_injective inj) _ (Option.some.inj (e.trans e'.symm)))⟩

omit [DecidableEq W] in
private theorem whole_step [DecidableEq ι] {q M} (hq : ∀ o ∈ q, o.InBox site b) (un : Ket.IsUnitary M)
    (hM : OnBox site b q M) : Whole site F q fun k => step (M.submatrix (F k) (F k)) := by
  intro X Θ ψ τ tags
  have apart := (apart_filled inj F).inj (ψ := ψ) tags
  refine .step ⟨⟨apart, ?_, fun _ _ _ => plain_adj _⟩, fun _ => ⟨apart, ?_, fun _ _ _ => plain_adj _⟩⟩ <;>
    rintro k w _ ⟨⟩ <;> rw [run_adj_adj] <;>
    refine ⟨.univ, fun v => Function.extend (boxSite site b) (F (ψ k) v) fun _ => false, by simp, fun _ _ => rfl, ?_⟩
  · exact (hM _).trans ((F _).sum_comp fun v => M v _ • Amp.ket (Function.extend _ v _)).symm
  · have one v : ∑ u, star (M (F (ψ k) w) u) * M v u = if v = F (ψ k) w then 1 else 0 := by
      simpa [mul_apply, one_apply, mul_comm] using congrFun₂ (show M * Mᴴ = 1 from mul_eq_one_comm.1 un) v (F (ψ k) w)
    have back : ops.run q (∑ v, star (M (F (ψ k) w) v) • Amp.ket (Function.extend (boxSite site b) v fun _ => false)) =
        Amp.ket (Function.extend (boxSite site b) (F (ψ k) w) fun _ => false) := by
      simp only [map_sum, map_smul, hM _, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, one]
      simp
    refine .trans ?_ ((F _).sum_comp fun v => star (M (F (ψ k) w) v) • Amp.ket (Function.extend _ v _)).symm
    exact (congrArg _ back.symm).trans (InBox.run_adj_run hq _)

private theorem applies_boxed [DecidableEq ι] {q M} (un : Ket.IsUnitary M) (hM : OnBox site b q M) {X : Type}
    {A B : X → Type} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay : Layout (Ops.Place K Site) A} {lay' strict}
    (h : ops.Applies q U lay lay' strict) :
    (unitaries K W).applies (fun k => step (M.submatrix (F k) (F k))) U (fun a => (lay a).bind (boxed site F))
      fun b => (lay' b).bind (boxed site F) := by
  have apart k := (Function.extend_injective (boxSite_injective (b := b) inj) fun _ => false).comp (F k).injective
  refine h.unitaries (tag := id) apart (fun k => un.submatrix _)
    (fun k w => ?_) (mem_boxed inj F).1 (mem_boxed inj F)
  rw [pi_eq_sum_univ' fun v => M.submatrix (F k) (F k) v w]
  simp only [map_sum, map_smul, ← Amp.ket_eq, Acts.push_ket (apart k)]
  exact (hM _).trans ((F k).sum_comp _).symm

private theorem shows_boxed {A : Type} {v : A → BinaryTree} {lay : A → Option (Ops.Place K Site)}
    (h : (ops.hardware K False).shows [] v lay) :
    ∃ V, Whole site F [] V ∧ (unitaries K W).shows V v fun a => (lay a).bind (boxed site F) := by
  obtain ⟨-, -, r, path, ⟨row, ends⟩, once, h⟩ := h
  have box := boxSite_injective (b := b) inj
  let r₀ i := (r i).bind (Function.partialInv (boxSite site b))
  have mem {i w} : r₀ i = some w ↔ r i = some (boxSite site b w) := by
    simp only [r₀, Option.bind_eq_some_iff, box.isPartialInv _ _, exists_eq_right']
  have straight : Lined.Straight r₀ := row.2.comap box (.of fun d ⟨_, k⟩ j ⟨cell, (place : j.2.1 = k + d)⟩ =>
    ⟨(j.1, ⟨k, by omega⟩), Prod.ext cell rfl, rfl, place⟩)
  have once₀ : Apart r₀ := fun _ _ _ e e' => once _ _ _ (mem.1 e) (mem.1 e')
  choose t ht using once₀.exists_readOff path
  refine ⟨fun k => .holds fun w => t (F k w), fun X Θ ψ τ tags => .holds ⟨rfl, (apart_filled inj F).inj tags,
    fun i => (r₀ i).map (boxSite site b), path, (RowFor.bind ⟨row, ends⟩ straight).map ⟨fun i s hs => ?_,
      straight.map (.of fun _ _ _ near => ⟨congrArg site near.1, near.2⟩)⟩,
      once₀.map (boxSite_injective inj), ?_⟩,
    _, rfl, fun a k w e => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hs
    exact row.1 i _ (mem.1 hw)
  · rintro ⟨k, w⟩ _ ⟨⟩
    refine (ht _).congr fun i => ?_
    dsimp only
    cases r₀ i
    exacts [rfl, box.extend_apply (F (ψ k) w) (fun _ => false) _]
  · refine (ht _).unique ((h a _ ((mem_boxed inj F).1 e)).congr fun i => ?_)
    cases e₀ : r₀ i with
    | some w' => rw [mem.1 e₀]; exact (box.extend_apply (F k w) (fun _ => false) w').symm
    | none =>
      cases e' : r i with
      | none => rfl
      | some s =>
        refine (Function.extend_apply' (F k w) (fun _ => false) s ?_).symm
        rintro ⟨w', rfl⟩
        cases e₀.symm.trans (mem.2 e')

private theorem leaves_boxed {A : Type} {rest v alike} {lay : A → Option (Ops.Place K Site)}
    (h : Sole (·.2) rest v alike lay) :
    ∃ V, Whole site F [] V ∧ (unitaries K W).leaves V v alike fun a => (lay a).bind (boxed site F) := by
  obtain ⟨name, named⟩ := exists_names (ι × Fin b)
  refine ⟨fun k => .only (fun w p => (name p).elim false (F k w)) ⊤, fun X Θ ψ τ tags =>
    .only ⟨rfl, (apart_filled inj F).inj tags, fun s => ?_, ?_⟩, _, _, rfl, (h.view (rest' := ⊤)
      (V := fun y z => y.2 = Function.extend (boxSite site b) (F z.1 z.2) fun _ => false)
      (fun _ _ e => ⟨_, (mem_boxed inj F).1 e, rfl⟩) (fun p => ?_) fun _ _ _ _ _ _ _ => trivial).only,
    fun _ _ _ _ _ _ _ _ => trivial⟩
  · by_cases used : ∃ i, boxSite site b i = s
    · obtain ⟨i, rfl⟩ := used
      refine .inl ((named i).imp ?_)
      rintro q hq _ _ ⟨⟩
      simp only [ops, id_eq, hq, Option.elim_some, (boxSite_injective inj).extend_apply]
    · refine .inr ?_
      rintro _ _ (⟨_, _, ⟨⟩⟩ | _) _ ⟨⟩ _ ⟨⟩
      simp only [ops, id_eq, Function.extend_apply' _ _ _ used]
  · rintro _ _ (⟨_, _, ⟨⟩⟩ | _) _ ⟨⟩ _ ⟨⟩
    exact ⟨rfl, trivial⟩
  · cases hp : name p with
    | none => exact .inr fun _ _ _ _ _ _ _ => rfl
    | some i =>
      exact .inl ⟨boxSite site b i, fun _ _ e => by rw [e, (boxSite_injective inj).extend_apply]; rfl⟩

/-- The segments, as unitary operators on the box, form a circuit `V k` that extends `C`. -/
private theorem Compiles.box [DecidableEq ι] {q} (hq : ∀ o ∈ q, o.InBox site b) {X : Type} {A B : X → Type}
    {C : ∀ x, Staged (A x) (B x)} {lay lay'} (h : Compiles (ops.hardware K False) q C lay lay') :
    ∃ V, Whole site F q V ∧
      Compiles (unitaries K W) V C (fun a => (lay a).bind (boxed site F)) fun b => (lay' b).bind (boxed site F) := by
  refine h.cut (H := ops.hardware K False) (H' := unitaries K W) (next := fun _ _ => ()) (R := fun _ => Whole site F)
    (see := fun _ => (·.bind (boxed site F))) (ok := fun _ q => ∀ o ∈ q, o.InBox site b)
    (fun _ _ _ => rfl) (fun _ _ _ => List.forall_mem_append.1)
    (fun _ _ _ _ _ h h' => by simpa only [Whole, Acts.hardware, Acts.adj_append] using! h.seq h')
    (fun _ _ _ _ h X Θ ψ τ tags => .named (h X Θ ψ τ tags)) (.inr onward_unitaries) ?_ ?_ ?_ () hq (fun _ => trivial)
    (.inr ?_)
  · rintro _ _ _ _ _ U lay lay' hq h
    obtain ⟨M, un, hM⟩ := exists_onBox inj hq
    exact ⟨_, whole_step inj F hq un hM, applies_boxed inj F un hM h.1⟩
  · rintro _ _ _ v lay - h
    obtain rfl := h.1
    exact ⟨rfl, shows_boxed inj F h⟩
  · rintro _ _ _ v alike lay - ⟨rfl, -, h⟩
    exact ⟨rfl, leaves_boxed inj F h⟩
  · rintro _ _ _ _ v lay lay' hq (⟨⟨⟩, -⟩ | ⟨-, still, -⟩)
    obtain ⟨M, un, hM⟩ := exists_onBox inj hq
    exact ⟨_, whole_step inj F hq un hM, .measured (applies_boxed inj F un hM still)⟩

end Box

/-! ## The circuit on all its qubits -/

private theorem carries_core {G T e b : ℕ} {K : Type} {inp : K → BinaryTree} {l : List Ins} {V} (hT : 0 < T)
    (fit : ∀ k, 2 * (inp k).size ≤ b + 1) (hl : K → Keeps (e + 1) l 0)
    (whole : K → Whole (spot G T (n := G + T + e)) (fun k => filling G T (inp k)) (trace l 0) V) :
    Carries True (coreList G T b l) (e + 1) ⊤ inp fun k => ⟨(rawCell b).prod (spreadLay (G + T) e (G + T + e) b), ⊤,
      (rawCell b).prod (spreadLay (G + T) e (G + T + e) b), ⊤, V k⟩ := by
  choose last_pre keeps_pre run_pre using fun k : K => run_preList (G := G) (e := e) hT (fit k)
  have inner (k : K) : Keeps (e + 1) ((l.map mute).map (lift 1 0)) 0 := (hl k).mute.onto (k := 0) (by simp)
  have high (k : K) : last ((l.map mute).map (lift 1 0)) 0 = last (l.map ghost) 0 := by
    rw [last_ghost, ← last_map next_mute (l := l)]
    exact ((hl k).mute.last_onto (k := 0)).trans (Nat.zero_add _)
  have post (k : K) : Keeps (e + 1) (Ins.adj (l.map ghost) ++ Ins.adj (preList G T b)) (last (l.map ghost) 0) :=
    keeps_append.2 ⟨(hl k).ghost.adj, (hl k).ghost.last_adj.symm ▸ last_pre k 0 ▸ (keeps_pre k 0).adj⟩
  have fin (k : K) : last (Ins.adj (preList G T b)) 0 = G + T := last_pre k 0 ▸ (keeps_pre k 0).last_adj
  have inj := (Lay.Faithful.inj (α := (rawCell b).prod (spreadLay (G + T) e (G + T + e) b))).injOn ⊤
  refine .intro (fun k => ⟨(Nat.add_comm ..).le, (Nat.add_comm ..).le, ?_, ?_, forward_top⟩) (fun _ => inj)
    (fun _ => inj) fun φ y₀ _ _ => ?_
  · simpa [coreList, Lay.prod, rawCell, spreadLay, last_pre k 0, high k, keeps_pre k 0, -List.map_map, inner k]
      using post k
  · simp [coreList, Lay.prod, rawCell, spreadLay, last_pre k 0, high k, -List.map_map, (hl k).ghost.last_adj, fin k]
  obtain ⟨m, M, moved⟩ := (hl (φ y₀)).mute.moved (add_right_injective 0) 1 0
  have main := ((whole (φ y₀)).comp φ).frame M (key' := fun y => inp (φ y))
      (fun y => Lay.unit.seat (tapes [inp (φ y)]) ())
    fun _ _ _ same => Lay.code_injective (funext fun i => same ((.loc, 0), i) (Site.not_mem_range_shift.2 (by simp)))
  have back y a : Ins.run (Ins.adj (preList G T b)) 0 (.ket (lifted G T (inp (φ y)) a)) =
      .ket (((rawCell b).prod (spreadLay (G + T) e _ b)).seat (tapes [inp (φ y)]) a) :=
    run_pre (φ y) a ▸ last_pre (φ y) a ▸ (keeps_pre (φ y) a).run_adj_run _
  have apart : Seats.Apart (fun y => inp (φ y)) fun y a => some
      (lifted (n := G + T + e) (b := b) G T (inp (φ y)) a) := by
    refine ⟨fun y a y' a' _ e e' => ?_, fun y a a' _ e e' => ?_⟩ <;>
      have same := Amp.ket_injective ((back y a).symm.trans (Option.some.inj (e'.trans e.symm) ▸ back _ a'))
    exacts [Lay.code_injective (funext fun i => congrFun same ((.loc, 0), i)), Lay.Faithful.inj.seat _ same]
  rw [← trace_mute, ← moved] at main
  change Op.ops.Enacts _ (trace _ (0 + (G + T))) _ _ _ _
  rw [Nat.zero_add, coreList, trace_append, trace_append, last_pre (φ y₀) 0, high (φ y₀)]
  refine main.around ((keeps_pre (φ y₀) 0).takes ?_ (Lay.apart fun _ => inj) apart (fun y a _ hz => ?_) fun _ _ b _ =>
    ⟨b, by simp, fun _ => .rfl⟩) ((post (φ y₀)).takes (by simp [observe_not_mem_adj]) apart
      (Lay.apart fun _ => inj) (fun y a _ hz => ?_) fun _ _ b _ => ⟨b, rfl, fun _ => .rfl⟩)
  · simp [preList, loadList, moves]
  · obtain ⟨-, rfl⟩ := Lay.mem_seats.1 hz
    exact ⟨_, rfl, run_pre _ a⟩
  · cases hz
    refine ⟨_, Lay.mem_seats.2 ⟨trivial, rfl⟩, ?_⟩
    rw [run_append, (hl (φ y₀)).ghost.last_adj, adj_ghost, run_ghost]
    exact back ..

/-- The steps that prepare a state, as a unitary circuit on the box. -/
private theorem Carries.exists_core {G T e b : ℕ} {K : Type} {inp : K → BinaryTree} {l : List Ins} {S} {B : K → Type}
    {β : ∀ k, Lay (B k)} {P : ∀ k, B k → Prop} {C : ∀ k, Staged Unit (B k)}
    (H : Carries False l e S inp fun k => ⟨.unit, ⊤, β k, P k, C k⟩) (hT : 0 < T)
    (fit : ∀ k, 2 * (inp k).size ≤ b + 1) (lo : ∀ i ∈ l, i.Below T b) (len : l.length ≤ G) :
    ∃ V, (Carries True (coreList G T b l) (e + 1) ⊤ inp fun k =>
      ⟨(rawCell b).prod (spreadLay (G + T) e (G + T + e) b), ⊤, (rawCell b).prod (spreadLay (G + T) e (G + T + e) b),
        ⊤, V k⟩) ∧
      ∃ lay, Compiles (unitaries K _) V C (fun a => some (a.1, 0)) lay ∧ ∀ k t w, lay ⟨k, t⟩ = some (k, w) →
        P k t ∧ load w.1 = parse (.ofFn fun i : Fin b => (β k).seat (tapes []) t ((.work, 0), i)) := by
  have keeps k : Keeps (e + 1) l 0 := (H.box k).keeps.mono e.le_succ
  obtain _ | ⟨⟨k₀⟩⟩ := isEmpty_or_nonempty K
  · exact ⟨isEmptyElim, carries_core hT fit keeps isEmptyElim, fun _ => none,
      Subsingleton.elim (fun k => step (0 : Matrix (B k) Unit ℂ)) C ▸ .step ⟨isEmptyElim, Subsingleton.elim ..,
        isEmptyElim, fun b => isEmptyElim b.1, isEmptyElim⟩, nofun⟩
  have ⟨loc, work, trash⟩ := spot_range G T e
  obtain ⟨V, whole, compiles⟩ := (H.run id 0 (fun _ => rfl) _ _ id id fun _ _ e => congrArg Prod.snd e).box
    spot_injective (fun k => filling G T (inp k)) ((keeps k₀).inBox loc work trash lo ((Nat.zero_add _).trans_le len))
  refine ⟨V, carries_core hT fit keeps fun _ => whole, _,
    (congrArg (Compiles _ V C · _) (funext fun a => ?_)).mp compiles, fun k t w e => ?_⟩
  · exact (mem_boxed spot_injective _).2
      (congrArg (Option.map _) (Lay.mem_seats.2 ⟨trivial, (start_eq hT (fit _)).symm⟩))
  · obtain ⟨_, hy, same⟩ := Option.map_eq_some_iff.1 ((mem_boxed spot_injective _).1 e)
    obtain ⟨occurs, rfl⟩ := Lay.mem_seats.1 hy
    refine ⟨occurs, (load_eq (G := G) (T := T) (inp k) w).trans ?_⟩
    rw [← (Prod.mk.inj same).2]
    rfl

variable {Q : QCtx} {N W : Q.par.ι → ℕ}

/-- The unitary circuit `𝒞°` on all its qubits outside the input register, for all inputs with the same parameter. -/
private theorem CTrial.exists_unitary {Y : Q.all.ι → Type} [∀ j, Enc (Y j)] {R : ∀ j, Trial (Y j)} (h : CTrial Q N W R)
    (hN : Poly Q.par N) : ∃ (n b e : Q.par.ι → ℕ)
      (V : ∀ i, Q.Over i → Staged (Bits (b i) × (Fin (n i) → Bits (b i))) (Bits (b i) × (Fin (n i) → Bits (b i)))),
      Poly Q.par n ∧ PolyU Q.par b ∧
        (Q.par.Bdd fun i p => n i ≤ p * (N i + W i + 1) ∧ 1 ≤ e i ∧ e i ≤ p * (W i + 1)) ∧
      LStg Q True (fun i => N i + W i) (fun _ => ⊤) e (fun j => Lay.cell.prod (.raw (n (Q.π j)) (b (Q.π j)))) ⊤
        (fun j => Lay.cell.prod (.raw (n (Q.π j)) (b (Q.π j)))) ⊤ (fun j => V _ ⟨j, rfl⟩) ∧
      ∀ i, ∃ lay, Compiles (unitaries (Q.Over i) _) (V i) (fun j : Q.Over i => (R j).circuit)
        (fun a => some (a.1, 0)) lay ∧ ∀ (j : Q.Over i) t w, lay ⟨j, t⟩ = some (j, w) →
          load w.1 = enc ((R j).out t) := by
  obtain ⟨small, -, γ, -, -, -, q, hq, hQ, he, m, l, hm, unf, H⟩ := h
  obtain ⟨input, hi, input_le⟩ := hQ.ok.exists_le hQ.ok.inp
  obtain ⟨output, ho, output_le⟩ := (hQ.ok.ext small).exists_le Poly.var.leafCount
  obtain ⟨b, T, g, _, hb, hT, hg, hm', box, loaded⟩ := QL.exists_core hQ hN hm (hi.un_add ho) unf
  choose wide tapes below short using box
  have fit i (j : Q.Over i) : 2 * (Q.all.inp j).size ≤ b i + 1 := by
    obtain ⟨j, rfl⟩ := j
    have := input_le j
    have := wide (Q.π j)
    dsimp only
    omega
  choose V core lay compiles read using fun i =>
    Carries.exists_core (H i) (tapes i) (fit i) (below i) (short i)
  have fetch := LOp.fetch (N := N) (g := fun i => (N i + 1) * g i + T i) hQ hb he
  let box' i := (rawCell (b i)).prod (spreadLay ((N i + 1) * g i + T i) ((q i + 2) * (W i + 1))
    ((N i + 1) * g i + T i + (q i + 2) * (W i + 1)) (b i))
  have inner : LStg Q True N (fun _ => ⊤) (fun i => (q i + 2) * (W i + 1) + 1)
      (fun j => box' (Q.π j)) ⊤ (fun j => box' (Q.π j)) ⊤ fun j => V _ ⟨j, rfl⟩ :=
    ⟨hQ, he.nat_add (.const 1), _, _, hm', loaded, fun i => by
      rw [ENat.top_mul (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))]
      exact (core i).congr fun ⟨j, e⟩ => by subst e; rfl⟩
  have whole := (LStgX.before ((inner.mono (fun _ => le_rfl) (fun _ => Nat.le_add_right ..) fun _ => le_rfl).widen
    fetch.win fun _ => Nat.le_succ _) (.move fetch)).after
      (.move ((fetch.adj (by simp)).congr fun _ => conjTranspose_one))
  refine ⟨_, b, _,
    V, (((hN.nat_add (.const 1)).nat_mul hg.toPoly).nat_add hT.toPoly).nat_add he,
    hb, sizes_le hT hg hq, whole.absorb (hq.bd.add (.const 2)) fun i => by nlinarith,
    fun i => ⟨_, compiles i, fun ⟨j, e⟩ t w placed => ?_⟩⟩
  subst e
  obtain ⟨occurs, same⟩ := read _ _ t w placed
  have := output_le ⟨j, _, t, occurs, rfl⟩
  have := wide (Q.π j)
  rw [same, ← parse_ofFn (n := b (Q.π j)) (v := enc ((R j).out t)) (by dsimp only [leafCount] at *; omega)]
  simp [Lay.seat, Lay.mark, Lay.prod, Lay.comap, Lay.cell, Lay.code]

section
omit [Extra]

/-- The control takes the values `φ k` only. -/
theorem Purifies.comp {K K' W Y : Type} [Fintype W] [DecidableEq W] {V : K → Staged W W} {z o} {R : K → Trial Y}
    (h : Purifies V z o R) {φ : K' → K} (hφ : φ.Injective) :
    Purifies (fun k => V (φ k)) z (fun k => o (φ k)) fun k => R (φ k) := by
  obtain ⟨lay, compiles, read⟩ := h
  refine ⟨_, by simpa [Function.partialInv_left hφ] using (compiles.pull_unitaries hφ).controls hφ,
    fun k t w placed => ?_⟩
  obtain ⟨⟨_, _⟩, at', same⟩ := Option.bind_eq_some_iff.1 placed
  obtain ⟨_, inv, ⟨⟩⟩ := Option.map_eq_some_iff.1 same
  obtain rfl := (hφ.isPartialInv _ _).1 inv
  exact read (φ k) t _ at'

variable {X X' W₀ : Type} {K₀ Y₀ : X → Type} [Fintype W₀] [DecidableEq W₀] {V₀ : ∀ x, K₀ x → Staged W₀ W₀} {z₀ o₀}
  {R₀ : ∀ x, K₀ x → Trial (Y₀ x)}

/-- Some inputs. -/
theorem PurifiesOn.comp (h : PurifiesOn V₀ z₀ o₀ R₀) {φ : X' → X} (hφ : φ.Injective) :
    PurifiesOn (fun x => V₀ (φ x)) z₀ (fun x => o₀ (φ x)) fun x => R₀ (φ x) :=
  have ⟨lay, compiles, read⟩ := Purifies.comp h (hφ.sigma_map (β₁ := fun x => K₀ (φ x)) fun _ => Function.injective_id)
  ⟨lay, compiles, fun k t w placed => congrArg _ (eq_of_heq (Sigma.mk.inj (read k t w placed)).2)⟩

/-- The purification for the one input `x`. -/
theorem PurifiesOn.at (h : PurifiesOn V₀ z₀ o₀ R₀) (x : X) : Purifies (V₀ x) z₀ (o₀ x) (R₀ x) :=
  have ⟨lay, compiles, read⟩ := Purifies.comp h (sigma_mk_injective (i := x))
  ⟨lay, compiles, fun k t w placed => eq_of_heq (Sigma.mk.inj (read k t w placed)).2⟩

/-- The unitary forms `V j` serve all inputs with the same parameters at once. -/
@[expose] def QCtx.Purified (Q : QCtx) {W : Q.par.ι → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    [∀ i, Zero (W i)] {K Y : Q.all.ι → Type} (V : ∀ j, K j → Staged (W (Q.π j)) (W (Q.π j)))
    (out : ∀ j, K j → W (Q.π j) → Y j) (R : ∀ j, K j → Trial (Y j)) : Prop :=
  ∀ i, PurifiesOn (fun (j : Q.Over i) k => j.2 ▸ V j k) (0 : W i) (fun j k w => out j k (j.2.symm ▸ w)) (R ·)

theorem QCtx.Purified.at {Q : QCtx} {W : Q.par.ι → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    [∀ i, Zero (W i)] {K Y : Q.all.ι → Type} {V : ∀ j, K j → Staged (W (Q.π j)) (W (Q.π j))} {out}
    {R : ∀ j, K j → Trial (Y j)} (h : Q.Purified V out R) (j) : Purifies (V j) 0 (out j) (R j) := (h _).at ⟨j, rfl⟩

end

/-- The unitary circuit `𝒞°` on all its qubits outside the input register, of which `k` is a part. -/
theorem CTrial.unitary {K Y : Q.all.ι → Type} [∀ j, Enc (K j)] [∀ j, Enc (Y j)] {R : ∀ j, K j → Trial (Y j)}
    (h : CTrial (Q.reg K) N W fun p => R p.1 p.2.1) (hN : Poly Q.par N) {dec : ∀ j, BinaryTree → Y j}
    (hd : Poly (Q.on fun _ => BinaryTree) fun p => dec p.1 p.2.1) (de : ∀ j y, dec j (enc y) = y) :
    ∃ (n b e : Q.par.ι → ℕ) (V : ∀ j, K j → Staged (Bits (b (Q.π j)) × (Fin (n (Q.π j)) → Bits (b (Q.π j))))
        (Bits (b (Q.π j)) × (Fin (n (Q.π j)) → Bits (b (Q.π j))))) (out : ∀ j, Bits (b (Q.π j)) → Y j),
      Poly Q.par n ∧ PolyU Q.par b ∧
        (Q.par.Bdd fun i p => n i ≤ p * (N i + W i + 1) ∧ 1 ≤ e i ∧ e i ≤ p * (W i + 1)) ∧
      LStg (Q.reg K) True (fun i => N i + W i) (fun _ => ⊤) e
        (fun p => Lay.cell.prod (.raw (n (Q.π p.1)) (b (Q.π p.1)))) ⊤
        (fun p => Lay.cell.prod (.raw (n (Q.π p.1)) (b (Q.π p.1)))) ⊤ (fun p => V p.1 p.2.1) ∧
      Poly (Q.on fun j => Bits (b (Q.π j))) (fun p => out p.1 p.2.1) ∧
      Q.Purified (W := fun i => Bits (b i) × (Fin (n i) → Bits (b i))) V (fun j _ w => out j w.1) R := by
  obtain ⟨n, b, e, V, hn, hb, le, whole, pure⟩ := h.exists_unitary hN
  refine ⟨n, b, e, fun j k => V _ ⟨⟨j, k, trivial⟩, rfl⟩, fun j w => dec j (load w), hn, hb, le, whole,
    hd.atExt (Poly.load .var) fun _ => trivial, fun i => ?_⟩
  obtain ⟨lay, compiles, read⟩ := pure i
  let φ (k : Σ j : Q.Over i, K j) : (Q.reg K).Over i := ⟨⟨k.1, k.2, trivial⟩, k.1.2⟩
  have hφ : φ.Injective := by rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨⟩; rfl
  have coded : Purifies (V i) 0 (fun _ w => load w.1) fun j => (R j.1.1 j.1.2.1).map enc := ⟨lay, compiles, read⟩
  obtain ⟨lay, compiles, read⟩ := coded.comp hφ
  refine ⟨lay, (congrArg (Compiles _ · _ _ _) (funext ?_)).mp compiles, ?_⟩
  · rintro ⟨⟨_, rfl⟩, _⟩
    rfl
  · rintro ⟨⟨j, rfl⟩, k⟩ t w placed
    exact congrArg _ ((congrArg (dec j) (read ⟨⟨j, rfl⟩, k⟩ t w placed)).trans (de j ((R j k).out t)))

end QL
