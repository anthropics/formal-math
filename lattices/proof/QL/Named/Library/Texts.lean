/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Library.Poly
import QL.Data.Arith.Digits
import QL.Data.Arith.Primes
import QL.Comb.Digits
import QL.Data.Read.Reads
import QL.Data.Real.Complex
import QL.Data.Real.LogFloor
import QL.Data.Real.Radical
import QL.Data.Real.Trig
import QL.Data.Ring.Bits
import QL.Data.Ring.GaussInt
import QL.Data.Sets.Closure
import QL.Data.Sizes.Binary
import QL.Data.Sizes.Parameter
import QL.Run.Inside.Replay
import QL.Run.Texts.Bisection
import QL.Run.Texts.Compose
import QL.Run.Texts.Draw
import QL.Run.Texts.Euclid
import QL.Run.Texts.Finitary
import QL.Run.Texts.Fix
import QL.Run.Texts.Mimic
import QL.Run.Texts.OnTape
import QL.Run.Texts.Repeat
import QL.Run.Texts.RunMemory
import QL.Run.Texts.Sampling
import QL.Run.Texts.Search
import QL.Text.Alg.Cost.Limit
import QL.Text.Alg.Cost.Refund
import QL.Text.Alg.Course.Walk
import QL.Text.Alg.Hosted.Glossed
import QL.Text.Alg.Hosted.Kernel
import QL.Text.Alg.Hosted.Replies
import QL.Text.Alg.Loops.Reject
import QL.Text.Alg.Memory.Array.Shared
import QL.Text.Alg.Memory.Array.Queue
import QL.Text.Alg.Memory.Array.Passes
import QL.Text.Alg.Memory.Array.Weave
import QL.Text.Alg.Memory.Keeper.Sim
import QL.Text.Alg.Memory.Keeper.Wider
import QL.Text.Alg.Records.Determined
import QL.Text.Alg.Records.Lists
import QL.Text.Alg.Records.Log
import QL.Text.Alg.Records.Strays
import QL.Text.Alg.Vegas.Composition
import QL.Text.Party.Ladder
import QL.Text.Party.Noting
import QL.Prob.Laws.Avg
import QL.Text.Party.Shown
import QL.Text.Party.Walk
import QL.Num.Prime.Count

/-! # The data of the theorems on numbers, sizes, reading and the runs of texts -/

extract_folders QL.Data.Sets QL.Data.Arith QL.Data.Ring QL.Data.Real QL.Data.Sizes QL.Data.Read QL.Text QL.Run.Inside
  QL.Run.Texts
