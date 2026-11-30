/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Library.Algo
import QL.Named.Library.Closing
import QL.Analysis.Measure.Prekopa
import QL.Algo.Problems.Blind
import QL.Algo.Problems.NonAdaptive
import QL.Algo.Problems.Reduction
import QL.Algo.Problems.Unrolled
import QL.Algo.Readings
import QL.Cited.ALNS20.Analysis
import QL.Lattice.Gauss.Law.Quotient
import QL.Cited.BLPRS13.End
import QL.Cited.BLPRS13.Exact
import QL.Cited.GINX16.Structural
import QL.Cited.GMSS99.Closed
import QL.Cited.LM09.Closed
import QL.Cited.LS19.Lattice.Spectrum
import QL.Cited.MM11.Main
import QL.Cited.MP13.End

/-! # The data of the theorems on lattice problems and the cited reductions and samplers -/

extract_folders QL.Algo QL.Cited.GINX16 QL.Cited.BLPRS13 QL.Cited.MM11 QL.Cited.MP13 QL.Cited.ALNS20 QL.Cited.GMSS99
  QL.Cited.GN08 QL.Cited.LM09
