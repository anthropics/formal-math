/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.P01.Dense.Cvp
import QL.P01.Dense.Gauss
import QL.P01.Main.Decoding
import QL.P01.Main.Returns
import QL.P01.Main.ThmC
import QL.P01.Zero.Answers.Queries
import QL.P01.Zero.Trusted.Lists
import QL.Named.Shared.Filtration

/-! # Paper 1, Part 2: the data of the theorems on filtration problems -/

namespace QL

extract Budgeted.certifies Certifies.stops Stops.exists_dgsJobs DgsJobs.samples Stops.prompt_sivp
  FiltProblem.Feasible.reports FiltProblem.Feasible.exists_readBy FiltProblem.Reports.prompt
  FiltProblem.Reports.prompt_read ModuleLattices.feasible_samplesProblem feasible_listProblem
  MLWE.oracular_secretsText Timed.performs_self

end QL
