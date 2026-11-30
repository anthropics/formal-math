/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Library.Machine
import QL.Named.Library.Reductions
import QL.Lattice.Filtration.NdMax
import QL.Lattice.Torus.Character
import QL.Lattice.Torus.Density
import QL.Analysis.Asymp.Limits
import QL.Prob.Measure.Indep
import QL.Num.Special.Circle
import QL.Lattice.Gauss.Tail.Moments
import QL.Cited.MV13.Thin
import QL.Lattice.Euclid.Stretch
import QLStatement.Cited.ALS21
import QL.Cited.DH11.Closed
import QL.Cited.Mic08.Exact
import QL.Lattice.Euclid.Short.Voronoi
import Mathlib.Analysis.Calculus.Deriv.Star
import QL.Analysis.Calculus.Holomorphic
import QL.Lattice.Euclid.Closed
import Mathlib.NumberTheory.Harmonic.Bounds
import QL.Gauss.Continuous.Hermite
import QL.Lattice.Geometry.Codes

/-! # The data of the theorems on the cited works on short and close vectors -/

extract_folders QL.Cited.DH11 QL.Cited.MV13 QL.Cited.Mic08
