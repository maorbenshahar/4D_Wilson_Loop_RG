import CoreLean.WilsonLoop.Proof.Axioms.ForMathlibAlgebra
import CoreLean.WilsonLoop.Proof.Axioms.ForMathlibAnalysis
import CoreLean.WilsonLoop.Proof.Axioms.ForMathlibAnalysisNormed
import CoreLean.WilsonLoop.Proof.Axioms.ForMathlibMeasure
import CoreLean.WilsonLoop.Proof.Axioms.ForMathlibMeasurePolar
import CoreLean.WilsonLoop.Proof.Axioms.ForMathlibProbability
import CoreLean.WilsonLoop.Proof.Axioms.ForMathlibTopology
import CoreLean.WilsonLoop.Proof.Axioms.ForMathlibLinearAlgebra
import CoreLean.WilsonLoop.Proof.Axioms.Lattice
import CoreLean.WilsonLoop.Proof.Axioms.LatticeForms
import CoreLean.WilsonLoop.Proof.Axioms.GaugeGroup
import CoreLean.WilsonLoop.Proof.Axioms.GaugeGroupLie
import CoreLean.WilsonLoop.Proof.Axioms.GaugeGroupHaar
import CoreLean.WilsonLoop.Proof.Axioms.Loops
import CoreLean.WilsonLoop.Proof.Axioms.CoreGeometry
import CoreLean.WilsonLoop.Proof.Axioms.CoreSequences
import CoreLean.WilsonLoop.Proof.Axioms.CoreAverages
import CoreLean.WilsonLoop.Proof.Axioms.CoreVariational
import CoreLean.WilsonLoop.Proof.Axioms.CoreBridges
import CoreLean.WilsonLoop.Proof.Axioms.CoreSupportBridges
import CoreLean.WilsonLoop.Proof.Axioms.CoreProblems
import CoreLean.WilsonLoop.Proof.Axioms.Proof
import CoreLean.WilsonLoop.Proof.Axioms.ProofConstruction
import CoreLean.WilsonLoop.Proof.Axioms.CoreDensities
import CoreLean.WilsonLoop.Proof.Axioms.CoreTermState
import CoreLean.WilsonLoop.Proof.Axioms.LatticeSymmetry
import CoreLean.WilsonLoop.Proof.Axioms.CoreMinimiser
import CoreLean.WilsonLoop.Proof.Axioms.CoreAxial
import CoreLean.WilsonLoop.Proof.Axioms.CoreMeanTransport
import CoreLean.WilsonLoop.Proof.Axioms.CoreDerived
import CoreLean.WilsonLoop.Proof.Axioms.CorePairs
import CoreLean.WilsonLoop.Proof.Axioms.CoreRegularFields
import CoreLean.WilsonLoop.Proof.Axioms.CoreCollections
import CoreLean.WilsonLoop.Proof.Axioms.CoreClasses
import CoreLean.WilsonLoop.Proof.Axioms.CoreLabels
import CoreLean.WilsonLoop.Proof.Axioms.CoreStep
import CoreLean.WilsonLoop.Proof.Axioms.CoreUnitAverage
import CoreLean.WilsonLoop.Proof.Axioms.CoreUnitAverageEstimates
import CoreLean.WilsonLoop.Proof.Axioms.CoreUnitAverageReal
import CoreLean.WilsonLoop.Proof.Axioms.CoreUnitFixedPoint
import CoreLean.WilsonLoop.Proof.Axioms.CoreUnitBondBridge
import CoreLean.WilsonLoop.Proof.Axioms.CoreBoundary
import CoreLean.WilsonLoop.Proof.Axioms.CoreFluctuation
import CoreLean.WilsonLoop.Proof.Axioms.CoreGaussian
import CoreLean.WilsonLoop.Proof.Axioms.CoreComplexGaussian
import CoreLean.WilsonLoop.Proof.Axioms.CorePolymers
import CoreLean.WilsonLoop.Proof.Axioms.CoreUnitForm
import CoreLean.WilsonLoop.Proof.Axioms.CoreStepPoints
import CoreLean.WilsonLoop.Proof.Axioms.Cluster
import CoreLean.WilsonLoop.Proof.Axioms.CoreRetainedOperators
import CoreLean.WilsonLoop.Proof.Axioms.CoreStepUnitForm
import CoreLean.WilsonLoop.Proof.Axioms.CorePairCongr
import CoreLean.WilsonLoop.Proof.Axioms.CoreUnitCovariance
import CoreLean.WilsonLoop.Proof.Axioms.CoreStepLandauOperators
import CoreLean.WilsonLoop.Proof.Axioms.UpstreamGaugeCovariance
import CoreLean.WilsonLoop.Proof.Axioms.CoreOperatorCovariance
import CoreLean.WilsonLoop.Proof.Axioms.CorePolarisation
import CoreLean.WilsonLoop.Proof.Axioms.CoreZeroCoupling
import CoreLean.WilsonLoop.Proof.Axioms.CoreSymmetries
import CoreLean.WilsonLoop.Proof.Axioms.CoreOperation
import CoreLean.WilsonLoop.Proof.Axioms.CoreOneLoop
import CoreLean.WilsonLoop.Proof.Axioms.CoreStepCascade
import CoreLean.WilsonLoop.Proof.Axioms.ForMathlibRepresentation
import CoreLean.WilsonLoop.Proof.Axioms.CoreActivities
import CoreLean.WilsonLoop.Proof.Axioms.CoreOldTests
import CoreLean.WilsonLoop.Proof.Axioms.CoreOperationBox
import CoreLean.WilsonLoop.Proof.Axioms.CoreBoundaryChange
import CoreLean.WilsonLoop.Proof.Axioms.CoreStages
import CoreLean.WilsonLoop.Proof.Axioms.CoreWalks
import CoreLean.WilsonLoop.Proof.Axioms.ForMathlibPiLp
import CoreLean.WilsonLoop.Proof.Axioms.CoreSymbols

/-!
# Axioms used by the proof files

The statements which remain to be proved are
`CoreLean.WilsonLoop.exists_flowData_stepCoefficients_of_window`, the results of [WL] about the
coefficients at zero coupling (`Core/ZeroCoupling.lean`, and the two estimates of symbols
`CoreLean.WilsonLoop.exists_gaussianTotal_symbol_sub_le` and
`CoreLean.WilsonLoop.exists_gaussianTotal_symbol_sub_oneLoop_le` of `Core/OneLoopWindow.lean`, from
which the one-loop window `CoreLean.WilsonLoop.exists_abs_sum_zeroCouplingCoeff_sub_le` is proved)
and, off the path of the roots of
the minimiser branch, `CoreLean.WilsonLoop.exists_supportedCriticalGaugeInvariant` (the covariance
of criticality of `lem:problem-covariance` in the Core's form) and the invariance of the stages of
`𝐑` under the gauge fixings (`lem:stage-invariance`(i), (iii), `Core/StageInvariance.lean`).
The roots of the minimiser branch (Core, `thm:minimiser` with `thm:support`),
`CoreLean.WilsonLoop.exists_isCriticalOrbit` and `CoreLean.WilsonLoop.exists_isMinimalOrbit`, the
minimiser in the axial gauge, the covariance of
the boundary field of a step (Core, `lem:boundary-covariance`(i),
`CoreLean.WilsonLoop.Label.isRegularData_boundaryData_gauge` and
`CoreLean.WilsonLoop.Label.stepBoundaryField_gauge`), and the exact decomposition of the
Supplement (`S-prop:exact-decomposition`,
`CoreLean.WilsonLoop.IsLinearGaugeSetting.log_oneLoopFactor`) are proved.  The results guarded in
the files imported here are proved from the three standard axioms of Lean and Mathlib, except those
which rest on these statements (`CoreLean.WilsonLoop.exists_rgConstruction` and the consequences
of the open statements), whose guards record `sorryAx`.  Each `#guard_msgs` fails the build if the
list of axioms of the declaration changes.

The guards are split by layer, each file grouping them by the module which declares the result:

* `Proof/Axioms/ForMathlibAlgebra.lean`, `ForMathlibLinearAlgebra.lean`, `ForMathlibAnalysis.lean`,
  `ForMathlibAnalysisNormed.lean`, `ForMathlibMeasure.lean`, `ForMathlibProbability.lean`,
  `ForMathlibTopology.lean`: general lemmas (`ForMathlib/`), by Mathlib's top-level area
  (`Analysis/` in two files, the second for operators on inner product spaces, normed algebras,
  Gaussian integrals and limits);
* `Proof/Axioms/ForMathlibPiLp.lean`: the spaces `PiLp p (fun _ : ι ↦ W)`
  (`ForMathlib/Analysis/Normed/Lp/`): the single vectors, and the group of the signed
  permutations of the coordinates acting by linear isometries; the cubic lattices `2a ℤ^ι` of
  `ℝ^ι` and their fundamental cubes (`ForMathlib/Analysis/InnerProductSpace/CubicLattice.lean`);
* `Proof/Axioms/Lattice.lean`: lattice gauge fields (`Lattice/`);
* `Proof/Axioms/LatticeForms.lean`: forms on the lattice (`Lattice/Form1*`), and the
  configurations as forms with real analyticity from holomorphy (`Lattice/ConfigAnalytic.lean`);
* `Proof/Axioms/GaugeGroup.lean`: the gauge group and its representations (`GaugeGroup/`);
* `Proof/Axioms/GaugeGroupHaar.lean`: the density of the Haar measure in exponential
  coordinates (`lem:haar-density`, `GaugeGroup/HaarDensity.lean`);
* `Proof/Axioms/Loops.lean`: the geometry of loops (`Proof/`, [WL] §2–§3);
* `Proof/Axioms/CoreGeometry.lean`: the multiscale geometry of the Core (`Core/`);
* `Proof/Axioms/CoreSequences.lean`: the sequences of domains of the Core, the minimal sequences
  and their depth, and the supports;
* `Proof/Axioms/CoreAverages.lean`: the averages of the Core, their domains, locality and
  covariance;
* `Proof/Axioms/CoreVariational.lean`: the variational problems of the Core;
* `Proof/Axioms/CoreMinimiser.lean`: the minimal orbit of the Core (`thm:minimiser`,
  `thm:support`) and the nodes of its proof;
* `Proof/Axioms/CoreAxial.lean`: the axial gauge of the Core (`def:transports`,
  `def:axial-gauge`, `lem:axial-representative`) and the minimiser in the axial gauge;
* `Proof/Axioms/CoreMeanTransport.lean`: the mean transport rule of the Core (`def:group-mean`,
  `lem:group-mean`, `def:transports`);
* `Proof/Axioms/CoreBridges.lean`: bridges to upstream's multiscale lattices;
* `Proof/Axioms/CoreSupportBridges.lean`: bridges to upstream's supports, regular data and theorems
  on a support;
* `Proof/Axioms/CoreProblems.lean`: bridges to upstream's variational problems;
* `Proof/Axioms/CoreDensities.lean`: the densities of the Core and their expansions into terms;
* `Proof/Axioms/CoreTermState.lean`: the states of the terms of a density, the terms built
  from them, and the factor of a history;
* `Proof/Axioms/LatticeSymmetry.lean`: the symmetries of the lattice, their group structure and
  their action on the sites, the bonds and the gauge fields;
* `Proof/Axioms/CoreClasses.lean`: the classes of the terms of an effective action and their
  covariance under the symmetries of the lattice;
* `Proof/Axioms/CoreSymmetries.lean`: the symmetries of nested grids and the symmetry of the
  average (`lem:average`(i), (iv));
* `Proof/Axioms/CoreLabels.lean`: the labels of the Core and their formation: sets which a gap
  cannot split, the new label of the operation `𝐑`, the deviation tests of a step and their
  local version (`def:boundary-field`(v)), and the data with a history (`def:history`);
* `Proof/Axioms/CoreStep.lean`: the setting of a step of the Core and the average on the unit
  lattice (`def:step-setting`, `def:unit-average`);
* `Proof/Axioms/CoreUnitAverage.lean`: the average on the unit lattice at one bond
  (`lem:unit-average-bond`);
* `Proof/Axioms/CoreUnitAverageEstimates.lean`: the numbers, the hypothesis and the estimates (i),
  (ii), (iv) of `lem:unit-average-bond` near the trivial field;
* `Proof/Axioms/CoreUnitAverageReal.lean`: the closed real subspaces which the average on the unit
  lattice preserves, its reality and its statements on `𝔤^c` (`lem:unit-average-bond`(iv));
* `Proof/Axioms/CoreUnitFixedPoint.lean`: the fixed point `D̃` of the average on the unit lattice
  (`lem:unit-average-bond`(iii), (iv));
* `Proof/Axioms/CoreUnitBondBridge.lean`: upstream's objects of `lem:unit-average-bond`
  (`BondHyp`, `Ct`, `qc`, `Dt`, …) and ours on the unit lattice;
* `Proof/Axioms/CoreFluctuation.lean`: the fluctuation field of a step: the setting of the
  coordinates, the linearising transformation and the coordinates of the fluctuation
  (`def:coordinate-setting`, `prop:unit-linearising`, `lem:haar-density`,
  `thm:fluctuation-coordinates`), and the gauge fixing in the blocks (`def:gauge-fixing`,
  `lem:gauge-fixing`, `def:step-weights`);
* `Proof/Axioms/CoreBoundary.lean`: the localised sequences and the boundary fields of a step, of
  a label and of a formation (`def:localised-sequence`, `def:boundary-field`,
  `lem:boundary-covariance`, `def:other-terms`(ii));
* `Proof/Axioms/CoreBoundaryChange.lean`: the change of variables near the boundary of the new
  region (`def:boundary-field`(iv), the elementary parts of `prop:boundary-change`);
* `Proof/Axioms/CoreRetainedOperators.lean`: upstream's retained layer inverse and Dirichlet
  operators on the torus as its concrete operators (`def:landau-operators`), and its form of the
  unit lattice on the torus in the concrete operators (`def:unit-form`);
* `Proof/Axioms/CoreUnitCovariance.lean`: our covariance of the unit lattice and its Gaussian
  measure as upstream's matrices `GamC`, `GamR`, `covU` and measure `gaussU` (`def:unit-form`(iii));
* `Proof/Axioms/CoreComplexGaussian.lean`: the Gaussian measures with a complex form
  (`lem:complex-gaussian`) and the conditioning of a Gaussian measure (`lem:gaussian-conditioning`);
* `Proof/Axioms/CoreStepLandauOperators.lean`: upstream's `thm:landau-operators` at the fields of
  `𝔘(α)` of a step, on the old sequence regarded with the block size `M₁` (the proof of
  `thm:unit-lattice`), and the invariance of upstream's Landau-gauge operators and of the
  conclusion of `thm:landau-operators` under the block size;
* `Proof/Axioms/UpstreamGaugeCovariance.lean`: upstream's covariance of the operators of a sequence
  (`thm:propagators`(iii), `lem:average`(iii)), generalised to any averages and to the stabiliser
  of `𝔤^c`;
* `Proof/Axioms/CoreOperatorCovariance.lean`: the covariance of the averages `M^j`, `Q'`, `Q`,
  `𝖢^{(2)}` and of the operators of a pair (`thm:propagators`(iii), `def:landau-operators`), up to
  `H_1` and `(Q G_1 Q^*)^{-1} - 𝖺`;
* `Proof/Axioms/CoreOneLoop.lean`: the one-loop analysis of the coefficients at zero coupling
  (Supplement `S-sec:zero-coupling`): the exact decomposition of the one-loop factor into the
  functionals of the levels (`S-sec:exact-decomposition`) and its proof;
* `Proof/Axioms/CoreSymbols.lean`: the symbols of the one-loop analysis and their integrals
  (Supplement `S-sec:symbols`): the second-order vanishing of the symbols which annihilate the
  pure gauge fields (`S-lem:second-order-vanishing`), the bridges to upstream's momenta and
  signed permutations, the distance `d(q)` to `2π ℤ^d`, and the bounds on the one-loop integrals
  (`S-lem:one-loop-lipschitz`);
* `Proof/Axioms/CoreStages.lean`: the stages of the operation `𝐑` on small regions of large fields
  (Core `sec:preparatory`): the successive data, the localised configurations and the cascade, the
  tests and the gauge fixings of the stages, and their invariance;
* `Proof/Axioms/Cluster.lean`: hard-core gases, clusters, the cluster expansion and the densities
  of gases of weighted clusters (`Cluster/`);
* `Proof/Axioms/ProofConstruction.lean`: the parameters, the coupling flow, the construction and
  the reduction of the main theorem (`Proof/`);
* `Proof/Axioms/Proof.lean`: the rest of `Proof/`: the measures, the symmetries and reflection
  positivity, the averages, the holonomy of nearly flat fields and the test functions.

This module is the root of the proof folder: building it builds every file of the folder which
carries a guarded result.
-/
