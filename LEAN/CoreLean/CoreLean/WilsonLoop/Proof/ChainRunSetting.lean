module

public import CoreLean.WilsonLoop.Proof.ConditionalWord

/-!
# A chain run on a tube setting, and the fields of the terms of its densities

The statements along the run of the construction ([WL] `def:construction`, `thm:inductive-step`)
quantify over a tube, a cutoff `K`, a chain run of the tube and the cutoff (`ChainRun`), a tube
setting of the tube and the cutoff, and ask that the history of the run be a history of the tube
whose steps carry the numbers of the run (`IsStepNumbers`).  The statements about the terms of the
densities `ϱ^h_n` of the run then quantify over a step `1 ≤ n ≤ k`, a term and a field of its
support.  This file bundles these data.

## Main definitions

* `CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting`: a chain run on a tube setting of its
  tube and cutoff, along a history of the tube with the step numbers of the run.
* `ChainRunSetting.density`: the density `ϱ^h_n` of the run (`TubeSetting.historyDensity`).
* `ChainRunSetting.IsFlow`: the run is along a flow (`historyCoeff = 0`).
* `ChainRunSetting.TermField`: a field of the support of a term of `ϱ^h_n`, `1 ≤ n ≤ k`, at which
  its integrand does not vanish; `TermField.term`, `TermField.backgroundConfig`.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `def:construction`,
  `thm:inductive-step`, `sec:carried-complex`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace ParameterConstants

variable {L : ℕ} (PC : ParameterConstants L) (G : GaugeGroup N) [CompactSpace G.carrier] [NeZero N]

/-- **A chain run on a tube setting** ([WL] `def:construction`, `thm:inductive-step`): a chain run
`run` of a tube and a cutoff `K` (`ChainRun`), a tube setting of the tube and the cutoff, such that
the history of the run is a history of the tube (`Tube.IsHistory`) whose steps carry the numbers of
the run (`RunData.IsStepNumbers`).  These are the standing hypotheses of the statements along the
run. -/
structure ChainRunSetting where
  /-- The tube. -/
  tube : Tube PC.toTubeClass
  /-- The cutoff. -/
  K : ℕ
  /-- The chain run of the tube and the cutoff. -/
  run : PC.ChainRun G tube K
  /-- The tube setting. -/
  setting : PC.TubeSetting
  /-- The tube setting is one of the tube and the cutoff. -/
  setting_eq : setting.tube = tube ∧ setting.K = K
  /-- The history of the run is a history of the tube. -/
  isHistory : setting.tube.IsHistory setting.K setting.k run.x
  /-- The steps of the history carry the numbers of the run. -/
  isStepNumbers : ∀ j < setting.k,
    (run.runData ⟨setting, setting_eq⟩).IsStepNumbers (setting.parameterSystem run.x).coupling j

namespace ChainRunSetting

variable {PC G} (Z : PC.ChainRunSetting G)

/-- The run data on the tube setting. -/
def runData : RunData Z.setting.cubeSystem G :=
  Z.run.runData ⟨Z.setting, Z.setting_eq⟩

/-- The density `ϱ^h_n` of the run at the order `n ≤ k` (`TubeSetting.historyDensity`). -/
def density (n : ℕ) (hn : n ≤ Z.setting.k) : Density Z.setting.cubeSystem G n :=
  Z.setting.historyDensity Z.runData Z.run.β Z.run.x n hn

/-- The run is along a flow: the coefficients `β` vanish along its history before the order `k`
(`TubeSetting.historyCoeff`). -/
def IsFlow : Prop :=
  ∀ j < Z.setting.k, TubeSetting.historyCoeff Z.run.β Z.run.x j = 0

/-- **A field of the support of a term of `ϱ^h_n`** of the run, for a step `1 ≤ n ≤ k`: a term of
the density and a field at which its integrand does not vanish. -/
structure TermField where
  /-- The order of the density. -/
  n : ℕ
  /-- The order is at most `k`. -/
  n_le : n ≤ Z.setting.k
  /-- The order is at least `1`. -/
  one_le : 1 ≤ n
  /-- The index of the term. -/
  i : (Z.density n n_le).Index
  /-- The field. -/
  y : ((Z.density n n_le).term i).Field
  /-- The integrand of the term does not vanish at the field. -/
  integrand_ne_zero : ((Z.density n n_le).term i).integrand y ≠ 0

namespace TermField

variable {Z} (z : Z.TermField)

/-- The term of the field. -/
def term : CoreTerm Z.setting.cubeSystem G z.n :=
  (Z.density z.n z.n_le).term z.i

/-- The background of the term at the field, on the torus. -/
def backgroundConfig : Config N Z.setting.cubeSystem.size :=
  z.term.backgroundConfig z.y

/-- The background of a term is a gauge field with values in `G`. -/
theorem isGField_backgroundConfig : LatticeKappa.IsGField G z.backgroundConfig :=
  z.term.isGField_backgroundConfig z.y

end TermField

end ChainRunSetting

end ParameterConstants

end WilsonLoop

end CoreLean
