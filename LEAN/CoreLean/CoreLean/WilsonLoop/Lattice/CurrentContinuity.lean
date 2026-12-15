import CoreLean.Hessian
import CoreLean.AverageHoloLogRel
import CoreLean.RelativeAverageG

/-!
# The curvature and `D^*_U` depend continuously on the configuration

The curvature `F(U)_{μν}(x) = a⁻² π Im U(∂p_{μν}(x))` of a configuration (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:current`(i)) is formed from the plaquette
variables, products of the values of `U` and of their inverses, by `Im W = (W - W⁻¹)/(2i)` and the
linear projection `π`; the difference `(D^*_U F)_μ = Σ_{ν ≠ μ} D^*_{U,ν} F_{νμ}`
(`def:differences`(ii)) is formed with `Ad` of the values of `U` and is linear in `F`.  Both depend
continuously on the configuration, with the product topology on `Config N n`, on every lattice and
at every complex spacing `a`; `D^*_U F` jointly in `(U, F)`.  The current `J(U) = D^*_U F(U)`
(`eq:current`) and its variants with a part of the plaquettes (upstream's
`RetainedVariational.supportCurrent`) are therefore continuous.

## Main statements

* `CoreLean.continuous_curv`: `U ↦ F(U)` is continuous.
* `CoreLean.continuous_Ds2`: `(U, F) ↦ D^*_U F` is continuous.

## Implementation notes

`CoreLean.WilsonLoop.continuous_current` (`Core/RegularFields.lean`) is the continuity of the
current at a bond along the gauge fields; it is the composite of these two with
`GField.continuous_toConfig`.

## References

* Core, `def:current`, `eq:current`, `def:differences`(ii), `eq:backward-difference`.
-/

noncomputable section

namespace CoreLean

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The curvature depends continuously on the configuration** (Core, `def:current`(i):
`F(U)_{μν}(x) = a⁻² π Im U(∂p_{μν}(x))`, formed from the plaquette variables, which are
continuous in `U` (`RetainedUnit.continuous_hol`)). -/
theorem continuous_curv [NeZero n] (a : ℂ) (hG : G.LieInput) :
    Continuous (curv a hG : Config N n → Form2 N n) := by
  refine continuous_pi fun μ ↦ continuous_pi fun ν ↦ continuous_pi fun x ↦ ?_
  have hp := RetainedUnit.continuous_hol (N := N) (plaqPath μ ν x)
  have him : Continuous fun U : Config N n ↦ imW (plaq U μ ν x) := by
    unfold imW plaq
    exact ((Units.continuous_val.comp hp).sub (Units.continuous_val.comp hp.inv)).const_smul
      (1 / (2 * Complex.I) : ℂ)
  exact ((RelativeAverage.piL hG).continuous.comp him).const_smul ((a ^ 2)⁻¹)

/-- **`D^*_U F` depends continuously on the configuration and the `2`-form** (Core,
`def:differences`(ii), `eq:backward-difference`: `(D^*_U F)_μ(x)` is a sum of
`a⁻¹ (Ad_{U(x, x - e_ν)} F_{νμ}(x - e_ν) - F_{νμ}(x))`). -/
theorem continuous_Ds2 (a : ℂ) :
    Continuous fun q : Config N n × Form2 N n ↦ Ds2 a q.1 q.2 := by
  refine continuous_pi fun μ ↦ continuous_pi fun x ↦ ?_
  simp only [Ds2]
  refine continuous_finsetSum _ fun ν _ ↦ ?_
  split_ifs
  · have hv : Continuous fun q : Config N n × Form2 N n ↦ q.1.val ⟨x, ν, false⟩ :=
      (RetainedUnit.continuous_val (N := N) ⟨x, ν, false⟩).comp continuous_fst
    have hF (y : Site n) : Continuous fun q : Config N n × Form2 N n ↦ q.2 ν μ y :=
      (continuous_apply y).comp ((continuous_apply μ).comp ((continuous_apply ν).comp
        continuous_snd))
    have hAd : Continuous fun q : Config N n × Form2 N n ↦
        Ad (q.1.val ⟨x, ν, false⟩) (q.2 ν μ (x - unit n ν)) :=
      ((Units.continuous_val.comp hv).mul (hF _)).mul (Units.continuous_coe_inv.comp hv)
    change Continuous fun q : Config N n × Form2 N n ↦
      a⁻¹ • (Ad (q.1.val ⟨x, ν, false⟩) (q.2 ν μ (x - unit n ν)) - q.2 ν μ x)
    exact (hAd.sub (hF x)).const_smul a⁻¹
  · exact continuous_const

end CoreLean
