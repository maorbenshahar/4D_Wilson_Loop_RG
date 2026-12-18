import CoreLean.WilsonLoop.Core.Minimiser
import CoreLean.WilsonLoop.Core.RegularFieldsMove
import CoreLean.WilsonLoop.Core.StepFunctional

/-!
# The minimal configuration of moved data on the torus — `thm:background-field`(ii), (iii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`) moves the minimal
configuration `U₀` of regular data `V₀` to that of the moved data `V_B = e^{iB}V₀`: for real `B`
with `‖B‖_∞ ≤ C_d ε₁`, the minimiser of `V_B` in the axial gauge of `U₀` is
`U(B) = (e^{ia₀𝓗(𝔟_B)}U₀)^{w_B}` (`eq:moved-minimiser`), with `w_B` a gauge transformation with
values in `G` and a form `𝓗(𝔟_B)` with values in `𝔤` bounded by
`‖𝓗‖_{∞,*} + ‖D^*D𝓗‖_{∞,(-3)} ≤ B₆‖B‖_∞` (`eq:background-bounds`).

This file states the consequence of the theorem for the minimal configurations `U_p(W)` of the
torus (`torusBackground`), on which the fluctuation integrals of the steps are read: on the torus
sequence of the order `p` every site lies in the layer `p`, of the spacing `a_p`, so that the bound
of `𝓗` is `MoveBound` with the spacing `a_p`, and any two minimal configurations of the same data
lie in one orbit of the gauge transformations (`thm:minimiser`(ii)).

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_torusBackground_move_eq_gauge`
  (sorried): `U_p(e^{iB}W) = (e^{ia₀𝓗}U_p(W))^w` with `𝓗` of the size `B₆‖B‖_∞` in the units of
  `a_p`.

## Implementation notes

* **The route.**  The theorem is proved on upstream's sequences
  (`CoreLean.RetainedVariational.exists_backgroundField`, `Core/BackgroundField.lean`).  The
  statement here asks for the bridge: the torus sequence as upstream's `SeqDom`
  (`DomainSeq.toSeqDom`, `Core/SeqDomBridge.lean`), its regular data
  (`Core/RegularDataBridge.lean`), the identification of the base of upstream's theorem
  (`RetainedVariational.IsBackgroundBase`) with the minimal configurations of
  `MinimiserConstants.IsMinimalOrbit` (the orbit of `thm:minimiser`(ii) absorbing the difference of
  the constants and of the axial gauges), and the bound of upstream's norm
  (`RetainedVariational.backgroundFieldNorm`, `Core/BackgroundFieldNorm.lean`) as `MoveBound`.
* **The constants.**  As in the Core, `B₆` and the threshold depend on `L` and `G` (and the
  logarithm radius `r` through the numbers `K`) only, not on the scales.

## References

* Core `thm:background-field`(ii), (iii), `eq:moved-minimiser`, `eq:background-bounds`,
  `thm:minimiser`(ii), `def:norms`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}

namespace MinimiserConstants

/-- **The minimal configuration of moved data on the torus** (Core, `thm:background-field`(ii),
(iii), `eq:moved-minimiser`, `eq:background-bounds`, with `thm:minimiser`(ii)): at numbers `K` at
which `thm:minimiser` holds, for a connected group, there are numbers `B₆ > 0` and `c > 0` such
that for every torus sequence of an order `p` which fits `K`, every field `W` of `T^{(p)}` whose
data are regular with a constant `ε ≤ c`, and every move `B` with values in `𝔤` and `‖B‖_∞ ≤ c`,
the minimal configuration `U_p(e^{iB}W)` of the moved data is a gauge transform of
`e^{ia₀𝓗}U_p(W)`, for a form `𝓗` with values in `𝔤` of the size `B₆‖B‖_∞` at `U_p(W)` in the
units of `a_p` (`MoveBound`: `a_p|𝓗| ≤ B₆‖B‖_∞`, `a_p²|∇𝓗| ≤ B₆‖B‖_∞` and
`a_p³|D^*D𝓗| ≤ B₆‖B‖_∞`).

**Open.**  The Core's (iii) gives `U(B) = (e^{ia₀𝓗(𝔟_B)}U₀)^{w_B}` for `V₀` regular with `ε₁`,
`C'_d ε₁ ≤ a^v_1` and `‖B‖_∞ ≤ C_d ε₁`, taking `ε₁ = max {ε, ‖B‖_∞/C_d}`; the threshold `c` is
small enough depending on `K` (the Core reduces `a^v_1` in `thm:background-field`, and `c` is
small against `K.a₀v` and `K.B₃`).  `U(B)` is the minimiser of `V_B` in the axial gauge of `U₀`,
in the orbit of `U_p(e^{iB}W)` by `thm:minimiser`(ii); its proof on upstream's sequences is
`CoreLean.RetainedVariational.exists_backgroundField`, and the bridge is described in the module
docstring.  The statement assumes only `K.Fits`, whereas `cor:minimiser-regular` asks
`M ≥ L R₂ M₁` and `R ≥ 27`, and `exists_backgroundField` asks `R ≥ 27` and `M ≥ M_c`: the bridge
will need these conditions, or a reblocking of the sequence. -/
theorem IsMinimalOrbit.exists_torusBackground_move_eq_gauge [ConnectedSpace G.carrier]
    {K : MinimiserConstants G r L} (h : K.IsMinimalOrbit hr hG) :
    ∃ B₆ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      {p : ℕ} (hp : p ≤ S.k), K.Fits (DomainSeq.torus S e he R p hp) →
      ∀ {W : GField G (S.cellNum p)} {ε : ℝ}, ε ≤ c →
      IsRegularData hr (DomainSeq.torus S e he R p hp) Finset.univ (Data.ofLayer p W) ε →
      ∀ (B : Form1 N (S.cellNum p)) (hB : ∀ μ x, B μ x ∈ G.lie), ‖B‖ ≤ c →
      ∃ (H : Form1 N S.size) (hH : ∀ μ x, H μ x ∈ G.lie),
        MoveBound (S.spacing 0 : ℂ) (torusBackground hr hG S e he R K.a₀v K.a₁v p hp W).toConfig
          H (S.spacing p) (B₆ * ‖B‖) ∧
        ∃ w : Site S.size → G.carrier,
          torusBackground hr hG S e he R K.a₀v K.a₁v p hp (W.move B hB) =
            ((torusBackground hr hG S e he R K.a₀v K.a₁v p hp W).move
              ((S.spacing 0 : ℂ) • H) (smul_mem_lie_of_forall hH _)).gauge w :=
  sorry

end MinimiserConstants

end CoreLean.WilsonLoop
