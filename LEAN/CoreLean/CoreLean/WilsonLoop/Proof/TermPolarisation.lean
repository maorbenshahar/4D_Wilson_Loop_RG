import CoreLean.WilsonLoop.Core.PolarisationConstants
import CoreLean.WilsonLoop.Proof.TermConstants

/-!
# The constants `C₉`, `δ₄` of the terms are those of Core `prop:polarisation`(i)

The constants of the terms (`TermConstants`) carry two numbers `C₉ ≥ 0` and `δ₄ > 0` with which
[WL] bounds the coefficient of the second family, `|β^c_{k+1}| ≤ C₉ C_δ E^c_{k+1}` (the proof of
`prop:coefficients`(i)).  They are the constants of Core `prop:polarisation`(i) for the families of
regular terms on the pairs of the constructions, of which the second family `𝐄^{(k+1)}_c` with the
bound `E^c_{k+1}` is one (Core `thm:collected-step`(i)).  This file states that property of the
constants (`TermConstants.HasPolarisationDecay`) and derives from it the decay of the kernel of the
second family and the bound of its coefficient.

## Main definitions

* `CoreLean.WilsonLoop.TermConstants.HasPolarisationDecay`: `C₉`, `δ₄` are constants of
  `prop:polarisation`(i) (`IsPolarisationConstants`) for the families of regular terms on the pairs
  `𝔓` of the constructions with the classes of families `𝒜` and the rate `κ` (`IsRegularAlong`,
  Core `def:derived-terms`), at the configurations `U(B)`.

## Main statements

* `TermConstants.HasPolarisationDecay.hasKernelDecay`: the kernel of a second family with the bound
  `E^c(g) = E^c_0 g^{κ₀ - 4}` decays as `C₉ E^c(g) e^{-δ₄|x|_∞}`.
* `TermConstants.HasPolarisationDecay.norm_torusMoment_le`: its coefficient has
  `|β(𝐄_c)| ≤ C₉ C_δ E^c(g)`, the bound of `RGConstruction.IsCollectedCoeff` (the proof of [WL]
  `prop:coefficients`(i)); `norm_minimalCoeff_le`: so at the minimal configurations
  `U_{n+1}(e^{iB})` of Core `def:polarisation`.
* `TermConstants.HasPolarisationDecay.isPolarisationConstants_isRegular`: the constants serve for
  the families of regular terms on larger spaces too (the first family of a step).

## Implementation notes

* The sets `𝔓_j(X)` and the classes of families of the constructions are still parameters of the
  densities (ledger #89), and the run data of the construction do not yet carry them, so the
  property is stated for given sets and classes; the construction of [WL] requires it of its
  constants once its second family is formed (ledger #2114).

## References

* Core `prop:polarisation`(i), `def:derived-terms`, `thm:collected-step`(i),
  `eq:collected-coefficient`.
* [WL] `app:constants`, stage 4; `prop:coefficients` and its proof.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace TermConstants

variable (T : TermConstants) {N n p : ℕ} [NeZero n] [NeZero p] {π c : CubeGrid n}
  {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput) {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (U : (Fin 4 × Site p → V) → Config N n)

/-- **`C₉` and `δ₄` of the constants of the terms are constants of Core `prop:polarisation`(i) for
the second family** ([WL] `app:constants`, stage 4; the proof of `prop:coefficients`(i)): every
family of regular terms on the pairs `𝔓` of the constructions, with the classes of families `𝒜`, a
bound `E₀` and the rate `κ` (`RegularFamily.IsRegularAlong`, Core `def:derived-terms`), has a
kernel at the configurations `U(B)` with the decay `‖Π_{μν}(x)‖ ≤ C₉ E₀ e^{-δ₄|x̃|_∞}`
(`IsPolarisationConstants`).  The second family `𝐄^{(k+1)}_c` of a step is such a family with the
bound `E^c_{k+1}` (Core `thm:collected-step`(i)); the configurations of the Core are the minimal
configurations `U_{k+1}(e^{iB})` (`RegularFamily.minimalCoeff`). -/
def HasPolarisationDecay (𝒜 : (X : Finset π.Idx) → Set (PolydiscFamily (PairOn N (π.unionSites X))))
    (𝔓 : PairSets N π) (κ : ℝ) : Prop :=
  IsPolarisationConstants a hG U
    (fun (E : RegularFamily N π c) E₀ ↦ E.IsRegularAlong G 𝒜 𝔓 E₀ κ) T.C₉ T.δ₄

namespace HasPolarisationDecay

variable {T a hG U} {𝒜 : (X : Finset π.Idx) → Set (PolydiscFamily (PairOn N (π.unionSites X)))}
  {𝔓 : PairSets N π} {κ : ℝ}

/-- **The kernel of the second family decays** (Core `prop:polarisation`(i) for the second family,
`thm:collected-step`(i)): a family on the pairs of the constructions with the bound
`E^c(g) = E^c_0 g^{κ₀ - 4}` has `‖Π_{μν}(x)‖ ≤ C₉ E^c(g) e^{-δ₄|x̃|_∞}`. -/
theorem hasKernelDecay (h : T.HasPolarisationDecay (c := c) a hG U 𝒜 𝔓 κ)
    {E : RegularFamily N π c} {g : ℝ} (hE : E.IsRegularAlong G 𝒜 𝔓 (T.Ec g) κ) :
    E.HasKernelDecay a hG U (T.C₉ * T.Ec g) T.δ₄ :=
  h E _ hE

/-- **The coefficient of the second family** (the proof of [WL] `prop:coefficients`(i):
`|β(𝐄^{(k+1)}_c)| ≤ C₉ C_δ E^c_{k+1}`): a family on the pairs of the constructions with the bound
`E^c(g)` has `|β(𝐄_c)| ≤ C₉ C_δ E^c(g)`, `C_δ = Σ_{y ∈ ℤ⁴} |y|_∞² e^{-δ₄|y|_∞}`
(`TermConstants.Cδ`).  This is the bound of `RGConstruction.IsCollectedCoeff`. -/
theorem norm_torusMoment_le (h : T.HasPolarisationDecay (c := c) a hG U 𝒜 𝔓 κ)
    {E : RegularFamily N π c} {g : ℝ} (hE : E.IsRegularAlong G 𝒜 𝔓 (T.Ec g) κ) :
    ‖E.torusMoment a hG U‖ ≤ T.C₉ * T.Cδ * T.Ec g := by
  rw [mul_right_comm]
  exact IsPolarisationConstants.norm_torusMoment_le h T.δ₄_pos hE

/-- **The constants serve for the families of regular terms** on spaces `𝔘` which contain the sets
`𝔓` (Core, the remark after `def:derived-terms`), such as the first family of a step. -/
theorem isPolarisationConstants_isRegular (h : T.HasPolarisationDecay (c := c) a hG U 𝒜 𝔓 κ)
    {𝔘 : PairSets N π} (h𝔓 : ∀ X, 𝔓 X ⊆ 𝔘 X) :
    IsPolarisationConstants a hG U
      (fun (E : RegularFamily N π c) E₀ ↦ E.IsRegular G 𝔘 E₀ κ) T.C₉ T.δ₄ :=
  IsPolarisationConstants.of_isRegularAlong h h𝔓

end HasPolarisationDecay

end TermConstants

/-! ### At the minimal configurations of the torus -/

namespace TermConstants.HasPolarisationDecay

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {a₀v a₁v : ℝ} {n : ℕ}
  {hn : n + 1 ≤ S.k} {a : ℂ} {π c : CubeGrid S.size} {T : TermConstants}
  {𝒜 : (X : Finset π.Idx) → Set (PolydiscFamily (PairOn N (π.unionSites X)))}
  {𝔓 : PairSets N π} {κ : ℝ}

omit [NeZero N] [NeZero R] in
/-- **The coefficient `β(𝐄_c)` of Core `def:polarisation` of the second family** (the proof of
[WL] `prop:coefficients`(i)): at the minimal configurations `U_{n+1}(e^{iB})` of the torus,
`|β(𝐄_c)| ≤ C₉ C_δ E^c(g)` for a family on the pairs of the constructions with the bound
`E^c(g)`. -/
theorem norm_minimalCoeff_le
    (h : T.HasPolarisationDecay (c := c) a hG (torusMovedMinimiser hr hG S e he R a₀v a₁v n hn) 𝒜
      𝔓 κ)
    {E : RegularFamily N π c} {g : ℝ} (hE : E.IsRegularAlong G 𝒜 𝔓 (T.Ec g) κ) :
    ‖E.minimalCoeff hr hG S e he R a₀v a₁v n hn a‖ ≤ T.C₉ * T.Cδ * T.Ec g :=
  h.norm_torusMoment_le hE

end TermConstants.HasPolarisationDecay

end WilsonLoop

end CoreLean
