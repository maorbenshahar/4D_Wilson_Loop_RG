module

public import CoreLean.WilsonLoop.Core.BoundaryFieldsAtPair
public import CoreLean.WilsonLoop.Core.ThirdExistsRunsMaps

/-!
# The numbers of the boundary fields at given configurations — Core, `prop:boundary-fields`

`MinimiserConstants.exists_boundary_fields` chooses the numbers of the three boundary fields with a
first configuration of its own.  The moves of `prop:membership-moves` use the configurations of
given maps, whose numbers the Core fixes before: `ϑ₁`, `ϑ₄`, `C'₃` and `C₂₈` of
`prop:first-configuration` and `prop:second-configuration` depend on `L` and `G` only, and the
numbers of `prop:boundary-fields` depend on them.  Here the numbers are chosen in this order.

## Main statements

* `MinimiserConstants.exists_boundary_fields_at`: the numbers of the three fields for a given box
  constant `R` and a given constant `K₁` of the first configuration.
* `MinimiserConstants.exists_boundary_fields_with_maps`: the numbers of the maps of the first two
  configurations, and then those of the three fields at these maps, `R = C'₃` and `K₁ = C₂₈`.

## References

* Core `prop:boundary-fields`, `prop:membership-moves`, `prop:first-configuration`,
  `prop:second-configuration`, `eq:move-smallness`, `eq:boundary-constants`.
-/

@[expose] public section

open Filter
open scoped NNReal

noncomputable section

namespace CoreLean.WilsonLoop.MinimiserConstants

open SmallFieldBlocks

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {r : ℝ}

/-- **The numbers of the three boundary fields at given configurations** (Core,
`prop:boundary-fields`): the bound `a₁` of the centres and the threshold of `M_c` are chosen first;
then, for every box constant `R ≥ 1` and every constant `K₁ ≥ 1` of the first configuration, the
thresholds `c₁`, `c₂`, `c₃` of the three fields and their coefficients `B`, such that the second
field has `eq:boundary-field-condition` at every first configuration with the constant `K₁`.  The
scales (`BoundaryFieldNumbers.HasScales`) may be taken below any further threshold `c₀`. -/
theorem exists_boundary_fields_at (hr : G.IsLogRadius r) (hG : G.LieInput)
    (W : LocalisationWalkConstants L) (K𝔳 : ℝ≥0) :
    ∃ a₁ > (0 : ℝ), ∀ᶠ eMc in atTop,
    ∀ {K : MinimiserConstants G r L} {ν : FlowNumbers} {c₉ B₈ : ℝ}, ν.a₀v = K.a₀v →
    K.IsFreeDataConstants hr hG eMc c₉ B₈ → ∀ {R : ℝ≥0} {K₁ : ℝ}, 1 ≤ R → 1 ≤ K₁ →
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ),
    ∀ C₂₄ KΛ C₄₀ C₄₁ Kα frame C₂₆ sources KE : ℝ≥0, 1 ≤ KE →
    ∃ B : BoundaryFieldNumbers, (B.B₈ : ℝ) = B₈ ∧ B.C₂₄ = C₂₄ ∧ B.K𝔳 = K𝔳 ∧
      B.KΛ = KΛ ∧ B.C₄₀ = C₄₀ ∧ B.C₄₁ = C₄₁ ∧ B.Kα = Kα ∧ B.frame = frame ∧
      B.C₂₆ = C₂₆ ∧ B.sources = sources ∧ 1 + 16 * (2 * 256 + (B.C₃ : ℝ)) * KE ≤ B.stages ∧
      1 ≤ B.C₃ ∧ max B.C₃ R ≤ B.C₃ * R ∧
      (∀ c₀ > (0 : ℝ), B.HasScales W R KE (min c₀ (min c₁ (min c₂ c₃)))) ∧
      K.SuppliesFirstBoundary hr hG eMc c₉ B₈ W c₁ B.C₃ B.C₃₆ ∧
      K.SuppliesSecondBoundaryAt hr hG W ν eMc B.C₂₄ a₁ c₂ K₁ B.K𝔟 B.C₃₇ ∧
      Label.SuppliesThirdBoundary G hG W K𝔳 B.C₃₈ B.C₃₉ c₃ eMc := by
  obtain ⟨a₁, ha₁, H₂⟩ := exists_second_boundary_at hr hG W
  obtain ⟨C₃₈, h38, C₃₉, h39, c₃, hc₃, H₃⟩ := Label.exists_third_boundary hG W K𝔳.coe_nonneg
  refine ⟨a₁, ha₁, ?_⟩
  filter_upwards [H₃] with eMc H₃
  intro K ν c₉ B₈ hν hc R K₁ hR hK₁
  obtain ⟨c₁, hc₁, C₃, hC₃, C₃₆, h36, H₁⟩ := hc.exists_first_boundary W
  obtain ⟨c₂, hc₂, K𝔟, hK𝔟, C₃₇, h37, H₂⟩ := H₂ hK₁
  refine ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, ?_⟩
  intro C₂₄ KΛ C₄₀ C₄₁ Kα frame C₂₆ sources KE hKE
  obtain ⟨B, hC₃', hB₈, h36', hb', h37', h38', h39', h24, h𝔳, hΛ, h40, h41, hα, hf, h26, hsr, hst,
    h1, hmax⟩ := BoundaryFieldNumbers.exists_of_constants hC₃ (zero_le_one.trans hc.one_le) h36 hK𝔟
      h37 h38 h39 C₂₄ K𝔳 KΛ C₄₀ C₄₁ Kα frame C₂₆ sources KE hR
  refine ⟨B, hB₈, h24, h𝔳, hΛ, h40, h41, hα, hf, h26, hsr, hst, h1, hmax,
    fun c₀ hc₀ ↦ B.hasScales W _ hKE (by positivity), ?_, ?_, ?_⟩
  · rw [hC₃', h36']; exact @H₁
  · rw [hb', h37']; exact H₂ hν
  · rw [h38', h39']; exact @H₃

/-- **The numbers of the boundary fields at the maps of the configurations** (Core,
`prop:boundary-fields`, `prop:membership-moves`), in the order of the Core: the bounds `a`, `a₁` of
the centres and the threshold of `M_c`; then the numbers `ϑ₁`, `ϑ₄`, `c`, `C'₃` and `C₂₈` of the
maps of the first two configurations (`MinimiserConstants.SuppliesConfigMaps`); then the thresholds
and the coefficients of the three fields, the second field at every first configuration with the
constant `C₂₈`, as the maps give it.  The scales are below all the thresholds. -/
theorem exists_boundary_fields_with_maps (hr : G.IsLogRadius r) (hG : G.LieInput)
    (W : LocalisationWalkConstants L) (K𝔳 : ℝ≥0) :
    ∃ a > (0 : ℝ), ∃ a₁ > (0 : ℝ), ∀ᶠ eMc in atTop,
    ∀ {K : MinimiserConstants G r L} {ν : FlowNumbers} {Kd : BackgroundFieldNumbers}
      {c₉ B₈ c₁₀ c₁₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {C₂₄ : ℝ≥0} {Cβ : ℝ → ℝ},
    K.IsMinimalOrbit hr hG → K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
    0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
    K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 < c₁₄ →
    K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
    K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
    K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
    ∃ ϑ₁ > (0 : ℝ), ∃ ϑ₄ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ R ≥ (1 : ℝ≥0), ∃ C₂₈ ≥ (1 : ℝ),
      K.SuppliesConfigMaps hr hG eMc ν Kd c₉ B₈ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg Cβ a ϑ₁ ϑ₄ c R C₂₈ ∧
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ),
    ∀ KΛ C₄₀ C₄₁ Kα frame C₂₆ sources KE : ℝ≥0, 1 ≤ KE →
    ∃ B : BoundaryFieldNumbers, (B.B₈ : ℝ) = B₈ ∧ B.C₂₄ = C₂₄ ∧ B.K𝔳 = K𝔳 ∧
      B.KΛ = KΛ ∧ B.C₄₀ = C₄₀ ∧ B.C₄₁ = C₄₁ ∧ B.Kα = Kα ∧ B.frame = frame ∧
      B.C₂₆ = C₂₆ ∧ B.sources = sources ∧ 1 + 16 * (2 * 256 + (B.C₃ : ℝ)) * KE ≤ B.stages ∧
      1 ≤ B.C₃ ∧ max B.C₃ R ≤ B.C₃ * R ∧
      B.HasScales W R KE
        (min (min (min ϑ₁ (min ϑ₄ ϑ)) (min c c₁₄)) (min c₁ (min c₂ c₃))) ∧
      K.SuppliesFirstBoundary hr hG eMc c₉ B₈ W c₁ B.C₃ B.C₃₆ ∧
      K.SuppliesSecondBoundaryAt hr hG W ν eMc B.C₂₄ a₁ c₂ C₂₈ B.K𝔟 B.C₃₇ ∧
      Label.SuppliesThirdBoundary G hG W K𝔳 B.C₃₈ B.C₃₉ c₃ eMc := by
  obtain ⟨a, ha, Hm⟩ := exists_suppliesConfigMaps (G := G) hr hG L
  obtain ⟨a₁, ha₁, H⟩ := exists_boundary_fields_at hr hG W K𝔳
  refine ⟨a, ha, a₁, ha₁, ?_⟩
  filter_upwards [H] with eMc H
  intro K ν Kd c₉ B₈ c₁₀ c₁₄ ϑcol ϑf ϑ Cl Cfl cg C₂₄ Cβ hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc h10 h14
    hbox hfl hl
  obtain ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c, hc₀, C₃', hC₃', C₂₈, hC₂₈, Hm⟩ :=
    Hm hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc h10 C₂₄.coe_nonneg hbox hfl hl
  obtain ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, H⟩ :=
    H hν₀ hc (R := ⟨C₃', zero_le_one.trans hC₃'⟩) hC₃' hC₂₈
  refine ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c, hc₀, ⟨C₃', zero_le_one.trans hC₃'⟩, hC₃', C₂₈, hC₂₈, @Hm,
    c₁, hc₁, c₂, hc₂, c₃, hc₃, ?_⟩
  intro KΛ C₄₀ C₄₁ Kα frame C₂₆ sources KE hKE
  obtain ⟨B, hB₈, h24, h𝔳, hΛ, h40, h41, hα, hf, h26, hsr, hst, h1, hmax, hsc, H⟩ :=
    H C₂₄ KΛ C₄₀ C₄₁ Kα frame C₂₆ sources KE hKE
  have hϑ := hl.pos
  exact ⟨B, hB₈, h24, h𝔳, hΛ, h40, h41, hα, hf, h26, hsr, hst, h1, hmax,
    hsc _ (by positivity), H⟩

end CoreLean.WilsonLoop.MinimiserConstants
