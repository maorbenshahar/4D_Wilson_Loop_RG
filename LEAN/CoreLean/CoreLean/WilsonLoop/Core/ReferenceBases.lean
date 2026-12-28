module

public import CoreLean.WilsonLoop.Core.BoxPairHolomorphic
public import CoreLean.WilsonLoop.Core.CentredMinimiserReal
public import CoreLean.WilsonLoop.Core.ComplexMinimiserDefined
public import CoreLean.WilsonLoop.Core.DomainComplexAverages
public import CoreLean.WilsonLoop.Core.MovedConfigAverages
public import CoreLean.WilsonLoop.Core.ReferenceBaseForm
public import CoreLean.WilsonLoop.Core.ReferenceGauge
public import CoreLean.WilsonLoop.Core.RootBase

/-!
# The moved minimiser as a transform of the localised minimiser

Let `W_B = e^{ia₀𝓗(𝔟_B)}U` be the moved minimiser of Core `thm:background-field` at the rows `B`,
`D'` a sequence with smaller domains on `Y'`, and `g₀(x) = w_B(x)⁻¹w_B(x')`, `x'` the block centre
of `x` in `D'`.  Core `lem:reference-field`(ii) states that `W_B = U_{Y'}(𝖵_{W_B})^{g₀}`, where
`U_{Y'}(𝖵_{W_B})` is the localised minimiser at the averages of `W_B`, and that `g₀` is
small and holomorphic in `B`.

## Main statements

* `DomainSeq.IsSupportBackgroundBase.exists_eq_gauge_axialMinimiser_averages`: at real rows
  `W_B = F^{g₀}`, with a gauge field `F` which is on `Y'` minimal for its own averages.
* `DomainSeq.IsRegularCentre.eqOnBondsIn_gauge_minimiserAt`: hence the identity at real rows.
* `DomainSeq.IsSupportBackgroundBase.exists_centreGauge_near`: `‖g₀(x) - 1‖ ≤ C B₆‖B‖`, also at
  complex rows.
* `DomainSeq.MinimiserUniquenessHyp.exists_eq_gauge_averages`: the same for every configuration
  which a gauge transformation takes to a minimal one.
* `DomainSeq.IsSupportBackgroundBase.exists_isMinimiserAtDefined_expMul`: the minimiser at the
  averages of a small complex move of a regular field is defined.
* `DomainSeq.eqOnBondsIn_gauge_minimiserAt_of_analyticOnNhd`: the identity extends from the real
  parameters of a holomorphic family.
* `DomainSeq.IsSupportBackgroundBase.exists_isMinimiserAtDefined`: the averages of `W_B` and the
  localised minimiser at them are defined at small complex rows.
* `DomainSeq.IsSupportBackgroundBase.eqOnBondsIn_gauge_minimiserAt`: the identity at complex rows.
* `DomainSeq.IsSupportBackgroundBase.exists_eqOnBondsIn_gauge_minimiserAt`: the identity at real
  rows, about any regular centre, from the smallness of the rows.
* **`MinimiserConstants.exists_hasReferenceBases`: `lem:reference-field`(ii)**, in the form
  `MinimiserConstants.HasReferenceBases` which `lem:root-base` uses.

## Implementation notes

The Core takes the transformation `g₀` from `lem:complex-minimisers`(iii).  Here only the real case
of that lemma is needed: it follows from the uniqueness of the minimal configuration in the axial
gauge.  The identity then extends to the complex rows, as both sides are holomorphic
on the polydisc (`eqOn_rowPolydiscC_of_eqOn_rowPolydisc`).

## References

* Core `lem:reference-field`(ii), `thm:background-field`, `prop:comparison`(i),
  `lem:two-minimisers`(i), `lem:average-domain`(ii), `lem:gauged-bound`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SmallFieldBlocks SupportField RetainedVariational SequenceIndex PairConcrete WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace DomainSeq

/-! ### The background field at a site -/

section Site

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {hG : G.LieInput} {a₀v ρ B₆ : ℝ} {V : Data G S} {U : GField G S.size}
  {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

/-- **The bound of `eq:background-bounds` at a site**, in the unit of the layer of the site. -/
theorem IsSupportBackgroundBase.spacingAt_mul_norm_backgroundForm_le
    (h : D.IsSupportBackgroundBase hG W a₀v V U ρ B₆) (hB : B ∈ rowPolydiscC G _ ρ) (μ : Fin 4)
    (x : Site S.size) :
    D.spacingAt x * ‖D.backgroundForm hG W V U ρ B₆ B μ x‖ ≤ B₆ * ‖B‖ := by
  have hx := (D.spacingAt_eq_vectorBlockSpacing x).le
  rw [← Form1.cast_apply_cast D.size_eq_N0 (D.backgroundForm hG W V U ρ B₆ B),
    cast_backgroundForm]
  exact (mul_norm_le_backgroundFieldNorm (V := U.toConfig.cast D.size_eq_N0) hx μ).trans
    (h.isLandauFamilyOn_supportBackgroundField.complex _ hB).backgroundFieldNorm_le

end Site

variable [CompactSpace G.carrier]

/-! ### Real rows -/

/-- **A configuration which is gauge equivalent to a minimal one, with its averages, on a smaller
support** (Core `lem:reference-field`(ii), `lem:frame-base`(ii) at real parameters;
`prop:comparison`(i), `lem:two-minimisers`(i), `lem:average`(iii)): there is `c > 0`, depending on
`G`, `r_G` and `L` only, with the following property.  Let `M^u` be on `W` the minimal configuration
of `D` in the axial gauge for regular data, regular with a constant `α ≤ c`, `2L²α ≤ a^v_1`, and
`D'` a sequence with smaller domains on `Y ⊆ W`.  With `g(x) = u(x)⁻¹u(x')`, `x'` the block centre
of `x` in `D'`, `M = F^g` for a gauge field `F` which is on `Y` the minimal configuration of `D'` in
the axial gauge for its own averages.  These are regular, and on the layers of `D'` they are the
holomorphic averages of `M`. -/
theorem MinimiserUniquenessHyp.exists_eq_gauge_averages {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      {D : DomainSeq S e he R} {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ},
      D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃ → D.HasCollar W →
      ∀ {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] {D' : DomainSeq S e' he' R'}
      {Y : Finset (Site S.size)}, D'.MinimiserUniquenessHyp hr Y hG a₀v a₁v B₃ →
      D'.HasCollar Y → Y ⊆ W → (∀ j, D'.Ω j ⊆ D.Ω j) →
      ∀ {V : Data G S} {α : ℝ}, 0 ≤ α → α ≤ c → 2 * ((L : ℝ) ^ 2 * α) ≤ a₁v →
      IsRegularData hr D W V a₁v → ∀ {M : GField G S.size} {u : Site S.size → G.carrier},
      restrict W (M.gauge u) = axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V →
      restrict W (M.gauge u) ∈ regularFields D W hG α →
      ∃ F : GField G S.size, F.gauge (D'.centreGauge u) = M ∧
        IsRegularData hr D' Y (Data.averages hr F) a₁v ∧
        restrict Y F = axialMinimiser hr D' Y hG (TransportRule.mean S hr hG) a₀v a₁v
          (Data.averages hr F) ∧
        ∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y →
          S.complexAverages M.toConfig i b.1 b.2 = Data.averages hr F i b.1 b.2 := by
  obtain ⟨c₂, hc₂, h₂⟩ := DomainSeq.HasSmallPlaquettesOn.exists_complexAverages_eq_averages hr L
  rcases Nat.eq_zero_or_pos L with hL | hL
  · exact ⟨1, one_pos, fun {S} hS ↦ absurd S.L_pos (by omega)⟩
  have hc₃ : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos hL
  have hL2 : 0 < (L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 hL) 2
  refine ⟨min (c₂ / (L : ℝ) ^ 2) (regAvgSmallConst G r L / (L : ℝ) ^ 2), by positivity, ?_⟩
  intro S hS e he R _ D W a₀v a₁v B₃ H hW e' he' R' _ D' Y H' hY hYW hΩ V α hα hαc hαa hV M u hMu
    hreg'
  subst hS
  obtain ⟨hαc₂, hαc₃⟩ := le_min_iff.1 hαc
  rw [le_div_iff₀ hL2] at hαc₂ hαc₃
  have hsmall : D.HasSmallPlaquettesOn W (M.gauge u) α := .of_restrict_mem_regularFields hα hreg'
  have hreg : IsRegularData hr D' Y (Data.averages hr (M.gauge u)) a₁v :=
    (hsmall.isRegularData_averages hr H'.two_mul_L_le hΩ hYW hY hα (by linarith)).mono hαa
  obtain ⟨hF, hFmin⟩ := H.restrict_gauge_centreGauge hW H' hY hYW hΩ hV hMu hreg
  refine ⟨M.gauge (D'.centreGauge u)⁻¹, ?_, hF, hFmin, fun i hi b hb hbY ↦ ?_⟩
  · rw [GField.gauge_gauge, mul_inv_cancel, GField.gauge_one]
  · have hbY' := Scales.mem_bondsWithin.1 hbY
    rw [averages_gauge_apply_of_mem_layerBonds M (fun x ↦ by simp) hb]
    refine h₂ rfl H'.two_mul_L_le (X := Y) hα hαc₂ (fun j hj x μ ν hx ↦ ?_) i hi b hb
      (H'.containsLayerBlocks i hi b hb hbY'.1 hbY'.2)
    rw [← plaqDev_gauge M u]
    exact hsmall.mono hΩ hYW j hj x μ ν hx

/-- **The moved minimiser at real rows on a smaller support** (Core `lem:reference-field`(ii), the
part of the proof with `B` in `𝔤`; `prop:comparison`(i), `lem:two-minimisers`(i),
`lem:average`(iii)): there are numbers `c > 0` and `C ≥ 1`, depending on `G`, `r_G` and `L` only,
with the following property.  Let `U` be the minimal configuration of `D` on a support `W` in the
axial gauge for data regular with a small constant `ε₁`, and `D'` a sequence with smaller domains
on `Y ⊆ W`.  For real rows `B` with `2‖B‖ ≤ ε₁`, let `W_B = e^{ia₀𝓗(𝔟_B)}U` and
`g₀(x) = w_B(x)⁻¹w_B(x')`, `x'` the block centre of `x` in `D'`.  Then `W_B = F^{g₀}` with a gauge
field `F` which is on `Y` the minimal configuration of `D'` in the axial gauge for its own
averages.  These are regular, and on the layers of `D'` they are the holomorphic averages of
`W_B`. -/
theorem IsSupportBackgroundBase.exists_eq_gauge_axialMinimiser_averages {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] {D : DomainSeq S e he R} {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}
      (W : D.Support eM₁ heM₁ R₂), 1 ≤ eM₁ → 5 < R₂ → ∀ {a₀v a₁v B₃ : ℝ},
      D.MinimiserUniquenessHyp hr W.sites hG a₀v a₁v B₃ → D.HasCollar W.sites →
      ∀ {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] {D' : DomainSeq S e' he' R'}
      {Y : Finset (Site S.size)}, D'.MinimiserUniquenessHyp hr Y hG a₀v a₁v B₃ →
      D'.HasCollar Y → Y ⊆ W.sites → (∀ j, D'.Ω j ⊆ D.Ω j) →
      ∀ {V : Data G S} {U : GField G S.size} {ρ B₆ ε₁ : ℝ}, 0 ≤ B₃ → 0 ≤ ε₁ → ε₁ ≤ c →
      B₃ * ε₁ ≤ c → C * ε₁ ≤ a₁v → C * (B₃ * ε₁) ≤ a₁v → IsRegularData hr D W.sites V ε₁ →
      restrict W.sites U =
        axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) a₀v a₁v V →
      D.IsSupportBackgroundBase hG W.sites a₀v V U ρ B₆ →
      ∀ {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}, B ∈ rowPolydisc G _ ρ →
      2 * ‖B‖ ≤ ε₁ → ∃ (F : GField G S.size) (g : Site S.size → G.carrier),
        (F.gauge g).toConfig =
          expMul (S.spacing 0 : ℂ) (D.backgroundForm hG W.sites V U ρ B₆ B) U.toConfig ∧
        (∀ x, (g x : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
          D'.centreGauge (D.moveGauge (D.backgroundForm hG W.sites V U ρ B₆ B) U.toConfig) x) ∧
        IsRegularData hr D' Y (Data.averages hr F) a₁v ∧
        restrict Y F = axialMinimiser hr D' Y hG (TransportRule.mean S hr hG) a₀v a₁v
          (Data.averages hr F) ∧
        ∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y →
          S.complexAverages (expMul (S.spacing 0 : ℂ) (D.backgroundForm hG W.sites V U ρ B₆ B)
            U.toConfig) i b.1 b.2 = Data.averages hr F i b.1 b.2 := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ :=
    IsSupportBackgroundBase.exists_gauge_moveGauge_eq_axialMinimiser hr hG L
  obtain ⟨c₂, hc₂, h₂⟩ := MinimiserUniquenessHyp.exists_eq_gauge_averages (G := G) hr hG L
  rcases Nat.eq_zero_or_pos L with hL | hL
  · exact ⟨1, 1, one_pos, le_rfl, fun {S} hS ↦ absurd S.L_pos (by omega)⟩
  have hL2 : 1 ≤ (L : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hL)
  have hKC : C₁ ≤ 2 * ((L : ℝ) ^ 2 * C₁) := by nlinarith
  refine ⟨min c₁ (c₂ / C₁), 2 * ((L : ℝ) ^ 2 * C₁), by positivity, hC₁.trans hKC, ?_⟩
  intro S hS e he R _ D eM₁ heM₁ R₂ W heM hR₂ a₀v a₁v B₃ H hW e' he' R' _ D' Y H' hY hYW hΩ V U ρ
    B₆ ε₁ hB₃ hε hεc hBc hCε hCB hV hU h B hB hBε
  have hC₁ε : C₁ * ε₁ ≤ a₁v := (mul_le_mul_of_nonneg_right hKC hε).trans hCε
  obtain ⟨V', M, u, hV', hM, hu, hMu⟩ := h₁ hS W heM hR₂ H hW hε (hεc.trans (min_le_left _ _))
    hC₁ε hV hU h hB hBε
  have hBc₂ := (le_div_iff₀ (by positivity)).1 (hBc.trans (min_le_right _ _))
  obtain ⟨F, hFM, hF, hFmin, hav⟩ := h₂ hS H hW H' hY hYW hΩ (α := B₃ * (C₁ * ε₁)) (by positivity)
    (by linarith) (by linarith) (hV'.mono hC₁ε) hMu
    (hMu ▸ H.axialMinimiser_mem_regularFields _ (by positivity) hC₁ε hV')
  refine ⟨F, D'.centreGauge u, by rw [hFM, hM], fun x ↦ ?_, hF, hFmin, hM ▸ hav⟩
  simp [centreGauge, hu]

/-- **The moved minimiser is a transform of the localised minimiser at its averages, at real rows**
(Core `lem:reference-field`(ii); the case of real data of `lem:complex-minimisers`(iii)): for a
field `F` as in `exists_eq_gauge_axialMinimiser_averages`, `F^g` is on `Y` the transform by `g` of
the minimiser about a regular centre at the averages of `F^g`, where this is defined. -/
theorem IsRegularCentre.eqOnBondsIn_gauge_minimiserAt {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
    [NeZero R] {D : DomainSeq S e he R} {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Y : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ} {Z : MinimiserCentre G S}
    (hZ : D.IsRegularCentre hr hG Y a₀v a₁v Z) (H : D.MinimiserUniquenessHyp hr Y hG a₀v a₁v B₃)
    (hY : D.HasCollar Y) {F : GField G S.size} {g : Site S.size → G.carrier}
    (hF : IsRegularData hr D Y (Data.averages hr F) a₁v)
    (hFmin : restrict Y F =
      axialMinimiser hr D Y hG (TransportRule.mean S hr hG) a₀v a₁v (Data.averages hr F))
    (hav : ∀ i hi, ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi Y →
      S.complexAverages (F.gauge g).toConfig i b.1 b.2 = Data.averages hr F i b.1 b.2)
    (hdef : D.IsMinimiserAtDefined hG Y a₀v Z (S.complexAverages (F.gauge g).toConfig)) :
    EqOnBondsIn Y (F.gauge g).toConfig
      ((D.minimiserAt hG Y Z (S.complexAverages (F.gauge g).toConfig)).gauge
        fun x ↦ (g x : GLN)) := by
  obtain ⟨c, hc, hcF⟩ := hZ.exists_centredMinimiser_eq H hY hav hF hdef
  change D.minimiserAt hG Y Z _ = _ at hc
  rw [hc]
  intro b hb
  have := congrFun (hcF.trans hFmin.symm) ⟨b, hb⟩
  have h' : c b.1 b.2 = F b.1 b.2 := this
  change ((g b.2 * F b.1 b.2 * (g (b.2 + unit _ b.1))⁻¹ : G.carrier) : GLN) =
    (g b.2 : GLN) * (c b.1 b.2 : GLN) * (g (b.2 + unit _ b.1) : GLN)⁻¹
  rw [h']
  rfl

/-- **The identity `W_B = U_{Y'}(𝖵_{W_B})^{g₀}` at the real rows** (Core `lem:reference-field`(ii),
the part of the proof with `B` in `𝔤`; `lem:layer-representative`, "The transformation"): with the
numbers of `exists_eq_gauge_axialMinimiser_averages`, for the minimiser about any regular centre on
`Y`, where it is defined.  Here `g₀(x) = w_B(x)⁻¹w_B(x')`. -/
theorem IsSupportBackgroundBase.exists_eqOnBondsIn_gauge_minimiserAt {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] {D : DomainSeq S e he R} {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}
      (W : D.Support eM₁ heM₁ R₂), 1 ≤ eM₁ → 5 < R₂ → ∀ {a₀v a₁v B₃ : ℝ},
      D.MinimiserUniquenessHyp hr W.sites hG a₀v a₁v B₃ → D.HasCollar W.sites →
      ∀ {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] {D' : DomainSeq S e' he' R'}
      {Y : Finset (Site S.size)}, D'.MinimiserUniquenessHyp hr Y hG a₀v a₁v B₃ →
      D'.HasCollar Y → Y ⊆ W.sites → (∀ j, D'.Ω j ⊆ D.Ω j) →
      ∀ {V : Data G S} {U : GField G S.size} {ρ B₆ ε₁ : ℝ}, 0 ≤ B₃ → 0 ≤ ε₁ → ε₁ ≤ c →
      B₃ * ε₁ ≤ c → C * ε₁ ≤ a₁v → C * (B₃ * ε₁) ≤ a₁v → IsRegularData hr D W.sites V ε₁ →
      restrict W.sites U =
        axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) a₀v a₁v V →
      D.IsSupportBackgroundBase hG W.sites a₀v V U ρ B₆ →
      ∀ {Z : MinimiserCentre G S}, D'.IsRegularCentre hr hG Y a₀v a₁v Z →
      ∀ {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}, B ∈ rowPolydisc G _ ρ →
      2 * ‖B‖ ≤ ε₁ → D'.IsMinimiserAtDefined hG Y a₀v Z (S.complexAverages
        (expMul (S.spacing 0 : ℂ) (D.backgroundForm hG W.sites V U ρ B₆ B) U.toConfig)) →
      EqOnBondsIn Y (expMul (S.spacing 0 : ℂ) (D.backgroundForm hG W.sites V U ρ B₆ B) U.toConfig)
        ((D'.minimiserAt hG Y Z (S.complexAverages (expMul (S.spacing 0 : ℂ)
          (D.backgroundForm hG W.sites V U ρ B₆ B) U.toConfig))).gauge
        (D'.centreGauge (D.moveGauge (D.backgroundForm hG W.sites V U ρ B₆ B) U.toConfig))) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_eq_gauge_axialMinimiser_averages (G := G) hr hG L
  refine ⟨c, C, hc, hC, ?_⟩
  intro S hS e he R _ D eM₁ heM₁ R₂ W heM hR₂ a₀v a₁v B₃ H hW e' he' R' _ D' Y H' hY hYW hΩ V U ρ
    B₆ ε₁ hB₃ hε hεc hBc hCε hCB hV hU hbase Z hZ B hB hBε hdef
  obtain ⟨F, g, hFg, hg, hF, hFmin, hav⟩ :=
    h hS W heM hR₂ H hW H' hY hYW hΩ hB₃ hε hεc hBc hCε hCB hV hU hbase hB hBε
  rw [← hFg] at hav hdef ⊢
  rw [← funext hg]
  exact hZ.eqOnBondsIn_gauge_minimiserAt H' hY hF hFmin hav hdef

/-! ### The size of the gauge transformation -/

omit [NeZero N] [CompactSpace G.carrier] in
/-- `u(x)⁻¹u(x')` is close to `1` where `u` is close to `1` at `x` and at the block centre `x'`. -/
theorem norm_centreGauge_sub_one_le {S : Scales} {e R : ℕ} {he : e ≤ S.mT} (D : DomainSeq S e he R)
    {u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x : Site S.size} {s : ℝ}
    (hx : ‖(u x : Mat) - 1‖ ≤ s) (hx' : ‖(u (bc D.toDomSeq x) : Mat) - 1‖ ≤ s) (hs : s ≤ 1 / 4) :
    ‖((D.centreGauge u x : GLN) : Mat) - 1‖ ≤ 4 * s := by
  have h₁ := (u x).norm_inv_sub_one_le_two_mul hx (by linarith)
  have hn := norm_le_one_add_of_norm_sub_one_le norm_one_mat_le hx'
  have h₀ : 0 ≤ s := (norm_nonneg _).trans hx
  have e : ((D.centreGauge u x : GLN) : Mat) - 1 =
      ((((u x)⁻¹ : GLN) : Mat) - 1) * (u (bc D.toDomSeq x) : Mat) +
        ((u (bc D.toDomSeq x) : Mat) - 1) := by
    rw [centreGauge, Units.val_mul]
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul h₁ hn (norm_nonneg _) (by linarith))) hx').trans ?_)
  nlinarith

/-- **The transformation `g₀(x) = w_B(x)⁻¹w_B(x')` is within a multiple of `‖B‖` of `1`** (Core
`lem:reference-field`(ii), `lem:gauged-bound`): there are `c > 0` and `C ≥ 1`, depending on `G` and
`L` only, such that at a base `U` regular with a constant at most `c`, and rows `B` in `𝔤^c` with
`B₆‖B‖ ≤ c`, `g₀` has its values in `G^c` and `‖g₀(x) - 1‖ ≤ C B₆‖B‖`, for the block centres `x'` of
any sequence `D'`. -/
theorem IsSupportBackgroundBase.exists_centreGauge_near (hG : G.LieInput) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT}
      {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, 2 * S.L ≤ R * S.L ^ e →
      ∀ {W : Finset (Site S.size)}, D.HasCollar W → ∀ {a₀v ρ B₆ α : ℝ} {V : Data G S}
      {U : GField G S.size}, D.IsSupportBackgroundBase hG W a₀v V U ρ B₆ → 0 ≤ α → α ≤ c →
      restrict W U ∈ regularFields D W hG α →
      ∀ {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}, B ∈ rowPolydiscC G _ ρ →
      B₆ * ‖B‖ ≤ c → ∀ {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} (D' : DomainSeq S e' he' R') (x),
        D'.centreGauge (D.moveGauge (D.backgroundForm hG W V U ρ B₆ B) U.toConfig) x ∈
            G.complexified ∧
          ‖((D'.centreGauge (D.moveGauge (D.backgroundForm hG W V U ρ B₆ B) U.toConfig) x : GLN) :
            Mat) - 1‖ ≤ C * (B₆ * ‖B‖) := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_gaugedMove_near hG L
  refine ⟨min c (1 / (4 * C)), 4 * C, by positivity, by linarith, ?_⟩
  intro S hS hmT e he R _ D hRM W hW a₀v ρ B₆ α V U h hα hαc hU B hB hBc e' he' R' D' x
  have ht : 0 ≤ B₆ * ‖B‖ := (mul_nonneg (D.spacingAt_pos x).le (norm_nonneg _)).trans
    (h.spacingAt_mul_norm_backgroundForm_le hB 0 x)
  have hg := (H hS hmT D hRM W hW U α hα (hαc.trans (min_le_left _ _)) hU
    (D.backgroundForm hG W V U ρ B₆ B) _ ht (hBc.trans (min_le_left _ _))
    (h.backgroundForm_mem_lieC hB) fun μ y ↦ by
      rw [← D.spacingAt_eq_vectorBlockSpacing]
      exact h.spacingAt_mul_norm_backgroundForm_le hB μ y).1
  set w := D.moveGauge (D.backgroundForm hG W V U ρ B₆ B) U.toConfig
  have hsmall : C * (B₆ * ‖B‖) ≤ 1 / 4 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C)).1 (hBc.trans (min_le_right _ _))
    linarith
  refine ⟨mul_mem (inv_mem (hg x).1) (hg _).1, ?_⟩
  rw [mul_assoc]
  exact D'.norm_centreGauge_sub_one_le (hg x).2 (hg _).2 hsmall

/-! ### Complex rows -/

/-- **The minimiser at the averages of a small move of a regular field is defined** (Core
`lem:frame-base`(ii), `lem:reference-field`(ii); `lem:average-domain`(ii),
`prop:relative-average-order`(vi)): there are `c > 0` and `K ≥ 1`, depending on `G`, `r_G` and `L`
only, with the following property.  Let `U` and `U₀` be regular on `Y` with a constant `α ≤ c`, and
`U₀` with data `V`, which on the layers in `Y` are the averages of `U`, the base of the background
field on the polydisc of radius `ρ`.  For a form `F` with values in `𝔤^c` which is at most `t` in
the spacings, with `t ≤ c`, `K t ≤ ρ` and `B₆ K t ≤ c`, the averages of `e^{ia₀F}U` on the bonds in
`Y` of the layers are defined, and the minimiser at them is defined. -/
theorem IsSupportBackgroundBase.exists_isMinimiserAtDefined_expMul {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT}
      {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, 2 * S.L ≤ R * S.L ^ e →
      ∀ {Y : Finset (Site S.size)}, D.HasCollar Y → ∀ {a₀v ρ B₆ α : ℝ} {V : Data G S}
      {U₀ U : GField G S.size}, D.IsSupportBackgroundBase hG Y a₀v V U₀ ρ B₆ → 0 ≤ B₆ →
      (∀ i hi, ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi Y →
        V i b.1 b.2 = Data.averages hr U i b.1 b.2) → 0 ≤ α → α ≤ c →
      restrict Y U₀ ∈ regularFields D Y hG α → restrict Y U ∈ regularFields D Y hG α →
      ∀ {F : Form1 N S.size} {t : ℝ}, (∀ μ x, F μ x ∈ G.lieC) →
      (∀ μ x, D.spacingAt x * ‖F μ x‖ ≤ t) → t ≤ c → K * t ≤ ρ → B₆ * (K * t) ≤ c →
      (∀ i hi, ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi Y → S.IsAverageDefined i hi
        (expMul (S.spacing 0 : ℂ) F U.toConfig) b) ∧
      D.IsMinimiserAtDefined hG Y a₀v ⟨V, U₀, ρ, B₆⟩
        (S.complexAverages (expMul (S.spacing 0 : ℂ) F U.toConfig)) := by
  obtain ⟨c₁, K₁, hc₁, hK₁, h₁⟩ := exists_complexAverage_gauge_moveC_eq hG L
  obtain ⟨c₂, hc₂, h₂⟩ := DomainSeq.HasSmallPlaquettesOn.exists_complexAverages_eq_averages hr L
  obtain ⟨c₃, hc₃, h₃⟩ := exists_isComplexAxialMinimiserDefined (G := G) hG L
  rcases Nat.eq_zero_or_pos L with hL | hL
  · exact ⟨1, 1, one_pos, le_rfl, fun {S} hS ↦ absurd S.L_pos (by omega)⟩
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  have hL0 : (0 : ℝ) < L := by linarith
  refine ⟨min (min c₁ c₃) (min (c₁ / L) (min (c₂ / (L : ℝ) ^ 2) (1 / (4 * (K₁ * L))))), K₁ * L,
    by positivity, one_le_mul_of_one_le_of_one_le hK₁ hL1, ?_⟩
  intro S hS hmT e he R _ D hRM Y hY a₀v ρ B₆ α V U₀ U h hB₆ hV hα hαc hU₀ hU F t hF htF hBc hBρ
    hBc'
  set c := min (min c₁ c₃) (min (c₁ / L) (min (c₂ / (L : ℝ) ^ 2) (1 / (4 * (K₁ * L))))) with hc
  have hcc₁ : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hcc₃ : c ≤ c₃ := (min_le_left _ _).trans (min_le_right _ _)
  have hcL : c ≤ c₁ / L := (min_le_right _ _).trans (min_le_left _ _)
  have hcL₂ : c ≤ c₂ / (L : ℝ) ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcK : c ≤ 1 / (4 * (K₁ * L)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  subst hS
  have ht₀ : 0 ≤ t := (mul_nonneg (D.spacingAt_pos 0).le (norm_nonneg _)).trans (htF 0 0)
  have hcells := hY.containsLayerBlocks hRM
  have hη : K₁ * (S.L * t) ≤ 1 / 4 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (K₁ * S.L))).1 (hBc.trans hcK)
    linarith
  have key : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi Y →
      S.IsAverageDefined i hi (expMul (S.spacing 0 : ℂ) F U.toConfig) b ∧
        ∃ X ∈ G.lieC, ‖X‖ ≤ K₁ * (S.L * t) ∧
          S.complexAverages (expMul (S.spacing 0 : ℂ) F U.toConfig) i b.1 b.2 =
            expU (Complex.I • X) * (Data.averages hr U i b.1 b.2 : GLN) := by
    intro i hi b hb hbY
    have hbY' := Scales.mem_bondsWithin.1 hbY
    have hbm : b ∈ S.bondsMeeting i hi (D.Ω i) :=
      Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hb).1
    have hbW := hcells i hi b hb hbY'.1 hbY'.2
    obtain ⟨hd, X, hX, hXn, hXe⟩ := h₁ rfl hmT D hRM hα (hαc.trans hcc₁) hU (H := F)
      (w := 1) (t := S.L * t) (s := 0) (by positivity) le_rfl
      (by rw [add_zero, ← le_div_iff₀' hL0]; exact hBc.trans hcL)
      hF (fun _ ↦ one_mem _) hi hbm hbW (D.normLeOnBlocks_of_mem_bondsMeeting hRM htF hi hbm)
      (fun _ _ ↦ by simp)
    have e₁ : (AverageHolo.moveC U.toConfig (((S.spacing 0 : ℝ) : ℂ) • F)).gauge 1 =
        expMul (S.spacing 0 : ℂ) F U.toConfig := by
      funext μ x
      simp only [Config.gauge, AverageHolo.moveC, expMul, Pi.smul_apply, Pi.one_apply, inv_one,
        one_mul, mul_one, smul_smul]
    rw [e₁] at hd hXe
    refine ⟨hd, X, hX, by simpa using hXn, ?_⟩
    have hav := h₂ rfl hRM (X := Y) hα
      (by rw [← le_div_iff₀ (by positivity)]; exact hαc.trans hcL₂)
      (.of_restrict_mem_regularFields hα hU) i hi b hb hbW
    rw [← hav]
    simp only [S.complexAverages_of_le _ hi, hXe]
  refine ⟨fun i hi b hb hbY ↦ (key i hi b hb hbY).1, ?_⟩
  have hη₀ : 0 ≤ K₁ * (S.L * t) := by positivity
  have hmove : ∀ j (hj : j ≤ S.k), G.IsMoveOn (D.layerBonds j hj)
      (V.toComplex j) (K₁ * (S.L * t))
      (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi Y)
        (S.complexAverages (expMul (S.spacing 0 : ℂ) F U.toConfig))
        V.toComplex j) := by
    intro j hj b hb
    by_cases hbY : b ∈ S.bondsWithin j hj Y
    · obtain ⟨-, X, hX, hXn, hXe⟩ := key j hj b hb hbY
      refine ⟨X, hX, hXn, ?_⟩
      rw [ComplexData.piecewise_apply_of_mem hj hbY, hXe, ← hV j hj b hb hbY]
      rfl
    · refine ⟨0, (G.lieCSubmodule hG).zero_mem, by simpa using hη₀, ?_⟩
      rw [ComplexData.piecewise_apply_of_notMem hj hbY]
      simp
  have hrows := ComplexData.layerRows_toLayer_mem_rowPolydiscC hη₀
    (by linarith [Real.log_two_gt_d9]) hmove
  have hnear := ComplexData.norm_toLayer_mul_inv_sub_one_le hmove
  have hexp : Real.exp (K₁ * (S.L * t)) - 1 < 1 := by
    have : Real.exp (K₁ * (S.L * t)) < 2 := by
      rw [← Real.lt_log_iff_exp_lt two_pos]
      linarith [Real.log_two_gt_d9]
    linarith
  have hKt : K₁ * (S.L * t) = K₁ * S.L * t := by ring
  exact h₃ rfl D hRM Y hY a₀v ρ B₆ _ U₀ h α hα (hαc.trans hcc₃) hU₀ _
    (fun c ↦ (hnear c).trans_lt hexp) (rowPolydiscC_mono (hKt.le.trans hBρ) hrows)
    ((mul_le_mul_of_nonneg_left (hrows.2.trans hKt.le) hB₆).trans (hBc'.trans hcc₃))

/-- **The localised minimiser at the averages of the moved minimiser is defined** (Core
`lem:reference-field`(ii); `lem:average-domain`(ii), `prop:relative-average-order`(vi)): there are
`c > 0` and `K ≥ 1`, depending on `G`, `r_G` and `L` only, with the following property.  Let `U` be
regular on `W` with a constant `α ≤ c` and the base of the background field on the polydisc of
radius `ρ`, and let `U` with its averages be the base for a sequence `D'` with smaller domains on
`Y ⊆ W`, on the polydisc of radius `ρ'`.  For rows `B` in `𝔤^c` with `K B₆‖B‖ ≤ ρ'`,
`B₆‖B‖ ≤ c` and `B'₆ K B₆‖B‖ ≤ c`, the averages of `W_B = e^{ia₀𝓗(𝔟_B)}U` on the bonds in `Y` of the
layers of `D'` are defined, and the minimiser at them is defined. -/
theorem IsSupportBackgroundBase.exists_isMinimiserAtDefined {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT}
      {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, 2 * S.L ≤ R * S.L ^ e →
      ∀ {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] {D' : DomainSeq S e' he' R'},
      2 * S.L ≤ R' * S.L ^ e' → (∀ j, D'.Ω j ⊆ D.Ω j) → ∀ {W Y : Finset (Site S.size)}, Y ⊆ W →
      D'.HasCollar Y → ∀ {a₀v ρ B₆ ρ' B₆' α : ℝ} {V : Data G S} {U : GField G S.size},
      D.IsSupportBackgroundBase hG W a₀v V U ρ B₆ →
      D'.IsSupportBackgroundBase hG Y a₀v (Data.averages hr U) U ρ' B₆' → 0 ≤ B₆' → 0 ≤ α →
      α ≤ c → restrict W U ∈ regularFields D W hG α →
      ∀ {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}, B ∈ rowPolydiscC G _ ρ →
      B₆ * ‖B‖ ≤ c → K * (B₆ * ‖B‖) ≤ ρ' → B₆' * (K * (B₆ * ‖B‖)) ≤ c →
      (∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y → S.IsAverageDefined i hi
        (expMul (S.spacing 0 : ℂ) (D.backgroundForm hG W V U ρ B₆ B) U.toConfig) b) ∧
      D'.IsMinimiserAtDefined hG Y a₀v ⟨Data.averages hr U, U, ρ', B₆'⟩
        (S.complexAverages
          (expMul (S.spacing 0 : ℂ) (D.backgroundForm hG W V U ρ B₆ B) U.toConfig)) := by
  obtain ⟨c, K, hc, hK, H⟩ :=
    IsSupportBackgroundBase.exists_isMinimiserAtDefined_expMul (G := G) hr hG L
  refine ⟨c, K, hc, hK, ?_⟩
  intro S hS hmT e he R _ D hRM e' he' R' _ D' hRM' hΩ W Y hYW hY a₀v ρ B₆ ρ' B₆' α V U h h' hB₆'
    hα hαc hU B hB hBc hBρ hBc'
  have hU' : restrict Y U ∈ regularFields D' Y hG α :=
    restrict_mem_regularFields_of_inter_subset hYW (fun j ↦ inter_subset_left.trans (hΩ j)) hU
  exact H hS hmT hRM' hY h' hB₆' (fun _ _ _ _ _ ↦ rfl) hα hαc hU' hU' (h.backgroundForm_mem_lieC hB)
    (fun μ x ↦ (mul_le_mul_of_nonneg_right (DomainSeq.spacingAt_le_of_Ω_subset hΩ x)
      (norm_nonneg _)).trans (h.spacingAt_mul_norm_backgroundForm_le hB μ x)) hBc hBρ hBc'

/-! ### Holomorphy in the rows -/

section Analytic

variable {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] [NeZero R']
  {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} {W Y : Finset (Site S.size)}
  {hG : G.LieInput} {a₀v ρ B₆ : ℝ} {V : Data G S} {U : GField G S.size}
  {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

omit [CompactSpace G.carrier] in
/-- **The background field is a holomorphic function of the rows** in the polydisc (Core,
`thm:background-field`(ii)). -/
theorem IsSupportBackgroundBase.analyticAt_backgroundForm
    (h : D.IsSupportBackgroundBase hG W a₀v V U ρ B₆) (hB : B ∈ rowPolydiscC G _ ρ) (μ : Fin 4)
    (x : Site S.size) : AnalyticAt ℂ (fun B ↦ D.backgroundForm hG W V U ρ B₆ B μ x) B := by
  have hH : AnalyticAt ℂ (D.backgroundForm hG W V U ρ B₆) B :=
    ((Form1.castL (N := N) D.size_eq_N0.symm).analyticAt _).comp_of_eq
      (h.isLandauFamilyOn_supportBackgroundField.analyticOnNhd _ hB) rfl
  exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hH μ) x

omit [CompactSpace G.carrier] in
/-- **The moved minimiser is a holomorphic function of the rows** in the polydisc (Core,
`thm:background-field`(ii)). -/
theorem IsSupportBackgroundBase.analyticAt_expMul_backgroundForm
    (h : D.IsSupportBackgroundBase hG W a₀v V U ρ B₆) (hB : B ∈ rowPolydiscC G _ ρ) (μ : Fin 4)
    (x : Site S.size) :
    AnalyticAt ℂ (fun B ↦ (expMul (S.spacing 0 : ℂ) (D.backgroundForm hG W V U ρ B₆ B)
      U.toConfig μ x : Mat)) B := by
  exact analyticAt_expMul (h.analyticAt_backgroundForm hB μ x) analyticAt_const

/-- **The transformation `w_B` is a holomorphic function of the rows** in the complex polydisc
(Core, `thm:background-field`(iii), `lem:admissible-explicit`): there is `c > 0`, depending on `G`
and `L` only, such that this holds at a base regular with a constant at most `c`, at the rows with
`B₆‖B‖ ≤ c`. -/
theorem IsSupportBackgroundBase.exists_analyticAt_moveGauge (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      {D : DomainSeq S e he R}, 2 * S.L ≤ R * S.L ^ e → ∀ {W : Finset (Site S.size)},
      D.HasCollar W → ∀ {a₀v ρ B₆ α : ℝ} {V : Data G S} {U : GField G S.size},
      D.IsSupportBackgroundBase hG W a₀v V U ρ B₆ → 0 ≤ α → α ≤ c →
      restrict W U ∈ regularFields D W hG α →
      ∀ {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}, B ∈ rowPolydiscC G _ ρ →
      B₆ * ‖B‖ ≤ c → ∀ x, AnalyticAt ℂ
        (fun B ↦ (D.moveGauge (D.backgroundForm hG W V U ρ B₆ B) U.toConfig x : Mat)) B := by
  obtain ⟨c, hc, H⟩ := exists_moveGauge_chart (G := G) hG L
  refine ⟨c, hc, ?_⟩
  intro S hS e he R _ D hRM W hW a₀v ρ B₆ α V U h hα hαc hU B hB hBc x
  refine DomainSeq.analyticAt_moveGauge (isBlockUnion_of_Ω_one_subset (subset_univ _))
    (fun b _ ↦ h.analyticAt_backgroundForm hB b.1 b.2)
    (fun p _ ↦ (H hS D hRM W hW U α hα hαc hU _ fun μ y ↦ ?_).1 p) (mem_univ x)
  rw [← D.spacingAt_eq_vectorBlockSpacing]
  exact (h.spacingAt_mul_norm_backgroundForm_le hB μ y).trans hBc

omit [NeZero N] [NeZero R] [CompactSpace G.carrier] in
/-- `u(x)⁻¹u(x')` is holomorphic where `u` is. -/
theorem analyticAt_centreGauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {z : E}
    (hu : ∀ x, AnalyticAt ℂ (fun z ↦ (u z x : Mat)) z) (x : Site S.size) :
    AnalyticAt ℂ (fun z ↦ ((D.centreGauge (u z) x : GLN) : Mat)) z := by
  simp only [centreGauge, Units.val_mul]
  exact (hu x).val_units_inv.fun_mul (hu _)

omit [CompactSpace G.carrier] in
/-- **The localised minimiser at the averages of a holomorphic family of configurations is
holomorphic** (Core, the remark after `def:chain-pair`, `lem:average-domain`(ii)), on the bonds of
the support, where the averages and the minimiser are defined. -/
theorem IsMinimiserAtDefined.analyticAt_complexAverages {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Z : MinimiserCentre G S} {M : E → Config N S.size} {z : E}
    (h : D'.IsMinimiserAtDefined hG Y a₀v Z (S.complexAverages (M z)))
    (hav : ∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y →
      S.IsAverageDefined i hi (M z) b)
    (hM : ∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y →
      ∀ d ∈ bondsIn (S.bondCells hi b), AnalyticAt ℂ (fun z ↦ (M z d.1 d.2 : Mat)) z)
    (hY : D'.Ω 1 ⊆ Y)
    {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn Y) :
    AnalyticAt ℂ
      (fun z ↦ (D'.minimiserAt hG Y Z (S.complexAverages (M z)) b.1 b.2 : Mat)) z := by
  refine IsComplexAxialMinimiserDefined.analyticAt (V := fun z ↦ (ComplexData.piecewise
    (fun i hi ↦ S.bondsWithin i hi Y) (S.complexAverages (M z)) Z.data.toComplex).toLayer D')
    h hY (analyticAt_toLayer_piecewise fun j hj b hb hbY ↦ ?_) hb
  simp only [S.complexAverages_of_le _ hj]
  exact (hav j hj b hb hbY).analyticAt fun d hd ↦ hM j hj b hb hbY d hd

omit [CompactSpace G.carrier] in
/-- **The identity `W = U_{Y'}(𝖵_W)^g` extends from the real parameters** (Core
`lem:reference-field`(ii), `lem:frame-base`(ii): both sides are holomorphic), for a family of
configurations and transformations which is holomorphic on `P`, if the holomorphic functions on `P`
are determined by their values on `sℝ`. -/
theorem eqOnBondsIn_gauge_minimiserAt_of_analyticOnNhd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {P sℝ : Set E} (hP : ∀ f : E → Mat, AnalyticOnNhd ℂ f P →
      (∀ p ∈ sℝ, f p = 0) → ∀ p ∈ P, f p = 0)
    {Z : MinimiserCentre G S} (hY : D'.Ω 1 ⊆ Y) {M : E → Config N S.size}
    {g : E → Site S.size → GLN}
    (hM : ∀ b ∈ bondsIn Y, AnalyticOnNhd ℂ (fun p ↦ (M p b.1 b.2 : Mat)) P)
    (hMb : ∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y →
      ∀ d ∈ bondsIn (S.bondCells hi b), AnalyticOnNhd ℂ (fun p ↦ (M p d.1 d.2 : Mat)) P)
    (hg : ∀ x ∈ Y, AnalyticOnNhd ℂ (fun p ↦ (g p x : Mat)) P)
    (hav : ∀ p ∈ P, ∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y →
      S.IsAverageDefined i hi (M p) b)
    (hdef : ∀ p ∈ P, D'.IsMinimiserAtDefined hG Y a₀v Z (S.complexAverages (M p)))
    (hreal : ∀ p ∈ sℝ, EqOnBondsIn Y (M p)
      ((D'.minimiserAt hG Y Z (S.complexAverages (M p))).gauge (g p))) {p : E} (hp : p ∈ P) :
    EqOnBondsIn Y (M p) ((D'.minimiserAt hG Y Z (S.complexAverages (M p))).gauge (g p)) := by
  intro b hb
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  refine Units.ext (sub_eq_zero.1 (hP (fun p ↦ (M p b.1 b.2 : Mat) -
    (((D'.minimiserAt hG Y Z (S.complexAverages (M p))).gauge (g p) b.1 b.2 : GLN) : Mat))
    ((hM b hb).sub fun q hq ↦ ?_) (fun q hq ↦ ?_) p hp))
  · simp only [Config.gauge, Units.val_mul]
    exact ((hg _ hb₁ q hq).fun_mul ((hdef q hq).analyticAt_complexAverages (hav q hq)
      (fun i hi c hc hcY d hd ↦ hMb i hi c hc hcY d hd q hq) hY hb)).fun_mul
        (hg _ hb₂ q hq).val_units_inv
  · rw [sub_eq_zero, ← hreal q hq b hb]

omit [CompactSpace G.carrier] in
/-- **The identity `W_B = U_{Y'}(𝖵_{W_B})^{g₀}` at the complex rows follows from the one at the real
rows** (Core `lem:reference-field`(ii): "Both sides of this identity, and `g₀`, are holomorphic in
`B`, so that it holds for `B` with values in `𝔤^c`"). -/
theorem IsSupportBackgroundBase.eqOnBondsIn_gauge_minimiserAt
    (h : D.IsSupportBackgroundBase hG W a₀v V U ρ B₆) {Z : MinimiserCentre G S} (hY : D'.Ω 1 ⊆ Y)
    {M : (LBond D.toSeqDom → Mat) → Config N S.size} (hM : ∀ B, M B =
      expMul (S.spacing 0 : ℂ) (D.backgroundForm hG W V U ρ B₆ B) U.toConfig)
    (hw : ∀ B ∈ rowPolydiscC G _ ρ, ∀ x, AnalyticAt ℂ
      (fun B ↦ (D.moveGauge (D.backgroundForm hG W V U ρ B₆ B) U.toConfig x : Mat)) B)
    (hav : ∀ B ∈ rowPolydiscC G _ ρ, ∀ i hi, ∀ b ∈ D'.layerBonds i hi,
      b ∈ S.bondsWithin i hi Y → S.IsAverageDefined i hi (M B) b)
    (hdef : ∀ B ∈ rowPolydiscC G _ ρ,
      D'.IsMinimiserAtDefined hG Y a₀v Z (S.complexAverages (M B)))
    (hreal : ∀ B ∈ rowPolydisc G _ ρ, EqOnBondsIn Y (M B)
      ((D'.minimiserAt hG Y Z (S.complexAverages (M B))).gauge
        (D'.centreGauge (D.moveGauge (D.backgroundForm hG W V U ρ B₆ B) U.toConfig))))
    (hB : B ∈ rowPolydiscC G _ ρ) :
    EqOnBondsIn Y (M B) ((D'.minimiserAt hG Y Z (S.complexAverages (M B))).gauge
      (D'.centreGauge (D.moveGauge (D.backgroundForm hG W V U ρ B₆ B) U.toConfig))) := by
  have hMan (b : Fin 4 × Site S.size) :
      AnalyticOnNhd ℂ (fun B ↦ (M B b.1 b.2 : Mat)) (rowPolydiscC G _ ρ) := fun B hB ↦ by
    simp only [hM]
    exact h.analyticAt_expMul_backgroundForm hB b.1 b.2
  exact eqOnBondsIn_gauge_minimiserAt_of_analyticOnNhd (sℝ := rowPolydisc G _ ρ)
    (fun f hf h0 _ hp ↦ eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG hf
      (fun _ _ ↦ analyticAt_const) h0 hp) hY (fun b _ ↦ hMan b) (fun _ _ _ _ _ d _ ↦ hMan d)
    (fun x _ B hB ↦ analyticAt_centreGauge (hw B hB) x) hav hdef hreal hB

end Analytic

end DomainSeq

/-! ### `lem:reference-field`(ii) -/

namespace MinimiserConstants

variable [CompactSpace G.carrier] {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)

/-- The sequences with a block size `L^e ≥ L^b ≥ R₂M₁` fit the numbers of `thm:minimiser`:
`fits_of_le` for arbitrary scales. -/
theorem fits_of_mul_le_pow {S : Scales} (hL : S.L = L) {b e R : ℕ} {he : e ≤ S.mT}
    (hb : K.R₂ * K.M₁ ≤ L ^ b) (hbe : b ≤ e) (hR : 0 < R) (D : DomainSeq S e he R) : K.Fits D := by
  subst hL
  exact
    { L_eq := rfl
      eM₁_le := (K.eM₁_le_of_mul_le hb).trans hbe
      R₂_mul_le := (hb.trans (Nat.pow_le_pow_right S.L_pos hbe)).trans (Nat.le_mul_of_pos_left _ hR)
      ten_mul_lt := K.ten_mul_lt_of_mul_le hb (hbe.trans he) }

/-- **The moved minimisers are bases** (Core `lem:reference-field`(ii)): given `thm:minimiser`
(`hK`), the background field on supports (`hS`) and `lem:local-reference`(i) (`hRef`), and numbers
`ν` of `lem:collar-flow` whose polydisc is one of `thm:background-field`, there are numbers
`c₀ > 0` and `C₀`, chosen before the scales, the sequences, the data and the rows, such that
`HasReferenceBases` holds for all `0 < c_Q ≤ c₀` and `C'_Q ≥ C₀`.  They satisfy the conditions of
`lem:root-base`, `B₃c₀ ≤ c_R` and `C₀ ≥ max(C_R B₃, 2B₆C_d)`. -/
theorem exists_hasReferenceBases [ConnectedSpace G.carrier] {hr : G.IsLogRadius r}
    {hG : G.LieInput} {Kd : BackgroundFieldNumbers} (hK : K.IsMinimalOrbit hr hG)
    (hS : HasSupportMovedMinimiser K hr hG Kd) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    {cR CR : ℝ} (hRef : K.IsLocalReferenceConstants hG eMc cR CR) {ν : FlowNumbers}
    (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hνb : ν.bound = Kd.B₆) {εc : ℝ} (hεc : 0 < εc)
    (hCd' : Kd.Cd' * εc ≤ K.a₁v) (hνr : ν.radius ≤ Kd.Cd * εc) (hβ₀ : 0 < (1 + ν.βd) / 2)
    (hβ₁ : (1 + ν.βd) / 2 < 1) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ K.B₃ * c₀ ≤ cR ∧ max (CR * K.B₃) (2 * Kd.B₆ * Kd.Cd) ≤ C₀ ∧
      ∀ cQ CQ', 0 < cQ → cQ ≤ c₀ → C₀ ≤ CQ' → K.HasReferenceBases hr hG Kd ν eMc cQ CQ' := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ :=
    DomainSeq.IsSupportBackgroundBase.exists_eqOnBondsIn_gauge_minimiserAt hr hG L
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ :=
    DomainSeq.IsSupportBackgroundBase.exists_centreGauge_near (G := G) hG L
  obtain ⟨c₃, K₃, hc₃, hK₃, h₃⟩ :=
    DomainSeq.IsSupportBackgroundBase.exists_isMinimiserAtDefined hr hG L
  obtain ⟨c₄, hc₄, h₄⟩ :=
    DomainSeq.IsSupportBackgroundBase.exists_analyticAt_moveGauge (G := G) hG L
  have hB₃ := K.B₃_nonneg
  have hB₆ := Kd.B₆_nonneg
  have hCd : 0 < Kd.Cd := zero_lt_one.trans_le Kd.one_le_Cd
  have hCR := hRef.nonneg
  have hcut : 0 < retainedVectorSchauderGaugeCutoff N := by
    have : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
    rw [retainedVectorSchauderGaugeCutoff]
    positivity
  have hc₂' : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos K.L_pos
  -- the finitely many conditions on `ε`
  have ev (A : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ ε in nhds (0 : ℝ), A * ε ≤ b := by
    have h : Filter.Tendsto (fun ε : ℝ ↦ A * ε) (nhds 0) (nhds 0) := by
      simpa only [mul_zero] using (continuous_const_mul A).tendsto 0
    exact h.eventually_le_const hb
  have hall := (((ev (2 * Kd.Cd) hc₁).and (ev (K.B₃ * (2 * Kd.Cd)) hc₁)).and
    ((ev (C₁ * (2 * Kd.Cd)) K.a₁v_pos).and (ev (C₁ * (K.B₃ * (2 * Kd.Cd))) K.a₁v_pos))).and
    ((((ev K.B₃ (lt_min (lt_min hc₂ hc₃) (lt_min hc₄ hRef.pos))).and
      (ev (Kd.B₆ * Kd.Cd) (lt_min hc₂ (lt_min hc₃ hc₄)))).and
    ((ev (K₃ * (Kd.B₆ * Kd.Cd)) (mul_pos hCd hεc)).and
      (ev (Kd.B₆ * (K₃ * (Kd.B₆ * Kd.Cd))) hc₃))).and
    (((ev (CR * K.B₃) hcut).and
      (ev (512 * (L : ℝ) ^ 3 * Real.sqrt N * (CR * K.B₃ + 2 * (Kd.B₆ * Kd.Cd))) one_pos)).and
    (((ev ((L : ℝ) ^ 2 * K.B₃) hc₂').and (ev (2 * ((L : ℝ) ^ 2 * K.B₃)) hεc)).and
      (ev (2 * ((L : ℝ) ^ 2 * K.B₃)) K.a₁v_pos))))
  obtain ⟨δ, hδ, hall⟩ := Metric.eventually_nhds_iff.1 hall
  replace hall {ε : ℝ} (h0 : 0 ≤ ε) (h : ε ≤ δ / 2) :=
    hall (y := ε) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; linarith)
  set C₅ := referenceBaseConst N L ((1 + ν.βd) / 2)
  refine ⟨δ / 2, max (max (CR * K.B₃) (2 * Kd.B₆ * Kd.Cd))
    (max (C₂ * (Kd.B₆ * Kd.Cd)) (C₅ * (CR * K.B₃ + Kd.B₆ * Kd.Cd))), by positivity,
    (hall (by positivity) le_rfl).2.1.1.1.trans ((min_le_right _ _).trans (min_le_right _ _)),
    le_max_left _ _, fun cQ CQ' hcQ hcQ₀ hCQ ↦ ⟨hcQ, ?_⟩⟩
  intro S hSL eM heM hc 𝔖 heMc n h1 hn hg Y₀ h𝔖 hsupp e R _ he D hle hR heM₁ W hXW hΩ ε hε hεQ
    hCQε hCd'ε V U hV hU hbase
  obtain ⟨⟨⟨hε₁, hε₂⟩, hε₃, hε₄⟩, ⟨⟨hε₅, hε₆⟩, hε₇, hε₈⟩, ⟨hε₉, hε₁₀⟩, ⟨hε₁₁, hε₁₂⟩, hε₁₃⟩ :=
    hall hε (hεQ.trans hcQ₀)
  subst hSL
  simp only [le_min_iff] at hε₅ hε₆
  obtain ⟨⟨hε₅₂, hε₅₃⟩, hε₅₄, hε₅R⟩ := hε₅
  obtain ⟨hε₆₂, hε₆₃, hε₆₄⟩ := hε₆
  have hmT : 2 ≤ S.mT := by omega
  have hMc' : K.R₂ * K.M₁ ≤ S.L ^ eMc :=
    (Nat.le_mul_of_pos_left _ S.L_pos).trans (by rwa [← mul_assoc])
  -- the hypotheses of `thm:minimiser` for the two sequences
  have H := hK.minimiserHyp (K.fits_of_mul_le_pow rfl hMc' hle (NeZero.pos R) D) W
  obtain ⟨heM₁', W', hW'⟩ := hsupp
  have hfit' := K.fits_of_mul_le_pow rfl hMc' le_rfl (by norm_num) 𝔖.D'
  have H' := hK.minimiserHyp hfit' W'
  rw [hW'] at H'
  have hYW : 𝔖.Y ⊆ W.sites := 𝔖.Y_subset_X.trans hXW
  have hsub (i : ℕ) : 𝔖.D'.Ω i ⊆ D.Ω i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [D.Ω_zero]
      exact subset_univ _
    · refine fun x hx ↦ hΩ i (mem_inter.2 ⟨𝔖.Ω_subset i hx, ?_⟩)
      have hx' := h𝔖.Ω_subset_minimalΩ i hx
      rw [h𝔖.X_eq]
      rw [minimalΩ] at hx'
      split_ifs at hx'
      · exact (CubeGrid.subset_enlargeSites _ 1 _) (minimalDomain_subset hi hx')
      · exact absurd hx' (notMem_empty _)
  have hε' := Kd.le_of_Cd'_mul_le hε hCd'ε
  have hα := mul_nonneg hB₃ hε
  have hreg : restrict W.sites U ∈ regularFields D W.sites hG (K.B₃ * ε) := by
    rw [hU]
    exact H.axialMinimiser_mem_regularFields _ hε hε' hV
  -- the centre
  have hsmall : D.HasSmallPlaquettesOn W.sites U (K.B₃ * ε) :=
    .of_restrict_mem_regularFields (hG := hG) hα hreg
  have hdata := hsmall.isRegularData_averages hr H'.two_mul_L_le hsub hYW H'.hasCollar hα
    (by rwa [← mul_assoc])
  have hUmin := H.restrict_eq_axialMinimiser_averages H.hasCollar H'.toMinimiserUniquenessHyp
    H'.hasCollar hYW hsub (hV.mono hε') hU (hdata.mono (by linarith))
  have hcentre : 𝔖.D'.IsRegularCentre hr hG 𝔖.Y K.a₀v K.a₁v
      ⟨Data.averages hr U, U, Kd.Cd * εc, Kd.B₆⟩ := by
    rw [← hW'] at hdata hUmin ⊢
    exact hS.isRegularCentre hK hfit' hMc le_rfl W' hεc.le hCd' (hdata.mono (by linarith)) hUmin
      rfl rfl
  -- bounds of the rows
  have hrow {B : LBond D.toSeqDom → Mat} (hB : B ∈ rowPolydiscC G _ (Kd.Cd * ε)) :
      Kd.B₆ * ‖B‖ ≤ Kd.B₆ * Kd.Cd * ε := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hB.2 hB₆
  have hdef {B : LBond D.toSeqDom → Mat} (hB : B ∈ rowPolydiscC G _ (Kd.Cd * ε)) :=
    h₃ rfl hmT H.two_mul_L_le H'.two_mul_L_le hsub hYW H'.hasCollar hbase hcentre.isBase hB₆ hα
      hε₅₃ hreg hB ((hrow hB).trans hε₆₃)
      ((mul_le_mul_of_nonneg_left (hrow hB) (by linarith)).trans (by linarith))
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hrow hB) (by linarith)) hB₆).trans
        (by linarith))
  have hw {B : LBond D.toSeqDom → Mat} (hB : B ∈ rowPolydiscC G _ (Kd.Cd * ε)) :=
    h₄ rfl H.two_mul_L_le H.hasCollar hbase hα hε₅₄ hreg hB ((hrow hB).trans hε₆₄)
  have hnear {B : LBond D.toSeqDom → Mat} (hB : B ∈ rowPolydiscC G _ (Kd.Cd * ε)) :=
    h₂ rfl hmT H.two_mul_L_le H.hasCollar hbase hα hε₅₂ hreg hB ((hrow hB).trans hε₆₂) 𝔖.D'
  -- the identity at the real rows
  have hreal (B : LBond D.toSeqDom → Mat) (hB : B ∈ rowPolydisc G _ (Kd.Cd * ε)) :
      EqOnBondsIn 𝔖.Y (expMul (S.spacing 0 : ℂ)
          (D.backgroundForm hG W.sites V U (Kd.Cd * ε) Kd.B₆ B) U.toConfig)
        ((𝔖.D'.minimiserAt hG 𝔖.Y ⟨Data.averages hr U, U, Kd.Cd * εc, Kd.B₆⟩
          (S.complexAverages (expMul (S.spacing 0 : ℂ)
            (D.backgroundForm hG W.sites V U (Kd.Cd * ε) Kd.B₆ B) U.toConfig))).gauge
          (𝔖.D'.centreGauge (D.moveGauge
            (D.backgroundForm hG W.sites V U (Kd.Cd * ε) Kd.B₆ B) U.toConfig))) := by
    exact h₁ rfl W ((by norm_num : 1 ≤ 2).trans K.two_le_eM₁)
      (by have := K.twentyOne_mul_le_R₂; have := S.L_pos; omega)
      H.toMinimiserUniquenessHyp H.hasCollar H'.toMinimiserUniquenessHyp H'.hasCollar hYW hsub
      (ε₁ := 2 * Kd.Cd * ε) hB₃ (by positivity) hε₁ (by linarith) (by linarith) (by linarith)
      (hV.mono (by nlinarith [Kd.one_le_Cd])) hU hbase hcentre hB (by linarith [hB.2])
      (hdef (rowPolydisc_subset_rowPolydiscC hB)).2
  have hCQ₁ := (le_max_left _ _).trans ((le_max_right _ _).trans hCQ)
  have hCQ₂ := (le_max_right _ _).trans ((le_max_right _ _).trans hCQ)
  refine ⟨⟨Data.averages hr U, U, Kd.Cd * εc, Kd.B₆⟩, fun B ↦ 𝔖.D'.centreGauge (D.moveGauge
    (D.backgroundForm hG W.sites V U (Kd.Cd * ε) Kd.B₆ B) U.toConfig), ?_, fun x _ B hB ↦
    DomainSeq.analyticAt_centreGauge (D := 𝔖.D') (hw hB) x, fun B hB x _ ↦ ?_, fun B hB ↦ ?_⟩
  · refine LocalisedSetting.isReferenceCentre_averages ?_ H'.containsLayerBlocks hνr hνb.symm
    rw [hν₀, hν₁]
    exact hcentre
  · exact mul_mem (inv_mem (hbase.moveGauge_backgroundForm_mem hB x))
      (hbase.moveGauge_backgroundForm_mem hB _)
  · have hg (x : Site S.size) : ‖((𝔖.D'.centreGauge (D.moveGauge
        (D.backgroundForm hG W.sites V U (Kd.Cd * ε) Kd.B₆ B) U.toConfig) x : GLN) : Mat) - 1‖ ≤
        CQ' * ε :=
      ((hnear hB x).2.trans (mul_le_mul_of_nonneg_left (hrow hB) (by linarith))).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hCQ₁ hε)
    refine ⟨fun x _ ↦ hg x, ?_, ?_, ?_, fun x _ ↦ (hnear hB x).1, fun x _ ↦ by simp,
      fun x _ X ↦ ?_⟩
    · have href := hRef.isReferenceField_restrict rfl (by omega) (by norm_num) hn h1 (by omega)
        h𝔖 ⟨heM₁', W', hW'⟩ hXW (fun i _ _ ↦ hΩ i) hα hε₅R hreg
      have h2 : 2 * S.L ≤ 27 * S.L ^ eM := Nat.mul_le_mul (by norm_num)
        (Nat.le_self_pow (by omega) _)
      refine (hbase.isBaseRep_backgroundForm G.carrier_le_complexified hmT hΩ h2 hβ₀ hβ₁ href
        (by linarith) hB hB₆ ?_).mono ?_
      · refine le_trans ?_ hε₁₀
        rw [mul_assoc (512 * (S.L : ℝ) ^ 3 * Real.sqrt N)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [hrow hB]
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right hCQ₂ hε)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (by linarith [hrow hB]) ?_
        have := InteriorSchauder.CI_nonneg hβ₀ hβ₁
        rw [referenceBaseConst]
        positivity
    · rw [hν₀]
      exact (hdef hB).2
    · exact hbase.eqOnBondsIn_gauge_minimiserAt (M := fun B ↦ expMul (S.spacing 0 : ℂ)
        (D.backgroundForm hG W.sites V U (Kd.Cd * ε) Kd.B₆ B) U.toConfig)
        H'.hasCollar.Ω_one_subset (fun _ ↦ rfl) (fun B hB ↦ hw hB) (fun B hB ↦ (hdef hB).1)
        (fun B hB ↦ (hdef hB).2) hreal hB
    · simpa using norm_Ad_mul_le_two ((hg x).trans (hCQε.trans (by norm_num)))
        (one_mem G.carrier) X

end MinimiserConstants

end CoreLean.WilsonLoop
