module

public import CoreLean.WilsonLoop.Core.BackgroundLayerConditions
public import CoreLean.WilsonLoop.Core.BoxPairTrivial
public import CoreLean.WilsonLoop.Core.CriticalCurrent
public import CoreLean.WilsonLoop.Core.RootBase
public import CoreLean.WilsonLoop.Core.SequenceTruncate
public import CoreLean.WilsonLoop.Core.SupportComparisonCritical

/-!
# A background regular in the layers as a base for the chain

## Main statements

* `Label.AreSmallOld.layer_base` and `Label.AreSmallOld.layer_base_of_history` give the
  base for the mean transport rule and the constants for the background of a label.
* `DomainSeq.eq_axialMinimiser_averages`: a stationary field in the axial gauge with regular
  averages is their axial minimiser.
* `DomainSeq.eq_axialMinimiser_truncate` proves Core `lem:layer-base`(i) from stationarity
  on the shorter sequence.
* `Label.LayerPlaquettesLE.hasSmallPlaquettesOn_truncate` turns an estimate in the
  lowest layer meeting a plaquette into `eq:layer-base` on the shorter sequence.

## Implementation notes

The shorter sequence uses the same support, with no change of its sites. Stationarity
on this sequence follows from that on the given one
(`DomainSeq.MinimiserHyp.isStationary_truncate`).
The data are the averages of the original field, tested only on the new layers.

## References

Core `lem:layer-base`, `lem:two-minimisers`(i), `prop:comparison`(i), `lem:root-base`,
`prop:history-regular`(ii), `lem:cascade-factor`(i).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex SupportField

variable {N : ℕ} {G : GaugeGroup N}

namespace DomainSeq

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he R}
  {eM₁ R₂ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k}

/-- In Core `lem:layer-base`(i) a support is still a support after truncation. -/
def Support.truncate (W : D.Support eM₁ heM₁ R₂) (n : ℕ) :
    (D.truncate n).Support eM₁ heM₁ R₂ where
  sites := W.sites
  isUnion := W.isUnion
  mem_of_dinf_le x y hy := W.mem_of_dinf_le x y (D.truncate_Ω_subset n 1 hy)

/-- Truncation of the sequence leaves the sites of its support unchanged. -/
@[simp] theorem Support.truncate_sites (W : D.Support eM₁ heM₁ R₂) (n : ℕ) :
    (W.truncate n).sites = W.sites := rfl

/-- **A stationary field in the axial gauge is the axial minimiser of its averages** (Core
`thm:minimiser`(ii), `lem:layer-base`(i)), for any transport rule, if it lies in `𝔘_W(a^v_0)` and
its averages are regular with a constant `a^v_1`. -/
theorem eq_axialMinimiser_averages [NeZero N] [NeZero R] [CompactSpace G.carrier]
    {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {𝔱 : TransportRule G S}
    {W : Finset (Site S.size)} {U : GField G S.size} {a₀v a₁v B₃ : ℝ}
    (H : D.MinimiserHyp hr W hG a₀v a₁v B₃) (hreg : restrict W U ∈ regularFields D W hG a₀v)
    (hax : D.IsAxialGauge 𝔱 hr U) (hcrit : IsStationary D W hG (restrict W U))
    (hV : IsRegularData hr D W (Data.averages hr U) a₁v) :
    restrict W U = axialMinimiser hr D W hG 𝔱 a₀v a₁v (Data.averages hr U) := by
  refine eq_axialMinimiser_of_isCritical H.two_mul_L_le H.containsLayerBlocks
    H.containsΩOneBonds H.minimalOrbit H.a₁v_nonneg hV
    ⟨⟨hreg, restrict_mem_fieldsWithData_averages hr _ _ _⟩, hcrit⟩ ?_
  rwa [IsAxialGaugeOn, Data.background_averages, extend_restrict]

/-- **Core `lem:layer-base`(i)**. For any transport rule, regularity of the averages is
`lem:two-minimisers`(i). Uniqueness in axial gauge identifies the stationary field on the
cut with the axial minimiser of these data. -/
theorem eq_axialMinimiser_truncate [NeZero N] [NeZero R] [CompactSpace G.carrier]
    {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {𝔱 : TransportRule G S}
    {W : Finset (Site S.size)} {U : GField G S.size} {n : ℕ} {a₀v a₁v B₃ α : ℝ}
    (H : (D.truncate n).MinimiserHyp hr W hG a₀v a₁v B₃)
    (hreg : restrict W U ∈ regularFields D W hG a₀v) (hax : D.IsAxialGauge 𝔱 hr U)
    (hcritical_truncate : IsStationary (D.truncate n) W hG (restrict W U))
    (hp : (D.truncate n).HasSmallPlaquettesOn W U α) (hα : 0 ≤ α)
    (hc : (S.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G r S.L)
    (ha : 2 * ((S.L : ℝ) ^ 2 * α) ≤ a₁v) :
    IsRegularData hr (D.truncate n) W (Data.averages hr U) (2 * ((S.L : ℝ) ^ 2 * α)) ∧
      restrict W U = axialMinimiser hr (D.truncate n) W hG 𝔱 a₀v a₁v (Data.averages hr U) := by
  have hV := isRegularData_averages hr (D.truncate n) H.two_mul_L_le H.hasCollar hα hc hp
  exact ⟨hV, eq_axialMinimiser_averages H (regularFields_subset_truncate D n W hG a₀v hreg)
    (hax.of_Ω_subset (D.truncate_Ω_subset n)) hcritical_truncate (hV.mono ha)⟩

/-- **A stationary field is stationary for the shorter sequence** (Core `lem:layer-base`(i), by
`prop:comparison`(i)), on a common support at which the numbers of `thm:minimiser` hold for both. -/
theorem MinimiserHyp.isStationary_truncate [NeZero N] [NeZero R] [CompactSpace G.carrier]
    {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {W : Finset (Site S.size)}
    {U : GField G S.size} {n : ℕ} {a₀v a₁v B₃ : ℝ} (H : D.MinimiserHyp hr W hG a₀v a₁v B₃)
    (Hn : (D.truncate n).MinimiserHyp hr W hG a₀v a₁v B₃)
    (hreg : restrict W U ∈ regularFields D W hG a₀v) (hcrit : IsStationary D W hG (restrict W U)) :
    IsStationary (D.truncate n) W hG (restrict W U) := by
  have h : IsCritical hr D W hG a₀v (Data.averages hr U) (restrict W U) :=
    ⟨⟨hreg, restrict_mem_fieldsWithData_averages hr _ _ _⟩, hcrit⟩
  exact (h.restrict_of_Ω_subset (D.truncate_Ω_subset n) H.two_mul_L_le Hn.two_mul_L_le
    H.hasCollar Hn.hasCollar subset_rfl
    (restrict_mem_fieldsWithData_averages hr _ _ _)).isStationary

end DomainSeq

/-- **Core `eq:layer-base` from `eq:layer-plaquettes-all`**. Growth by at most `L²` per
layer pays for corners above the cut, and monotonicity pays for those below it. -/
theorem Label.LayerPlaquettesLE.hasSmallPlaquettesOn_truncate {C : CubeSystem}
    {n m : ℕ} {ℓ : Label C m} {U : GField G C.size} {α : ℕ → ℝ}
    (h : ℓ.LayerPlaquettesLE U α) (hn : n ≤ m) (ha : 0 ≤ α n)
    (hm : MonotoneOn α (Set.Iic m)) (hg : ∀ i < m, α (i + 1) ≤ (C.L : ℝ) ^ 2 * α i) :
    (ℓ.toDomainSeq.truncate n).HasSmallPlaquettesOn ℓ.supportPlus U (α n) := by
  apply (DomainSeq.hasSmallPlaquettesOn_iff_plaqDevLE ha).2
  rintro j _ ⟨x, μ, ν⟩ hp
  obtain ⟨hμν, hp⟩ := mem_plaquettesIn.1 hp
  by_cases hj : j ≤ n
  · rw [DomainSeq.truncate_Ω_of_le hj] at hp
    exact (h.plaqDev_le_of_subset hg hμν.ne hp).trans
      (mul_le_mul_of_nonneg_right (hm (hj.trans hn) hn hj) (sq_nonneg _))
  · have hx := (mem_inter.1 (hp (mem_plaqCorners_self ..))).2
    rw [DomainSeq.truncate_Ω_of_lt (lt_of_not_ge hj)] at hx
    exact (notMem_empty _ hx).elim

/-- **Core `lem:layer-base`, last statement**, the estimate `eq:layer-base` for a
background from `prop:history-regular`(ii). Of `lem:cascade-factor`(i), only the
one-step case of the upper bound is needed. -/
theorem HistoryNumbers.HistoryLayerPlaquettes.hasSmallPlaquettesOn_truncate
    [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryNumbers C G}
    {m n : ℕ} {ℓ : Label C m} {V : Data G C.toScales} {εbar : ℕ → ℝ} {Kb β₀ : ℝ}
    (h : H.HistoryLayerPlaquettes fun j ↦ Kb * εbar j) (hn : n ≤ m) (hm : 1 ≤ m)
    (F : ℓ.Formation) (hV : F.HasHistory H V) (hχ : H.labelTest ℓ (V m) ≠ 0)
    (hb : 0 ≤ Kb) (ha : ∀ j ≤ m, 0 ≤ εbar j)
    (hg : ∀ i j, i < j → j ≤ C.k → εbar i ≤ εbar j ∧
      εbar j ≤ (1 + β₀) * Real.sqrt ((j : ℝ) - i) * εbar i)
    (hβ : 1 + β₀ ≤ (C.L : ℝ) ^ 2) :
    (ℓ.toDomainSeq.truncate n).HasSmallPlaquettesOn ℓ.supportPlus
      (ℓ.backgroundField H.cubeTest H.𝔱 V) (Kb * εbar n) := by
  refine (h ℓ F V hm hV hχ).hasSmallPlaquettesOn_truncate hn (mul_nonneg hb (ha _ hn)) ?_ ?_
  · intro i hi j hj hij
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    exact mul_le_mul_of_nonneg_left (hg i j hij (le_trans hj ℓ.ord_le)).1 hb
  · intro i hi
    have hstep : εbar (i + 1) ≤ (1 + β₀) * εbar i := by
      simpa using (hg i (i + 1) (Nat.lt_succ_self i) (hi.trans_le ℓ.ord_le)).2
    rw [mul_left_comm ((C.L : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (hstep.trans (mul_le_mul_of_nonneg_right hβ (ha _ hi.le))) hb

variable [NeZero N] [CompactSpace G.carrier]

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
  {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {ν : FlowNumbers}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Y : Finset (Site C.size)}
  {K : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
  {e R : ℕ} [NeZero R] {he : e ≤ C.mT} {D : DomainSeq C.toScales e he R}
  {hM₁ : K.eM₁ ≤ C.mT + C.k} {W : D.Support K.eM₁ hM₁ K.R₂}
  {U : GField G C.size} {α cR CR cQ CQ' : ℝ} {B₄ : ℝ → ℝ}

local notation "π" => C.pi n ℓ.ord_le
local notation "newSeq" => chainNewSeq h𝒳 hL

/-- For a family of bases in Core `lem:layer-base`(ii), the pair `(U,U)` itself is
a base when the form vanishes at the zero parameter. The gauges can be taken constant
at their real values there. -/
theorem IsChainBase.at_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s sℝ : Set E} {F : E → Form1 N C.size} {KΛ t τ : ℝ}
    (h : h𝒳.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y s sℝ U F KΛ t τ)
    (hs : 0 ∈ s) (hr : 0 ∈ sℝ) (hF : F 0 = 0) :
    h𝒳.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y s sℝ U 0 KΛ t τ := by
  have hlink {𝔖 : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27}
      (hb : 𝔖.IsChainBaseAt 𝔟.hr 𝔟.hG ν s sℝ U F t τ) :
      𝔖.IsChainBaseAt 𝔟.hr 𝔟.hG ν s sℝ U (0 : E → Form1 N C.size) t τ := by
    obtain ⟨Z, g, hZ, -, hg, hflow⟩ := hb.gauges
    refine ⟨hb.reference, ⟨Z, fun _ ↦ g 0, hZ, fun _ _ ↦ analyticOnNhd_const,
      fun _ _ ↦ hg _ hr, fun _ _ ↦ ?_⟩, fun _ _ ↦ ?_⟩
    · simpa only [hF, Pi.zero_apply] using hflow 0 hs
    · simpa only [hF, Pi.zero_apply] using hb.unitNorm_le 0 hs
  refine {
    form_mem := fun _ _ ↦ ?_
    real := fun _ _ ↦ ?_
    axial := h.axial
    boxes := h.boxes
    first := hlink h.first
    second := hlink h.second
    third := hlink h.third }
  · simpa only [hF, Pi.zero_apply] using h.form_mem 0 hs
  · simpa only [hF, Pi.zero_apply] using h.real 0 hr

local notation "ε₁" => (2 * ((C.L : ℝ) ^ 2 * α))
local notation "cutData" => (Data.averages 𝔟.hr U)
local notation "cutForm" =>
  (DomainSeq.backgroundForm (D.truncate n) 𝔟.hG W.sites cutData U (Kd.Cd * ε₁) Kd.B₆)

/-- **Core `lem:layer-base`(i),(ii)** on the three standard settings. The hypotheses
on constants are those of `root_base`, with `ε₁ = 2 L² α`. The zero row is allowed and
its form vanishes, giving the pair of the field with itself. -/
theorem layer_base (hO : 𝔟.IsOfMinimiser K) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    (hS : HasSupportMovedMinimiser K 𝔟.hr 𝔟.hG Kd)
    (hRef : K.IsLocalReferenceConstants 𝔟.hG 𝔟.eMc cR CR) (hCR : 1 ≤ CR)
    (hQ : K.HasReferenceBases 𝔟.hr 𝔟.hG Kd ν 𝔟.eMc cQ CQ')
    (hc : K.B₃ * cQ ≤ cR) (hC : max (CR * K.B₃) (2 * Kd.B₆ * Kd.Cd) ≤ CQ')
    (hbox : K.HasRootBoxGauges 𝔟.hG B₄) (hβ : 0 < (1 + ν.βd) / 2) (hβ' : (1 + ν.βd) / 2 < 1)
    (hR : C.L ≤ C.R n) (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔟 ((π).unionSites Y₁) ((π).unionSites Y₂) ((π).unionSites Y₃) Y)
    (hec : 𝔟.eMc ≤ e) (hsize : C.eM ≤ e ∨ restrict W.sites U = 1) (hsep : 27 ≤ R)
    (hW : Y ⊆ W.sites) (hΩ : ∀ i, (newSeq).Ω i ∩ Y ⊆ D.Ω i)
    (hreg : restrict W.sites U ∈ regularFields D W.sites 𝔟.hG K.a₀v)
    (hax : D.IsAxialGauge (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.hr U)
    (hcritical_truncate : IsStationary (D.truncate n) W.sites 𝔟.hG (restrict W.sites U))
    (hp : (D.truncate n).HasSmallPlaquettesOn W.sites U α) (hα : 0 ≤ α)
    (hc₂ : ε₁ ≤ 2 * regAvgSmallConst G 𝔟.r C.L) (hεstar : ε₁ ≤ K.εStar Kd 𝔟.eMc)
    (hεq : ε₁ ≤ cQ) (hεg : ε₁ ≤ (8 * CQ')⁻¹)
    (hεM : ε₁ ≤ K.a₁v * K.R₂ * K.M₁ / (54 * C.M)) :
    IsRegularData 𝔟.hr (D.truncate n) W.sites cutData ε₁ ∧
      restrict W.sites U = axialMinimiser 𝔟.hr (D.truncate n) W.sites 𝔟.hG
        (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) K.a₀v K.a₁v cutData ∧
      h𝒳.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y (rowPolydiscC G _ (Kd.Cd * ε₁))
        (rowPolydisc G _ (Kd.Cd * ε₁)) U cutForm (216 * max 1 (B₄ ((1 + ν.βd) / 2) / K.B₃))
        (CR * K.B₃ * ε₁) (CQ' * ε₁) ∧
      h𝒳.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y
        (rowPolydiscC G (LBond (D.truncate n).toSeqDom) (Kd.Cd * ε₁))
        (rowPolydisc G _ (Kd.Cd * ε₁)) U 0 (216 * max 1 (B₄ ((1 + ν.βd) / 2) / K.B₃))
        (CR * K.B₃ * ε₁) (CQ' * ε₁) := by
  have hε : 0 ≤ ε₁ := by positivity
  have hεa := (hO.Cd'_mul_le_of_le_εStar hεstar).trans_eq hO.a₁v_eq
  have hfit := K.fits_of_le rfl 𝔟.heMc hO.R₂_mul_M₁_le (by omega) hec (D.truncate n)
  have H := hK.minimiserHyp hfit (W.truncate n)
  rw [DomainSeq.Support.truncate_sites] at H
  obtain ⟨hV, hU⟩ := DomainSeq.eq_axialMinimiser_truncate H hreg hax hcritical_truncate
    hp hα (le_of_mul_le_mul_left hc₂ (by norm_num)) (Kd.le_of_Cd'_mul_le hε hεa)
  have hcut (i) : (newSeq).Ω i ∩ Y ⊆ (D.truncate n).Ω i := by
    by_cases hi : i ≤ n
    · rw [DomainSeq.truncate_Ω_of_le hi]
      exact hΩ i
    · have hi' : (newSeq).Ω i = ∅ :=
        subset_empty.1 (((newSeq).Ω_anti (Nat.lt_of_not_ge hi)).trans_eq chainNewSeq_Ω_succ)
      simp [hi']
  have hb := root_base (W := W.truncate n) hO hK hS hRef hCR hQ hc hC hbox hβ hβ'
    hR h1 hn hY₁ hY₂ hY₃ hY hec (hsize.imp_right Or.inr) hsep hW hcut hε hεq hεg hεM hεa hV hU
  have hρ := mul_nonneg Kd.Cd_nonneg hε
  refine ⟨hV, hU, hb.1, hb.1.at_zero (zero_mem_rowPolydiscC hρ) (zero_mem_rowPolydisc hρ) ?_⟩
  have hzero := (D.truncate n).complexAxialForm_self 𝔟.hG W.sites cutData U (Kd.Cd * ε₁) Kd.B₆
  rw [DomainSeq.complexAxialForm, layerRows_self] at hzero
  exact hzero

section History

variable {m : ℕ} {ℓ' : Label C m} {H : HistoryNumbers C G} {V : Data G C.toScales}
  {Kb β₀ : ℝ} {εbar : ℕ → ℝ}

local notation "εb" => (2 * ((C.L : ℝ) ^ 2 * (Kb * εbar n)))
local notation "historyForm" =>
  (DomainSeq.backgroundForm (ℓ'.toDomainSeq.truncate n) 𝔟.hG ℓ'.supportPlus
    cutData U (Kd.Cd * εb) Kd.B₆)

/-- **Core `lem:layer-base` for a label of order `m ≥ n`**. At its background, the
history estimate supplies the plaquette hypothesis on the shorter sequence. The two
constants of the base are `2 L² K_b C_Q ε̄_n` and `2 L² K_b C'_Q ε̄_n`. -/
theorem layer_base_of_history (hO : 𝔟.IsOfMinimiser K) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    (hS : HasSupportMovedMinimiser K 𝔟.hr 𝔟.hG Kd)
    (hRef : K.IsLocalReferenceConstants 𝔟.hG 𝔟.eMc cR CR) (hCR : 1 ≤ CR)
    (hQ : K.HasReferenceBases 𝔟.hr 𝔟.hG Kd ν 𝔟.eMc cQ CQ')
    (hc : K.B₃ * cQ ≤ cR) (hC : max (CR * K.B₃) (2 * Kd.B₆ * Kd.Cd) ≤ CQ')
    (hbox : K.HasRootBoxGauges 𝔟.hG B₄) (hβ : 0 < (1 + ν.βd) / 2) (hβ' : (1 + ν.βd) / 2 < 1)
    (hR : C.L ≤ C.R n) (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔟 ((π).unionSites Y₁) ((π).unionSites Y₂) ((π).unionSites Y₃) Y)
    (hm : n ≤ m) (hW : Y ⊆ ℓ'.supportPlus) (hΩ : ∀ i, (newSeq).Ω i ∩ Y ⊆ ℓ'.Ω i)
    (hreg : restrict ℓ'.supportPlus U ∈ regularFields ℓ'.toDomainSeq ℓ'.supportPlus 𝔟.hG K.a₀v)
    (hax : ℓ'.toDomainSeq.IsAxialGauge (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.hr U)
    (hcritical_truncate : IsStationary (ℓ'.toDomainSeq.truncate n) ℓ'.supportPlus 𝔟.hG
      (restrict ℓ'.supportPlus U))
    (hU : U = ℓ'.backgroundField H.cubeTest H.𝔱 V)
    (hH : H.HistoryLayerPlaquettes fun j ↦ Kb * εbar j)
    (T : ℓ'.Formation) (hV : T.HasHistory H V) (hχ : H.labelTest ℓ' (V m) ≠ 0)
    (hb : 0 ≤ Kb) (ha : ∀ j ≤ m, 0 ≤ εbar j)
    (hg : ∀ i j, i < j → j ≤ C.k → εbar i ≤ εbar j ∧
      εbar j ≤ (1 + β₀) * Real.sqrt ((j : ℝ) - i) * εbar i)
    (hβ₀ : 1 + β₀ ≤ (C.L : ℝ) ^ 2)
    (hc₂ : εb ≤ 2 * regAvgSmallConst G 𝔟.r C.L) (hεstar : εb ≤ K.εStar Kd 𝔟.eMc)
    (hεq : εb ≤ cQ) (hεg : εb ≤ (8 * CQ')⁻¹)
    (hεM : εb ≤ K.a₁v * K.R₂ * K.M₁ / (54 * C.M)) :
    (ℓ'.toDomainSeq.truncate n).HasSmallPlaquettesOn ℓ'.supportPlus U (Kb * εbar n) ∧
      h𝒳.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y (rowPolydiscC G _ (Kd.Cd * εb))
        (rowPolydisc G _ (Kd.Cd * εb)) U historyForm (216 * max 1 (B₄ ((1 + ν.βd) / 2) / K.B₃))
        (2 * (C.L : ℝ) ^ 2 * Kb * (CR * K.B₃) * εbar n)
        (2 * (C.L : ℝ) ^ 2 * Kb * CQ' * εbar n) := by
  have hp := hH.hasSmallPlaquettesOn_truncate hm (by omega) T hV hχ hb ha hg hβ₀
  rw [← hU] at hp
  obtain ⟨W, hsites⟩ := hO.exists_support_toDomainSeq_eq_supportPlus ℓ'
  rw [← hsites] at hW hreg hcritical_truncate hp ⊢
  have h := layer_base (W := W) hO hK hS hRef hCR hQ hc hC hbox hβ hβ' hR h1 hn hY₁ hY₂
    hY₃ hY 𝔟.eMc_le_eM (Or.inl le_rfl) le_rfl hW hΩ hreg hax hcritical_truncate hp
    (mul_nonneg hb (ha n hm)) hc₂ hεstar hεq hεg hεM
  have heq (A : ℝ) : 2 * (C.L : ℝ) ^ 2 * Kb * A * εbar n = A * εb := by ring
  rw [heq, heq]
  exact ⟨hp, h.2.2.1⟩

end History

end Label.AreSmallOld

end CoreLean.WilsonLoop
