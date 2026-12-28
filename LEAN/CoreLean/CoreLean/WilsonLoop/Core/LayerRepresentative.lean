module

public import CoreLean.WilsonLoop.Core.LayerBase
public import CoreLean.WilsonLoop.Core.LayerRepresentativeBase

/-!
# A first representative over a background which is regular in the layers

Core `lem:layer-representative`: in the setting of `lem:layer-base`, the background `Û` and the
moved minimiser `W₀ = e^{ia₀𝓗(𝔟_B)}Û` of the *given* sequence of domains form a base for the chain,
for rows `B` which are small layer by layer (`eq:layer-weighted-data`).

## Main statements

* **`Label.AreSmallOld.layer_representative`: `lem:layer-representative`**, the first statement, in
  the three settings of the chain.  The last statement, `eq:layer-weighted-data` from bounds of the
  rows on the layers, is `DomainSeq.layerWeightedLE_of_layerwise`.

## Implementation notes

* **The constant `K_lr`.**  `MinimiserConstants.exists_hasLayerBases` chooses a number `K₁` before
  the scales, the domains and the data.  With the constant `t = 2L²C_Qα` of the field `Û`,
  `C_Q = C_R B₃`, every `K_lr ≥ K₁ max {1, 2L²C_Q}` will do.
* **The constants of the setting** are those of `Label.AreSmallOld.layer_base`, which gives the
  conditions on `Û` alone.
* **`ε̂` and `ϑ_f`** do not occur.  The averages of `Û` are regular with `ε̂ ≤ ε_B`, hence with
  `ε_B`, and this is what the proof uses.

## References

* Core `lem:layer-representative`, `lem:layer-base`, `def:chain-base`, `eq:layer-weighted-data`,
  `thm:minimiser`(ii), `prop:comparison`(i).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open RetainedVariational SequenceIndex SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
  {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {ν : FlowNumbers}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Y : Finset (Site C.size)}
  {K : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
  {e R : ℕ} [NeZero R] {he : e ≤ C.mT} {D : DomainSeq C.toScales e he R}
  {hM₁ : K.eM₁ ≤ C.mT + C.k} {W : D.Support K.eM₁ hM₁ K.R₂}
  {U : GField G C.size} {α cR CR cQ CQ' K₁ Klr εB σ : ℝ} {β : ℕ → ℝ} {B₄ : ℝ → ℝ}

local notation "π" => C.pi n ℓ.ord_le
local notation "newSeq" => chainNewSeq h𝒳 hL
local notation "ε₁" => (2 * ((C.L : ℝ) ^ 2 * α))

/-- **Core `lem:layer-representative`, the first statement.**  In the setting of `lem:layer-base`
(`layer_base`, with its conditions on the constants), let `Û`, here `U`, be stationary for the given
sequence `D` on its support, let its averages on the layers of `D` be regular with a constant `ε_B`,
`C'_d ε_B ≤ a^v_1`, and let `σ ≥ 0` and `0 ≤ β_0 ≤ … ≤ β_n` satisfy `K_lr(α + β_n + σ) ≤ 1`.  Then
the restrictions to `Y` of `Û` and `W₀ = e^{ia₀𝓗(𝔟_B)}Û` form a base for the chain with the
constants `2L²C_Qα`, `C_Q = C_R B₃`, and `K_lr(α + β_n)`.  Here `𝓗` is the function of the given
sequence, and `B` ranges over the rows in `𝔤^c` with `‖B(c)‖ ≤ C_d ε_B` for all `c` which satisfy
`eq:layer-weighted-data` at the points whose blocks contain a site of `Y`; the transformation of the
base is holomorphic in `B`, with values in `G` for `B` in `𝔤`. -/
theorem layer_representative (hO : 𝔟.IsOfMinimiser K) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    (hS : HasSupportMovedMinimiser K 𝔟.hr 𝔟.hG Kd)
    (hRef : K.IsLocalReferenceConstants 𝔟.hG 𝔟.eMc cR CR) (hCR : 1 ≤ CR)
    (hQ : K.HasReferenceBases 𝔟.hr 𝔟.hG Kd ν 𝔟.eMc cQ CQ')
    (hc : K.B₃ * cQ ≤ cR) (hC : max (CR * K.B₃) (2 * Kd.B₆ * Kd.Cd) ≤ CQ')
    (hbox : K.HasRootBoxGauges 𝔟.hG B₄) (hβ : 0 < (1 + ν.βd) / 2) (hβ' : (1 + ν.βd) / 2 < 1)
    (hLR : K.HasLayerBases 𝔟.hr 𝔟.hG Kd ν 𝔟.eMc K₁) (hK₁ : 0 ≤ K₁)
    (hKlr : K₁ * max 1 (2 * (C.L : ℝ) ^ 2 * (CR * K.B₃)) ≤ Klr)
    (hR : C.L ≤ C.R n) (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔟 ((π).unionSites Y₁) ((π).unionSites Y₂) ((π).unionSites Y₃) Y)
    (hec : 𝔟.eMc ≤ e) (hsize : C.eM ≤ e ∨ restrict W.sites U = 1) (hsep : 27 ≤ R)
    (hW : Y ⊆ W.sites) (hΩ : ∀ i, (newSeq).Ω i ∩ Y ⊆ D.Ω i)
    (hreg : restrict W.sites U ∈ regularFields D W.sites 𝔟.hG K.a₀v)
    (hax : D.IsAxialGauge (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.hr U)
    (hcrit : IsStationary D W.sites 𝔟.hG (restrict W.sites U))
    (hp : (D.truncate n).HasSmallPlaquettesOn W.sites U α) (hα : 0 ≤ α)
    (hc₂ : ε₁ ≤ 2 * regAvgSmallConst G 𝔟.r C.L) (hεstar : ε₁ ≤ K.εStar Kd 𝔟.eMc)
    (hεq : ε₁ ≤ cQ) (hεg : ε₁ ≤ (8 * CQ')⁻¹)
    (hεM : ε₁ ≤ K.a₁v * K.R₂ * K.M₁ / (54 * C.M))
    (hεB : 0 ≤ εB) (hεBa : Kd.Cd' * εB ≤ K.a₁v)
    (hV : IsRegularData 𝔟.hr D W.sites (Data.averages 𝔟.hr U) εB) (hσ : 0 ≤ σ) (hβ₀ : 0 ≤ β 0)
    (hβm : MonotoneOn β (Set.Iic n)) (hsmall : Klr * (α + β n + σ) ≤ 1) :
    h𝒳.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y (D.layerPolydiscC G Y Kd.δ₂ n σ β (Kd.Cd * εB))
      (D.layerPolydisc G Y Kd.δ₂ n σ β (Kd.Cd * εB)) U
      (D.backgroundForm 𝔟.hG W.sites (Data.averages 𝔟.hr U) U (Kd.Cd * εB) Kd.B₆)
      (216 * max 1 (B₄ ((1 + ν.βd) / 2) / K.B₃)) (2 * (C.L : ℝ) ^ 2 * (CR * K.B₃) * α)
      (Klr * (α + β n)) := by
  have hfit := K.fits_of_le rfl 𝔟.heMc hO.R₂_mul_M₁_le (by omega) hec D
  have H := hK.minimiserHyp hfit W
  have Hn := hK.minimiserHyp
    (K.fits_of_le rfl 𝔟.heMc hO.R₂_mul_M₁_le (by omega) hec (D.truncate n)) (W.truncate n)
  rw [DomainSeq.Support.truncate_sites] at Hn
  have hε' := Kd.le_of_Cd'_mul_le hεB hεBa
  have hU := DomainSeq.eq_axialMinimiser_averages H hreg hax hcrit (hV.mono hε')
  have hbase := hS D hfit hM₁ W
    (hO.L_mul_R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos hec)) hsep _ _ εB hεB hεBa hV (by
      rw [hU]
      exact H.isMinimal_axialMinimiser _ (hV.mono hε')) U rfl
  -- the field alone
  have hcrit' : IsCritical 𝔟.hr D W.sites 𝔟.hG K.a₀v (Data.averages 𝔟.hr U) (restrict W.sites U) :=
    ⟨⟨hreg, restrict_mem_fieldsWithData_averages 𝔟.hr _ _ _⟩, hcrit⟩
  have hcut := (hcrit'.restrict_of_Ω_subset (D.truncate_Ω_subset n) H.two_mul_L_le Hn.two_mul_L_le
    H.hasCollar Hn.hasCollar subset_rfl
    (restrict_mem_fieldsWithData_averages 𝔟.hr _ _ _)).isStationary
  have hb := (layer_base (ℓ := ℓ) (h𝒳 := h𝒳) (hL := hL) hO hK hS hRef hCR hQ hc hC hbox hβ hβ' hR h1
    hn hY₁ hY₂ hY₃ hY hec hsize hsep hW hΩ hreg hax hcut hp hα hc₂ hεstar hεq hεg hεM).2.2.2
  have ht : CR * K.B₃ * ε₁ = 2 * (C.L : ℝ) ^ 2 * (CR * K.B₃) * α := by ring
  rw [ht] at hb
  -- the constant
  have hCRB : 0 ≤ CR * K.B₃ := mul_nonneg (zero_le_one.trans hCR) K.B₃_nonneg
  have hβn : 0 ≤ β n := hβ₀.trans (hβm (Set.mem_Iic.2 n.zero_le) (Set.mem_Iic.2 le_rfl) n.zero_le)
  have hle {x : ℝ} (hx : 0 ≤ x) :
      K₁ * (2 * (C.L : ℝ) ^ 2 * (CR * K.B₃) * α + x) ≤ Klr * (α + x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hKlr (add_nonneg hα hx))
    rw [mul_assoc K₁]
    refine mul_le_mul_of_nonneg_left ?_ hK₁
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hα)
      (le_mul_of_one_le_left hx (le_max_left _ _))
  -- the three settings
  obtain ⟨h₁, h₂, h₃⟩ := forall_setting (h𝒳 := h𝒳) (hL := hL) (K := K)
    (Q := fun 𝔖 ↦ IsReferenceField 𝔖 𝔟.hG (2 * (C.L : ℝ) ^ 2 * (CR * K.B₃) * α)
        (restrict 𝔖.X U) →
      𝔖.IsChainBaseAt 𝔟.hr 𝔟.hG ν (D.layerPolydiscC G Y Kd.δ₂ n σ β (Kd.Cd * εB))
        (D.layerPolydisc G Y Kd.δ₂ n σ β (Kd.Cd * εB)) U
        (D.backgroundForm 𝔟.hG W.sites (Data.averages 𝔟.hr U) U (Kd.Cd * εB) Kd.B₆)
        (2 * (C.L : ℝ) ^ 2 * (CR * K.B₃) * α) (Klr * (α + β n)))
    hO h1 hn hY₁ hY₂ hY₃ hY fun {𝔖 Y₀} href hsupp hX hD h𝔖 ↦ by
      refine (hLR rfl C.two_le_mT (by have := 𝔟.eMc_add_two_le; omega) hsupp href.Ω_succ hec hsep W
        hX hW (fun i ↦ (inter_subset_inter (hD i) hX).trans (hΩ i)) hεB hεBa hV hU (by positivity)
        h𝔖 (fun x hx m hm ↦ ?_) hσ hβn
        (fun i hi ↦ hβm (Set.mem_Iic.2 hi) (Set.mem_Iic.2 le_rfl) hi) ?_).mono (hle hβn)
      · exact hb.chainStep_eq_one (href.X_eq ▸ CubeGrid.isUnion_enlargeSites _ _ _) hX hx
          (hm.trans_le (((newSeq).toDomSeq.mem_iff x _).1
            ((newSeq).mem_toDomSeq_Ω.2 (hD _ (𝔖.D.mem_toDomSeq_Ω.1 (𝔖.D.toDomSeq.mem_sc x))))))
      · rw [add_assoc] at hsmall ⊢
        exact (hle (add_nonneg hβn hσ)).trans hsmall
  exact {
    form_mem := fun _ hB c _ ↦ hbase.backgroundForm_mem_lieC hB.1 c.1 c.2
    real := fun _ hB c _ ↦ hbase.isGField_backgroundForm hB.1 c.1 c.2
    axial := hb.axial
    boxes := hb.boxes
    first := h₁ hb.first.reference
    second := h₂ hb.second.reference
    third := h₃ hb.third.reference }

end CoreLean.WilsonLoop.Label.AreSmallOld
