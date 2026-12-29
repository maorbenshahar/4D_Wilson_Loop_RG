module

public import CoreLean.WilsonLoop.Core.ConstructionClassRoots
public import CoreLean.WilsonLoop.Core.ChainSourceFrame
public import CoreLean.WilsonLoop.Core.StepWordExpansion

/-!
# The third reading of a construction

Core `def:evaluation-pairs`(ii), `prop:third-pair`(i). The pair of the frame
and its simultaneous real transform agree with the glued reading at interior
bonds. To compare the stored currents even at boundary bonds, we also give
the result for a frame continued by undoing the gauge of the third configuration.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Label SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {A : ConstructionNumbers C G} {n : ℕ} {ℓ : Label C n}
  {d : ConstructionChain A ℓ} {f : d.Fields} {W₂ W₁ : Config N C.size}
  {k₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {D : ThirdPairData N C.toScales} {X Y : Finset (Site C.size)} {F : GField G C.size}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] [CompactSpace G.carrier] in
/-- The simultaneous transforms of `def:evaluation-pairs` form an orbit. -/
theorem currentOrbit_gauge {hG : G.LieInput} {q : PairOn N X} {U V : SupportField G X}
    (h : (q, U) ∈ currentOrbit (C := C) hG X W₁ V) (u : Site C.size → G.carrier) :
    (q.gauge (fun x ↦ u x), U.gauge u) ∈ currentOrbit (C := C) hG X W₁ V := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
  refine ⟨u * v, ?_⟩
  rw [PairOn.gauge_gauge, SupportField.gauge_gauge]
  rfl

namespace ConstructionChain

/-- The coarse reading set lies in the third domain on either grid
(Core `def:evaluation-pairs`(ii)). -/
theorem readSites_subset (d : ConstructionChain A ℓ) : d.readSites ⊆ d.regions.first :=
  d.grid.elim (fun h ↦ h.ge) fun h ↦ (ℓ.unionSites_subset_fineEnlarge _).trans h.1.ge

namespace Fields

/-- Identify the third pair of `prop:third-pair` with the operation, including
the half-scale minimisers of the same term. The family may vary the third
configuration, its frame gauge and its inner gauge as in `prop:third-pair-base`. -/
theorem isThird_of_operation
    {β β' t e eb α₀ : ℝ} {cr V : Config N C.size}
    {H₁ H₂ y₁ S₀ T₁ U H : Form1 N C.size} {v : Site C.size → GLN}
    {w : Site C.size → G.carrier}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    (hop : ℓ.IsThirdPairOperation d.P d.components d.reading A.boundary.hG A.boundary.eMc
      β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ U H v w h₀ D)
    (hc : EqOnBondsIn d.readSites D.third f.c₁)
    (hb : EqOnBondsIn d.readSites D.base f.centre.chain.base.toConfig)
    (hh : ∀ T ∈ ℓ.componentsIn d.components d.readSites,
      EqOnBondsIn (ℓ.oldNbhd T (d.P.oldOrder n) 3) D.half
        ((ℓ.boxHalfMinimiser d.P T d.stages (ℓ.boxGaugedData d.P.toOperationParams T
          (d.rotation T) (d.referenceData T) (d.lastData T))).extend 1).toConfig) :
    f.IsThird W₁ D.frameGauge D ∧
      ∃ F : GField G C.size, F.toConfig = D.gaugeField := by
  obtain ⟨F, _, hF, _⟩ := hop.exists_gaugeField_and_centreGauge 0 1
  refine ⟨⟨hc, rfl, hb, hh, ?_⟩, F, hF⟩
  exact ⟨β, β', t, e, eb, α₀, cr, V, H₁, H₂, y₁, S₀, T₁, U, H, v, w, h₀, hop⟩

namespace IsThird

variable (h : f.IsThird W₁ k₁ D)
include h

/-- The data of the transition away from the hole in Core `prop:third-pair`(i).
The box gauge is real and the transformation in the third link is complex. -/
theorem frame_data :
    ∃ v H, ℓ.IsThirdPairData d.P d.components d.reading A.boundary.eMc v H D ∧
      (∀ x, D.boxGauge x ∈ G.carrier) ∧
      EqOnBondsIn (d.readSites \ D.hole) D.third (W₁.gauge D.frameGauge) ∧
      G.carrier ≤ G.complexified := by
  obtain ⟨β, β', t, e, eb, α₀, fields⟩ := h.operation
  obtain ⟨cr, V, H₁, H₂, y₁, S₀, T₁, F, H, gauges⟩ := fields
  obtain ⟨v, w, h₀, op⟩ := gauges
  exact ⟨_, _, op.isThirdPairData, op.isThirdPairData.boxGauge_mem op.isSecondBoxes.gauge_mem,
    op.isThirdPairInput.third_eq, op.carrier_le_complexified⟩

/-- The glued reading when a site lies at or inside the closed cutoff
of Core `def:evaluation-pairs`(ii). -/
theorem mem_readings_of_near (hF : F.toConfig = D.gaugeField)
    (hx : X ⊆ d.readSites) (hn : (X ∩ d.nearSites).Nonempty) :
    (D.pair A.boundary.hG X, restrict X F) ∈ f.readings W₂ W₁ k₁ X :=
  .inr (.inr (.inr ⟨hx, hn, D, F, h, hF, mem_currentOrbit ..⟩))

/-- Core `prop:third-pair`(i). Far from the hole the two gauge fields are
related by the real box transformation, including inside a box. -/
theorem far_gauge (hF : F.toConfig = D.gaugeField)
    (hx : X ⊆ d.readSites) (hd : Disjoint X d.nearSites) :
    ∃ v : Site C.size → G.carrier, (∀ x, (v x : GLN) = D.boxGauge x) ∧
      restrict X F = (restrict X f.centre.chain.base).gauge v := by
  obtain ⟨_, _, ht, hv, -⟩ := h.frame_data
  refine ⟨fun x ↦ ⟨_, hv x⟩, fun _ ↦ rfl, ?_⟩
  have out {x} (hm : x ∈ X) : x ∉ siteNbhd D.hole D.radius := by
    rw [ht.hole_eq, ht.radius_eq]
    exact fun hz ↦ disjoint_left.1 hd hm (siteNbhd_mono Subset.rfl
      (Nat.mul_le_mul_right _ (Nat.le_succ _)) hz)
  funext b
  apply Subtype.ext
  change F.toConfig b.1.1 b.1.2 = (f.centre.chain.base.toConfig.gauge D.boxGauge) b.1.1 b.1.2
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 b.2
  rw [hF, ThirdPairData.gaugeField_eq_gauge (out h₁) (out h₂)]
  exact (h.base.gauge fun _ _ ↦ rfl) b.1 (bondsIn_mono hx b.2)

private theorem far_config {W : Config N C.size}
    (hc : EqOnBondsIn (Y \ D.hole) D.third (W.gauge D.frameGauge))
    (hx : X ⊆ Y) (hd : Disjoint X d.nearSites) :
    EqOnBondsIn X D.config (W.gauge D.boxGauge) := by
  obtain ⟨_, _, ht, -⟩ := h.frame_data
  apply (ThirdPairData.eqOnBondsIn_config_frame ht.isSmoothCutoff hc).mono
  intro x hm
  refine mem_sdiff.2 ⟨hx hm, fun hz ↦ disjoint_left.1 hd hm ?_⟩
  rw [ht.hole_eq] at hz
  exact siteNbhd_mono Subset.rfl (Nat.mul_le_mul_right _ (by omega)) hz

/-- On any far domain the reading is a real transform of the frame in
the sense of `def:chain-entries`(iii), with currents on interior bonds. -/
theorem far_frame (hF : F.toConfig = D.gaugeField)
    (hx : X ⊆ d.readSites) (hd : Disjoint X d.nearSites) :
    ∃ q : PairOn N X, (q, restrict X F) ∈ currentOrbit (C := C) A.boundary.hG X W₁
      (restrict X f.centre.chain.base) ∧ (D.pair A.boundary.hG X).EqOnInterior q := by
  obtain ⟨v, hv, he⟩ := h.far_gauge hF hx hd
  obtain ⟨_, _, _, _, hc, -⟩ := h.frame_data
  have eq := h.far_config hc hx hd
  have hm : ∀ x, D.boxGauge x ∈ G.carrier := fun x ↦ hv x ▸ (v x).2
  have heq := eq.eqOnInterior_ofCurrent (C.spacing 0) A.boundary.hG
  rw [PairOn.ofCurrent_gauge_of_mem_carrier _ _ _ hm] at heq
  refine ⟨_, ⟨v, ?_⟩, heq⟩
  rw [he, funext hv]

/-- The one-site margin in the cutoff of `def:evaluation-pairs`(ii) covers
all plaquettes touching a bond. A frame given on that neighbourhood thus
gives equality even for the stored boundary entries of `PairOn`. -/
theorem mem_currentOrbit_of_far {W : Config N C.size}
    (hF : F.toConfig = D.gaugeField) (hx : X ⊆ d.readSites) (hd : Disjoint X d.nearSites)
    (hc : EqOnBondsIn (siteNbhd X 1 \ D.hole) D.third (W.gauge D.frameGauge)) :
    (D.pair A.boundary.hG X, restrict X F) ∈
      currentOrbit (C := C) A.boundary.hG X W (restrict X f.centre.chain.base) := by
  obtain ⟨v, hv, he⟩ := h.far_gauge hF hx hd
  obtain ⟨_, _, ht, -⟩ := h.frame_data
  have eq := ThirdPairData.eqOnBondsIn_config_frame ht.isSmoothCutoff hc
  have hcfg : EqOnBondsIn (siteNbhd X 1) D.config (W.gauge D.boxGauge) := by
    apply eq.mono
    intro x hm
    obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hm
    refine mem_sdiff.2 ⟨hm, fun hz ↦ disjoint_left.1 hd hy ?_⟩
    rw [ht.hole_eq] at hz
    have ha := Nat.mul_le_mul_right (C.L ^ d.P.oldOrder n)
      (show 6 * C.L ^ A.boundary.eMc - 2 ≤ 8 * C.L ^ A.boundary.eMc by omega)
    have hp := pow_pos C.L_pos (d.P.oldOrder n)
    apply mem_siteNbhd_of_dinf_le hz hxy
    rw [Nat.add_mul, one_mul]
    omega
  refine ⟨v, ?_⟩
  have hm : ∀ x, D.boxGauge x ∈ G.carrier := fun x ↦ hv x ▸ (v x).2
  rw [ThirdPairData.pair, PairOn.ofCurrent_congr _ _ hcfg,
    PairOn.ofCurrent_gauge_of_mem_carrier _ _ _ hm, he, funext hv]

/-- Restrict the glued orbit, possibly from a near domain, to a far
domain. The output uses the third frame continued by `c₁^{k₁⁻¹}`.
This fixes the values read by currents across the boundary of `Y₁`. -/
theorem restrict_of_far {q : PairOn N Y} {U : SupportField G Y}
    (hF : F.toConfig = D.gaugeField)
    (hp : (q, U) ∈ currentOrbit (C := C) A.boundary.hG Y D.config (restrict Y F))
    (hy : Y ⊆ d.readSites) (hxy : X ⊆ Y) (hd : Disjoint X d.nearSites) :
    (q.restrict hxy, restrict X (U.extend 1)) ∈
      f.readings W₂ (D.third.gauge k₁⁻¹) k₁ X := by
  have hx := hxy.trans hy
  have ho := h.mem_currentOrbit_of_far (W := D.third.gauge k₁⁻¹) hF hx hd (by
    rw [h.frame, Config.gauge_gauge, mul_inv_cancel, Config.gauge_one])
  obtain ⟨u, hu⟩ := currentOrbit_restrict hp hxy
  rw [hu]
  exact .inr (.inr (.inl ⟨hx, hd, currentOrbit_gauge ho u⟩))

/-- The continuation used in `restrict_of_far` is still the same frame
on its domain (Core `def:chain-entries`). For the finer grid we identify
the third configuration also on the extra layer outside the reading set. -/
theorem isOver_continuation {q : PairOn N Y} {U : SupportField G Y} {B : Form1 N C.size}
    (ho : f.IsOver q U B W₂ W₁ k₁)
    (hc : ∀ b ∈ bondsIn d.regions.first, b ∉ bondsIn d.readSites →
      D.third b.1 b.2 = f.c₁ b.1 b.2) :
    f.IsOver q U B W₂ (D.third.gauge k₁⁻¹) k₁ := by
  have heq : EqOnBondsIn d.regions.first D.third f.c₁ := fun b hb ↦
    if hr : b ∈ bondsIn d.readSites then h.third b hr else hc b hb hr
  have he := (heq.mono sdiff_subset).trans ho.frame₁.eq_gauge
  have he' := he.gauge (u := k₁⁻¹) (v := k₁⁻¹) fun _ _ ↦ rfl
  rw [Config.gauge_gauge_inv] at he'
  obtain ⟨T, ht, heq⟩ := ho.frame₁.exists_form
  exact { ho with frame₁ := ⟨⟨T, ht, he'.trans heq⟩, ho.frame₁.mem_complexified,
    ho.frame₁.eq_gauge.trans (he'.symm.gauge fun _ _ ↦ rfl)⟩ }

end IsThird

end Fields

end ConstructionChain

end CoreLean.WilsonLoop
