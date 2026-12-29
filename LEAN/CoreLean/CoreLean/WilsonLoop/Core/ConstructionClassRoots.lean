module

public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.ConstructionClassChain
public import CoreLean.WilsonLoop.Core.TrivialLandauBase

/-!
# Currents and restriction of the roots of the constructions

Core `def:evaluation-pairs` and `lem:base-current`(ii). The current of a restricted
configuration is recovered on interior bonds, including after the simultaneous
transform. For minimisers even the witness for membership restricts unchanged.
The choice of third reading, on the other hand, depends on the reading set.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label RetainedVariational SequenceIndex SupportField

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {X Y : Finset (Site C.size)}
  {W : Config N C.size} {q : PairOn N X} {U : SupportField G X} {hG : G.LieInput}

/-- The untransformed reading of `def:evaluation-pairs`(i),(ii). -/
theorem mem_currentOrbit (hG : G.LieInput) (W : Config N C.size) (U : SupportField G X) :
    (PairOn.ofCurrent (C.spacing 0) hG X W, U) ∈ currentOrbit (C := C) hG X W U := by
  refine ⟨1, ?_⟩
  change _ = ((PairOn.ofCurrent (C.spacing 0) hG X W).gauge 1, U.gauge 1)
  rw [PairOn.gauge_one, SupportField.gauge_one]

/-- Every simultaneous transform still carries its current on the interior
(Core `lem:base-current`(ii)). -/
theorem eqOnInterior_of_mem_currentOrbit {F : SupportField G X}
    (h : (q, U) ∈ currentOrbit (C := C) hG X W F) :
    q.EqOnInterior (q.basePair (C.spacing 0) hG 0) := by
  obtain ⟨u, hu⟩ := h
  rw [(Prod.mk.inj hu).1, ← PairOn.ofCurrent_gauge_of_mem_carrier _ hG _
    (u := fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (fun x ↦ (u x).2)]
  exact PairOn.eqOnInterior_basePair_ofCurrent ..

/-- Restricting a reading commutes with both gauge actions
(Core `def:evaluation-pairs`(i),(ii)). -/
theorem currentOrbit_restrict {F : GField G C.size}
    (h : (q, U) ∈ currentOrbit (C := C) hG X W (restrict X F)) (hYX : Y ⊆ X) :
    (q.restrict hYX, restrict Y (U.extend 1)) ∈ currentOrbit (C := C) hG Y W (restrict Y F) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
  refine ⟨u, ?_⟩
  rw [PairOn.restrict_gauge, PairOn.restrict_ofCurrent, restrict_gauge_extend hYX,
    restrict_restrict_extend hYX]

variable [NeZero N] [CompactSpace G.carrier] {A : ConstructionNumbers C G}
  {n j : ℕ} {ℓ : Label C n} {Ω : ℕ → Finset (Site C.size)}

/-- Both kinds of roots supply the currents required in Core `lem:base-current`(ii). -/
theorem ConstructionNumbers.hasRootCurrents (A : ConstructionNumbers C G)
    (P : PairSpaceParams N C G) : A.classes.HasRootCurrents P where
  minimiser := by
    rintro Ω j X q U ⟨n, ℓ, R, hR, d, _, _, h⟩
    exact eqOnInterior_of_mem_currentOrbit h
  chain := by
    rintro Ω n Y q₀ U₀ B X q U ⟨ℓ, d, _, _, h⟩
    rcases h with ⟨f, W₂, W₁, k₁, _, h⟩ | ⟨z, _, _, h⟩
    · rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, D, F, _, _, h⟩ <;>
        exact eqOnInterior_of_mem_currentOrbit h
    · exact eqOnInterior_of_mem_currentOrbit h

/-- A smaller reading set keeps the very same representative and transform
of Core `def:evaluation-pairs`(i). -/
theorem ConstructionNumbers.minimisers_restrict (h : (q, U) ∈ A.minimisers Ω j X)
    (hYX : Y ⊆ X) :
    (q.restrict hYX, restrict Y (U.extend 1)) ∈ A.minimisers Ω j Y := by
  obtain ⟨n, ℓ, R, hR, d, e, hd, hp⟩ := h
  exact ⟨n, ℓ, R, hR, d, e, hd.restrict hYX, currentOrbit_restrict hp hYX⟩

/-- At a reading meeting the exceptional neighbourhood, the field is `U_R`.
Any simultaneous real transform is allowed, in particular `u^♭` of
`prop:third-pair-base` (Core `def:evaluation-pairs`(ii)). -/
theorem ConstructionChain.Fields.IsThird.transformed_mem_readings
    {d : ConstructionChain A ℓ} {f : d.Fields} {W₂ W₁ : Config N C.size}
    {k₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {D : ThirdPairData N C.toScales}
    (h : f.IsThird W₁ k₁ D) (hX : X ⊆ d.readSites) (hnear : (X ∩ d.nearSites).Nonempty)
    (uFlat : Site C.size → G.carrier) :
    ∃ F : GField G C.size, F.toConfig = D.gaugeField ∧
      ((PairOn.ofCurrent (C.spacing 0) A.boundary.hG X D.config).gauge (fun x ↦ uFlat x),
        (restrict X F).gauge uFlat) ∈ f.readings W₂ W₁ k₁ X := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hop⟩ := h.operation
  obtain ⟨F, _, hF, _⟩ := hop.exists_gaugeField_and_centreGauge 0 uFlat
  exact ⟨F, hF, Or.inr (Or.inr (Or.inr ⟨hX, hnear, D, F, h, hF, uFlat, rfl⟩))⟩


/-- At zero rows the first representative is the base (Core `eq:moved-minimiser`).
This follows from the value at the centre of the axial chart. -/
theorem MinimiserRoot.firstRepresentative_zero {R : ℕ} [NeZero R] (d : MinimiserRoot A R)
    (h : d.B = 0) : d.firstRepresentative = d.U.toConfig := by
  have he := d.D.complexAxialForm_self A.boundary.hG d.W.sites
    (Data.averages A.boundary.hr d.U) d.U (A.Kd.Cd * d.εB) A.Kd.B₆
  rw [DomainSeq.complexAxialForm, layerRows_self] at he
  rw [firstRepresentative, h, DomainSeq.backgroundForm, he, expMul_zero_left]

/-- A base satisfying the tests with zero rows supplies its own current and
gauge field to Core `def:evaluation-pairs`(i). -/
theorem MinimiserRoot.IsAdmissible.mem_minimisers_of_zero {R : ℕ} [NeZero R]
    {d : MinimiserRoot A R} (hd : d.IsAdmissible ℓ j X) (h : d.B = 0) :
    (PairOn.ofCurrent (C.spacing 0) A.boundary.hG X d.U.toConfig, SupportField.restrict X d.U) ∈
      A.minimisers ℓ.Ω j X := by
  refine ⟨n, ℓ, R, inferInstance, d, rfl, hd, ?_⟩
  rw [d.firstRepresentative_zero h]
  exact mem_currentOrbit ..

/-- At the trivial configuration use the label itself, its support `W⁺`,
and zero rows. This witnesses the minimiser class independently of the
separate trivial formation in Core `def:evaluation-pairs`(i). -/
theorem ConstructionNumbers.trivial_mem_minimisers [ConnectedSpace G.carrier]
    (A : ConstructionNumbers C G) (ℓ : Label C n) (j : ℕ) (hX : X ⊆ ℓ.supportPlus) :
    (PairOn.trivial, 1) ∈ A.minimisers ℓ.Ω j X := by
  obtain ⟨W, hW⟩ := A.compatible.exists_support_toDomainSeq_eq_supportPlus ℓ
  let d : MinimiserRoot A 27 := ⟨C.eM, C.eM_le_mT, ℓ.toDomainSeq, W, 1, 0, 0, 0, 0, 0⟩
  have hf := A.K.fits_of_le rfl A.boundary.heMc A.compatible.R₂_mul_M₁_le
    (by norm_num : 0 < 27) A.boundary.eMc_le_eM ℓ.toDomainSeq
  have hc := A.K.isCritical_of_isMinimal hf W le_rfl
    (isMinimal_one A.boundary.hr _ _ A.boundary.hG A.K.a₀v_pos.le)
    (one_mem_regularFields (mul_nonneg A.K.B₃_nonneg A.K.a₁v_pos.le))
  have hd : d.IsAdmissible ℓ j X := by
    have hu : restrict d.W.sites d.U = 1 := rfl
    refine {
      support := hW.symm ▸ hX
      layers := fun _ _ ↦ min_le_right _ _
      separation := le_rfl
      block := A.boundary.eMc_le_eM
      large := fun _ ↦ le_rfl
      collar := fun h ↦ (h hu).elim
      reading := fun h ↦ (h hu).elim
      domains := fun h ↦ (h hu).elim
      regular := hc.1.1
      critical := hc.isStationary
      axial := d.D.isAxialGauge_one _ _ (TransportRule.mean_transportsOne _ _)
      averages := ?_
      threshold := ⟨le_rfl, A.ϑf_nonneg⟩
      plaquettes := DomainSeq.plaqDevLE_one le_rfl
      α_mono := fun _ _ _ _ _ ↦ le_rfl
      α_le := A.envelope_nonneg
      le_εB := le_rfl
      small := by simpa [d] using A.K.a₁v_pos.le
      rows := ⟨fun _ ↦ (G.lieCSubmodule A.boundary.hG).zero_mem, by simp [d]⟩
      weighted := ?_
      β_mono := fun _ _ _ _ _ ↦ le_rfl
      β_le := fun i _ ↦ mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans A.one_le))
        (A.radii.ρ₁_pos i).le }
    · simp only [d, Data.averages_one]
      exact isRegularData_one _ _ _
    · intro x _
      have := A.Klr_pos
      exact ⟨weightedSup_zero.le.trans (by positivity), fun _ _ ↦
        ((congrArg (_ * ·) weightedSup_zero).trans (mul_zero _)).le⟩
  have hp := hd.mem_minimisers_of_zero rfl
  change (PairOn.ofCurrent (C.spacing 0) A.boundary.hG X (1 : GField G C.size).toConfig,
    (1 : SupportField G X)) ∈ _ at hp
  rwa [GField.toConfig_one, PairOn.ofCurrent_one] at hp


/-- At the trivial centre of a link the regularity and chart conditions are
consequences of the support theorems (Core `def:plain-chain`, `lem:collar-flow`). -/
private theorem isConstructionLink_one (A : ConstructionNumbers C G)
    (ho : A.K.IsMinimalOrbit A.boundary.hr A.boundary.hG)
    (hb : HasSupportMovedMinimiser A.K A.boundary.hr A.boundary.hG A.Kd)
    {D : DomainSeq C.toScales A.boundary.eMc A.boundary.heMc 27}
    (W : D.Support A.K.eM₁ A.compatible.eM₁_le A.K.R₂)
    {Z : MinimiserCentre G C.toScales} (hd : Z.data = 1) (hf : Z.field = 1)
    (hρ : Z.radius = 0) (hB : Z.bound = A.Kd.B₆) :
    D.IsConstructionLink A.boundary.hr A.boundary.hG W.sites A.K.a₀v A.K.a₁v Z 1 := by
  have hD := A.K.fits_of_le rfl A.boundary.heMc A.compatible.R₂_mul_M₁_le
    (by norm_num : 0 < 27) le_rfl D
  have H := ho.minimiserHyp hD W
  have hbase : D.IsSupportBackgroundBase A.boundary.hG W.sites A.K.a₀v 1 1 Z.radius Z.bound := by
    rw [hρ, hB]
    simpa using hb.isSupportBackgroundBase_one hD A.compatible.L_mul_R₂_mul_M₁_le le_rfl W
      (ε := 0) le_rfl (by simpa using A.K.a₁v_pos.le)
  let L : LocalisedSetting A.boundary.heMc 27 A.boundary.heMc 27 :=
    ⟨D, D, W.sites, univ, fun _ ↦ Subset.rfl, fun _ _ ↦ subset_univ _⟩
  let ν : FlowNumbers := ⟨A.K.a₀v, A.K.a₁v, Z.radius, Z.bound, 0, 0⟩
  refine ⟨(LocalisedSetting.isReferenceCentre_one (𝔖 := L) (ν := ν) hd hf H.two_mul_L_le
    H.hasCollar H.minimalOrbit H.a₀v_nonneg H.a₁v_nonneg hbase le_rfl rfl).toIsRegularCentre, ?_⟩
  have h := (LocalisedSetting.isFlowArgument_one (𝔖 := L) (ν := ν) hd hf H.two_mul_L_le
    H.hasCollar hbase hρ.ge le_rfl le_rfl).isFlowBase.isDefined
  rw [Scales.complexAverages_one] at h
  exact h


/-- At the trivial argument all three links of the plain chain and all three
frames are trivial. The domains may be those of any operation for which the
reading misses the treated components (Core `def:evaluation-pairs`(ii)). -/
theorem ConstructionChain.trivial_mem_chains (d : ConstructionChain A ℓ)
    (ho : A.K.IsMinimalOrbit A.boundary.hr A.boundary.hG)
    (hb : HasSupportMovedMinimiser A.K A.boundary.hr A.boundary.hG A.Kd)
    (hX : X ⊆ d.readSites) (hdis : Disjoint X (ℓ.treatedRegion d.components)) :
    (PairOn.trivial, 1) ∈ A.chains (d.small.chainNewSeq d.hL).Ω n
      ((C.pi n ℓ.ord_le).unionSites d.regions.pair) PairOn.trivial 1 0 X := by
  let Z : PlainCentre G C.toScales := ⟨1, 1, 1, 1, 0, A.Kd.B₆⟩
  let 𝔟 := d.stages.toBoundaryParams
  let Y₃ := (C.pi n ℓ.ord_le).unionSites d.regions.third
  let Y₂ := (C.pi n ℓ.ord_le).unionSites d.regions.second
  have h₃ : (d.small.plainLink₃ 𝔟 d.hL Z).data = 1 := by
    simp only [AreSmallOld.plainLink₃, DomainSeq.averagesLink, Z, Data.averages_one,
      DomainSeq.realLinkData_one]
  have h₂ : (d.small.plainLink₂ 𝔟 d.hL Z).data = 1 := by
    simp only [AreSmallOld.plainLink₂, DomainSeq.averagesLink, Z, Data.averages_one,
      DomainSeq.realLinkData_one]
  have h₁ : (ℓ.plainLink₁ 𝔟 Z).data = 1 := by
    simp only [plainLink₁, DomainSeq.averagesLink, Z, Data.averages_one,
      DomainSeq.realLinkData_one]
  have e₃ : d.small.plainFirst 𝔟 d.hL ℓ.supportPlus Y₃ Z 1 = 1 := by
    rw [AreSmallOld.plainFirst, Scales.complexAverages_one,
      DomainSeq.linkMinimiser_one _ _ _ _ h₃ rfl]
  have e₂ : d.small.plainSecond 𝔟 d.hL ℓ.supportPlus Y₂ Y₃ Z 1 = 1 := by
    rw [AreSmallOld.plainSecond, e₃, Scales.complexAverages_one,
      DomainSeq.linkMinimiser_one _ _ _ _ h₂ rfl]
  have e₁ : d.small.plainThird 𝔟 d.hL ℓ.supportPlus d.regions.first Y₂ Y₃ Z 1 = 1 := by
    rw [AreSmallOld.plainThird, e₂, Scales.complexAverages_one,
      DomainSeq.linkMinimiser_one _ _ _ _ h₁ rfl]
  have hY := d.domains
  rw [d.boundary_eq] at hY
  have ha := A.compatible
  have hM := ha.M₁_eq.symm ▸ A.K.M₁_pos
  have hle := ha.eM₁_le_eMc.trans (Nat.le_succ _)
  refine ⟨ℓ, d, rfl, rfl, Or.inr ⟨⟨Z, rfl, 1, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩, hX, hdis, ?_⟩⟩
  · obtain ⟨W, hW⟩ := ha.exists_support_chainNewSeq_eq_chainNewSupport d.small d.hL
    rw [PairOn.toConfig_trivial, DomainSeq.linkData_zero, Scales.complexAverages_one,
      ComplexData.piecewise_self, ← hW, d.boundary_eq]
    rw [show 𝔟 = A.boundary from d.boundary_eq] at h₃
    exact isConstructionLink_one A ho hb (W.localisedInter
      (A.boundary.isUnion_grid_of_isUnion_pi hY.isUnion₃) hle hM ha.R₂_mul_M₁_le) h₃ rfl rfl rfl
  · obtain ⟨W, hW⟩ := ha.exists_support_toDomainSeq_eq_supportPlus ℓ
    rw [PairOn.toConfig_trivial, e₃, DomainSeq.linkData_zero, Scales.complexAverages_one,
      ComplexData.piecewise_self, ← hW, d.boundary_eq]
    rw [show 𝔟 = A.boundary from d.boundary_eq] at h₂
    exact isConstructionLink_one A ho hb ((d.small.chainOuterInterSupport d.hL
      A.boundary.M₁_le A.boundary.eMc_add_two_le hM ha.eM₁_le_eM ha.R₂_mul_M₁_le W).localisedInter
        (A.boundary.isUnion_grid_of_isUnion_pi hY.isUnion₂) hle hM ha.R₂_mul_M₁_le) h₂ rfl rfl rfl
  · obtain ⟨W, hW⟩ := ha.exists_support_labelSeqOn_chainNewSupport d.small d.hL
      (hg := by have := A.boundary.eMc_add_two_le; have := C.eM_le_mT; omega)
      (hY.isUnion₁.of_dvd (Scales.grid_side_dvd _ _ (Nat.le_add_right _ _)))
    rw [PairOn.toConfig_trivial, e₂, DomainSeq.linkData_zero, Scales.complexAverages_one,
      ComplexData.piecewise_self, ← hW, d.boundary_eq]
    rw [show 𝔟 = A.boundary from d.boundary_eq] at h₁
    exact isConstructionLink_one A ho hb W h₁ rfl rfl rfl
  · rw [PairOn.base_zero, PairOn.toConfig_trivial, e₃]
    exact ⟨1, IsFrame.of_eqOnBondsIn A.boundary.hG _ fun _ _ ↦ rfl⟩
  · rw [PairOn.toConfig_trivial, e₂]
    exact ⟨1, IsFrame.of_eqOnBondsIn A.boundary.hG _ fun _ _ ↦ rfl⟩
  · rw [PairOn.toConfig_trivial, e₁]
    exact ⟨1, IsFrame.of_eqOnBondsIn A.boundary.hG _ fun _ _ ↦ rfl⟩
  · change (PairOn.trivial, 1) ∈ currentOrbit (C := C) A.boundary.hG X 1 1
    rw [← PairOn.ofCurrent_one (C.spacing 0) A.boundary.hG]
    exact mem_currentOrbit ..


/-- **The chain on the whole torus with no treated components**: its domains and its tests can be
realised (Core `def:plain-chain`).  The condition on `W⁺` holds, for example, for a label without
large fields. -/
def ConstructionChain.torus (A : ConstructionNumbers C G) (ℓ : Label C n)
    (hW : ℓ.supportPlus = univ) (P : ROperationParams) (hn : P.depth < n) (hL : 28 ≤ C.L)
    (st : StageNumbers C G) (hst : st.toBoundaryParams = A.boundary) : ConstructionChain A ℓ where
  P := P
  hL := hL
  positive := Nat.sub_pos_of_lt hn
  lower := Nat.sub_lt (Nat.zero_lt_of_lt hn) P.one_le_depth
  stages := st
  boundary_eq := hst
  components := ∅
  small := fun _ h ↦ (notMem_empty _ h).elim
  regions := ⟨univ, univ, univ, univ⟩
  pair := ⟨Cubes.isConn_univ, fun _ _ _ ↦ subset_univ _⟩
  middle := ⟨⟨Cubes.isConn_univ, fun _ _ _ ↦ subset_univ _⟩,
    ⟨Cubes.isConn_univ, fun _ _ _ ↦ subset_univ _⟩,
    by rw [CubeGrid.unionSites_univ]; exact subset_univ _,
    by rw [hW]; exact fun _ _ ↦ mem_union_left _ (mem_univ _)⟩
  domains := by
    simp only [CubeGrid.unionSites_univ]
    exact ⟨⟨Or.inl ⟨CubeGrid.isUnion_univ, subset_univ _⟩, subset_univ _, subset_univ _⟩,
      CubeGrid.isUnion_univ, CubeGrid.isUnion_univ, fun _ _ _ ↦ subset_univ _⟩
  reading := univ
  connected := Cubes.isConn_univ
  grid := Or.inl CubeGrid.unionSites_univ.symm
  rotation := fun _ ↦ 1
  s := 0
  V := 1
  outer := fun _ ↦ 0
  tests := fun _ h ↦ (notMem_empty _ h).elim

/-- The chain on the whole torus has no site in a treated component. -/
theorem ConstructionChain.disjoint_treatedRegion_torus (A : ConstructionNumbers C G)
    (ℓ : Label C n) (hW : ℓ.supportPlus = univ) (P : ROperationParams) (hn : P.depth < n)
    (hL : 28 ≤ C.L) (st : StageNumbers C G) (hst : st.toBoundaryParams = A.boundary)
    (X : Finset (Site C.size)) :
    Disjoint X (ℓ.treatedRegion (torus A ℓ hW P hn hL st hst).components) :=
  disjoint_left.2 fun _ _ hy ↦ by
    obtain ⟨_, h, _⟩ := mem_treatedRegion.1 hy
    exact notMem_empty _ h

/-- On the whole torus with no treated components the trivial pair is a third pair of the plain
chain (Core `def:plain-chain`). -/
theorem ConstructionNumbers.exists_trivial_mem_chains (A : ConstructionNumbers C G)
    (ho : A.K.IsMinimalOrbit A.boundary.hr A.boundary.hG)
    (hb : HasSupportMovedMinimiser A.K A.boundary.hr A.boundary.hG A.Kd)
    (ℓ : Label C n) (hW : ℓ.supportPlus = univ) (P : ROperationParams)
    (hn : P.depth < n) (hL : 28 ≤ C.L) (st : StageNumbers C G)
    (hst : st.toBoundaryParams = A.boundary) (X : Finset (Site C.size)) :
    ∃ Ω, (PairOn.trivial, 1) ∈ A.chains Ω n univ PairOn.trivial 1 0 X := by
  let d := ConstructionChain.torus A ℓ hW P hn hL st hst
  have he : (C.pi n ℓ.ord_le).unionSites d.regions.pair = univ := CubeGrid.unionSites_univ
  have hx : X ⊆ d.readSites := (subset_univ X).trans he.ge
  exact ⟨_, he ▸ d.trivial_mem_chains ho hb hx (ConstructionChain.disjoint_treatedRegion_torus ..)⟩

/-- A restriction preserves each frame reading. For the glued reading the
smaller set must still meet the exceptional neighbourhood to use that same
branch of `def:evaluation-pairs`(ii). -/
theorem ConstructionChain.Fields.readings_restrict {d : ConstructionChain A ℓ}
    {f : d.Fields} {W₂ W₁ : Config N C.size}
    {k₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : (q, U) ∈ f.readings W₂ W₁ k₁ X) (hYX : Y ⊆ X)
    (hne : (X ∩ d.nearSites).Nonempty → (Y ∩ d.nearSites).Nonempty) :
    (q.restrict hYX, restrict Y (U.extend 1)) ∈ f.readings W₂ W₁ k₁ Y := by
  rcases h with ⟨hx, hp⟩ | ⟨hx, hp⟩ | ⟨hx, hd, hp⟩ | ⟨hx, hn, D, F, ht, he, hp⟩
  · exact Or.inl ⟨hYX.trans hx, currentOrbit_restrict hp hYX⟩
  · exact Or.inr (Or.inl ⟨hYX.trans hx, currentOrbit_restrict hp hYX⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hYX.trans hx, hd.mono_left hYX,
      currentOrbit_restrict hp hYX⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hYX.trans hx, hne hn, D, F, ht, he,
      currentOrbit_restrict hp hYX⟩))

end CoreLean.WilsonLoop
