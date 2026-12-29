module

public import CoreLean.WilsonLoop.Core.BodyDataNear
public import CoreLean.WilsonLoop.Core.BodyConfigMove
public import CoreLean.WilsonLoop.Core.WilsonTailAtMinimisers
public import CoreLean.WilsonLoop.Core.WilsonTailRealPoints

/-!
# The change of the data of the third link at a real pair

## Main statements

* `DomainSeq.exists_bondDeviation_cubeData_le_of_isAxialGaugeOn` uses only the plaquettes on
  the blocks under consideration.
* `Label.AreSmallOld.isMoveOn_bodyData_of_mem_layerBonds` compares the data with those of the
  centre on the bonds of the layers of the label, at every pair.
* `Label.AreSmallOld.exists_isMoveOn_bodyData` compares the data with those of the centre
  on all the bonds of the layers in the support of the third configuration.

## Implementation notes

In the proof of `lem:third-exists` the comparison of the outer averages uses two descriptions
by moves of the base. For a real pair we can compare through the straight continuations from
order `n`. In the blocks of these bonds the two second configurations are in the axial gauge,
and their data at order `n` are the averages of the pair and of the base respectively.

## References

Core, `lem:third-exists`, `cor:axial-straight`, `def:chain-pair`(iv), (v).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **Straight continuation on a union of blocks in one layer** (Core, `cor:axial-straight`).
A field in the axial gauge on a support can be continued arbitrarily outside it. The error in
reading its averages from the straight continuation of the data on the layer only involves the
plaquettes on the union of blocks. -/
theorem DomainSeq.exists_bondDeviation_cubeData_le_of_isAxialGaugeOn (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∃ Cs ≥ (1 : ℝ), ∃ cs > (0 : ℝ), ∀ {C : CubeSystem} {e : ℕ} {he : e ≤ C.mT} {R : ℕ}
      {D : DomainSeq C.toScales e he R} {W T : Finset (Site C.size)} {n : ℕ} {hn : n ≤ C.k},
      (C.cells n hn).IsUnion T → T ⊆ W → T ⊆ D.Ω n \ D.Ω (n + 1) →
    ∀ {α : ℝ} {F : GField G C.size} {V : Data G C.toScales} {t : RetainedGauge.TransportRule},
      0 ≤ α → α ≤ cs →
      (∀ p ∈ plaquettesIn T, (plaqDev F p : ℝ) ≤ α * (C.spacing 0 / C.spacing n) ^ 2) →
      restrict W F ∈ fieldsWithData hr D W V →
      D.IsAxialGaugeOn W (TransportRule.ofRetained C.toScales hr hG t) hr V (restrict W F) →
    ∀ {i : ℕ} {hi : i ≤ C.k}, i ≤ n → ∀ {b : Fin 4 × Site (C.cellNum i)},
      C.bondCells hi b ⊆ T →
      bondDeviation (Data.averages hr F i) (cubeData C hr n hn (V n) i) b ≤
        ENNReal.ofReal (Cs * α) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_bondDeviation_fieldAverage_straightExt_le_of_eq hr hG
  refine ⟨Cs, hCs, cs, hcs, ?_⟩
  intro C e he R D W T n hn hT hW hD α F V t hα hαc hp hV hax i hi hin b hb
  rw [bondDeviation_congr (Data.averages_apply_congr_of_restrict_eq
    (restrict_extend V.background (restrict W F)).symm hi (hb.trans hW)) rfl,
    Data.averages_apply_of_le hr _ hi, cubeData_eq_averages, Data.averages_apply_of_le hr _ hi]
  refine H t hn hT _ _ hα hαc (fun x μ ν hx ↦ ?_) (fun x hx j hj ↦ ?_) (fun d hd ↦ ?_) hin b
    (hb (C.centre_mem_bondCells_left hi b)) (hb (C.centre_mem_bondCells_right hi b))
  · refine plaqDev_le_of_forall_mem_plaquettesIn (by positivity) (fun p hpT ↦ ?_) hx
    rw [plaqDev_extend_congr _ F _ (plaquettesIn_mono hW hpT), extend_restrict]
    exact hp p hpT
  · exact hax x j (hj.trans_eq (D.mem_sdiff_iff_eq_sc.1 (hD hx)))
  · obtain ⟨hx, hy⟩ := mem_bondsIn.1 hd
    have hx' := CubeGrid.mem_pointsIn.1 hx
    have hy' := CubeGrid.mem_pointsIn.1 hy
    exact hV n hn d (D.mem_layerBonds_of_mem_sdiff (hD hx') (hD hy')) (hW hx') (hW hy')

namespace Label.AreSmallOld

/-- **The data of the third link on the inner bonds** (Core, the proof of `lem:third-exists`, "On an
inner bond"): they are the data of the label at the pair, which are a small move of those at the
centre when the data of the component and the averages of the pair are. -/
theorem isMoveOn_bodyData_of_mem_layerBonds {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size} {δ : ℝ} (hδ : 0 ≤ δ)
    (hlab : ∀ i (hi : i ≤ C.k), G.IsMoveOn (((h𝒳 X hX).stageLocalSeq hL 𝔫 0).layerBonds i hi)
      ((𝒵.chain.labelData X).toComplex i) δ
        ((h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).labelData X i))
    (havg : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.chainNewSeq hL).layerBonds i hi ∩
      C.bondsWithin i hi (ℓ.bodyDomain X 0)) ((Data.averages 𝔫.cubeTest.hr
        𝒵.chain.base).toComplex i) δ (C.complexAverages U i)) (i : ℕ) (hi : i ≤ C.k) :
    G.IsMoveOn (ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (ℓ.bodyDomain X 0))
      ((bodyCentre 𝒳 𝔫 X 𝒵 f).data.toComplex i) δ
        (h𝒳.bodyData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ i) := by
  intro b hb
  have hbℓ := (mem_inter.1 hb).1
  obtain ⟨B, hB, hBn, he⟩ := h𝒳.isMoveOn_pairLabelData (Z := 𝒵.chainAt (f X))
    (A := h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃) hX hδ hlab havg i hi b hb
  exact ⟨B, hB, hBn, (DomainSeq.linkData_of_mem hi hbℓ).trans
    (he.trans (congrArg _ (congrArg Subtype.val (Data.piecewise_apply_of_mem hi hbℓ).symm)))⟩

/-- **The data of the third link are a small move of their centre** (Core, `lem:third-exists`,
the estimate of the logarithm). Given the polydisc bound and a desired size `η`, it suffices
that the second configuration at the pair has small plaquettes, that the second configuration
at the centre has small plaquettes on the outer blocks, and that the third form, the move of
the label and the move of the averages are small. -/
theorem exists_isMoveOn_bodyData (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {η : ℝ}, 0 < η → ∃ δ > (0 : ℝ),
    ∀ {C : CubeSystem}, C.L = L → ∀ {𝔫 : StageNumbers C G},
      𝔫.toBoundaryParams.r = r → ∀ {K : MinimiserConstants G 𝔫.toBoundaryParams.r C.L},
      𝔫.toBoundaryParams.IsOfMinimiser K → K.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {hL : 28 ≤ C.L} {X : Finset (C.pi n ℓ.ord_le).Idx}, ∀ {hX : X ∈ 𝒳},
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G},
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsRegularCentre 𝔫.cubeTest.hr
        𝔫.cubeTest.hG (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩
          ℓ.supportPlus)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
            (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X))) →
      0 ≤ 𝒵.chain.bound → (𝒵.chainAt (f X)).HasSmallPolydisc 𝔫.cubeTest.a₀v c →
      ∀ {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size} {F₂ : GField G C.size} {α : ℝ},
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsRealMinimiser 𝔫.cubeTest.hG
        (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
          𝔫.cubeTest.a₀v (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
            (h𝒳.bodySecondData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃) F₂ α →
      0 ≤ α → α ≤ δ → (C.L : ℝ) ^ 2 * α ≤ c → 2 * ((C.L : ℝ) ^ 2 * α) ≤ 𝔫.cubeTest.a₁v →
      (∀ p ∈ plaquettesIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1),
        (plaqDev 𝒵.chain.field₂ p : ℝ) ≤ δ * (C.spacing 0 / C.spacing n) ^ 2) →
      (∀ b ∈ bondsIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1),
        H₁ b.1 b.2 ∈ G.lie ∧ C.spacing n * ‖H₁ b.1 b.2‖ ≤ δ) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn (((h𝒳 X hX).stageLocalSeq hL 𝔫 0).layerBonds i hi)
        ((𝒵.chain.labelData X).toComplex i) δ
          ((h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).labelData X i)) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.chainNewSeq hL).layerBonds i hi ∩
        C.bondsWithin i hi (ℓ.bodyDomain X 0)) ((Data.averages 𝔫.cubeTest.hr
          𝒵.chain.base).toComplex i) δ (C.complexAverages U i)) →
      ∀ i (hi : i ≤ C.k), G.IsMoveOn
        ((ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).layerBonds i hi ∩
          C.bondsWithin i hi (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳))
        ((bodyCentre 𝒳 𝔫 X 𝒵 f).data.toComplex i) η (h𝒳.bodyData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ i) := by
  obtain ⟨c, hc, Hreg⟩ :=
    DomainSeq.IsRegularCentre.exists_regular_of_centredMinimiser_eq (N := N) hr hG L
  obtain ⟨Cs, hCs, cs, hcs, Hs⟩ :=
    DomainSeq.exists_bondDeviation_cubeData_le_of_isAxialGaugeOn hr hG
  obtain ⟨co, K₁, hco, hK₁, Hout⟩ :=
    DomainSeq.exists_complexAverage_gaugedMove_real_of_subset_Ω hr hG L
  obtain ⟨cl, hcl, Hlog⟩ := exists_bondRows_mem_lieC G
  refine ⟨c, hc, fun {η} hη ↦ ?_⟩
  have hC : 0 < K₁ + Cs + 2 + Cs := by linarith
  obtain ⟨δ, hδ, hsmall⟩ := exists_between (show 0 < min (min co cs) (min (min η 1)
    (min cl (η / 2) / (K₁ + Cs + 2 + Cs))) by positivity)
  simp only [lt_min_iff, lt_div_iff₀ hC] at hsmall
  obtain ⟨⟨hδo, hδs⟩, ⟨hδη, hδ₁⟩, hlog, hδ'⟩ := hsmall
  refine ⟨δ, hδ, ?_⟩
  intro C hCL 𝔫 hrr K h𝔟 hK n ℓ P 𝒳 h𝒳 hL X hX R s 𝒵 f hZ hB₆ hpoly U H₁ H₂ H₃ F₂ α hF hα hαδ
    hδc hδa hp hH hlab havg i hi b hb
  subst hCL hrr
  obtain ⟨hb, hbW⟩ := mem_inter.1 hb
  have hbY := Scales.bondsWithin_mono inter_subset_left hbW
  by_cases hbℓ : b ∈ ℓ.toDomainSeq.layerBonds i hi
  · exact (isMoveOn_bodyData_of_mem_layerBonds hX hδ.le hlab havg i hi).mono subset_rfl hδη.le b
      (mem_inter.2 ⟨hbℓ, hbY⟩)
  have hmT : 2 ≤ C.mT := by
    have := 𝔫.toBoundaryParams.eMc_add_two_le
    have := C.eM_le_mT
    omega
  have H := h𝔟.minimiserHyp_outerSeqOn hK h𝒳 hL (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 1))
  have hempty : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).Ω (n + 1) = ∅ :=
    DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self
  obtain ⟨hreg, hV, -⟩ := Hreg rfl hmT H.toMinimiserUniquenessHyp H.hasCollar hpoly.a₀v_le
    hempty hZ hB₆ hpoly.radius_le hpoly.bound_mul_radius_le hF.defined hF.eq hα hδc hδa
      fun j hj ↦ hF.plaqDev_le j (hj.trans ℓ.ord_le)
  have hax {V : Data G C.toScales} := H.toMinimiserUniquenessHyp.isMinimal_and_isAxialGaugeOn
    (TransportRule.ofRetained_mean _ _).symm (V := V)
  obtain ⟨hmin, _, haxF⟩ := hax (hreg.mono hδa)
    (hZ.restrict_eq_axialMinimiser H.toMinimiserUniquenessHyp H.hasCollar hV (hreg.mono hδa)
      hF.defined hF.eq)
  obtain ⟨hminZ, _, haxZ⟩ := hax hZ.isRegularData hZ.restrict_field
  -- The blocks of the outer bonds lie in the last layer of the second link.
  set T := ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1
  have hT : (C.cells n ℓ.ord_le).IsUnion T := isUnion_cells_bodyDomain_sdiff_componentNbhd 0
  have hsub : T ⊆ ℓ.bodyDomain X 0 \ ℓ.componentInterior X 2 :=
    bodyDomain_sdiff_componentNbhd_subset 0
  have hTW := hsub.trans (h𝒳.bodyDomain_sdiff_subset_secondSupport hX (Nat.zero_le 1) (by norm_num))
  have hTΩ := hsub.trans ((h𝒳.isBodySeq_outerSeqOn hX 𝔫.toBoundaryParams hL (k := 1)
    (by norm_num)).bodyDomain_sdiff_subset_Ω hL)
  have hTℓ := hsub.trans ((h𝒳 X hX).bodyDomain_sdiff_subset_Ω (Nat.zero_le 3))
  have hTD : T ⊆ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).Ω n \
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).Ω (n + 1) := by
    rw [hempty, sdiff_empty]
    exact hTΩ
  have hbT := bondCells_subset_bodyDomain_sdiff hL 𝔫.toBoundaryParams hb hbY hbℓ
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
  have hpF := fun p (h : p ∈ plaquettesIn T) ↦ (hF.mono hαδ).plaqDev_le n ℓ.ord_le p
    (plaquettesIn_mono (subset_inter hTW hTΩ) h)
  have h₁ := Hs hT hTW hTD hδ.le hδs.le hpF hmin.1.2 haxF hin hbT
  have h₂ := Hs hT hTW hTD hδ.le hδs.le hp hminZ.1.2 haxZ hin hbT
  -- The cut leaves the order-n data on these blocks unchanged.
  have htop : G.IsMoveOn (C.bondsWithin n ℓ.ord_le T)
      (((h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X))).data n).toConfig) δ
        (Data.averages 𝔫.cubeTest.hr F₂ n).toConfig := by
    intro d hd
    have hx := (Scales.mem_bondsWithin.1 hd).1
    have hlayer {e : ℕ} {he : e ≤ C.mT} {R : ℕ} {D : DomainSeq C.toScales e he R}
        (hD : D.Ω (n + 1) = ∅) (hTD : T ⊆ D.Ω n) : d ∈ D.layerBonds n ℓ.ord_le := by
      simp [DomainSeq.mem_layerBonds, hD, hTD hx]
    have hout := hlayer (chainOuterSeq_Ω_succ _ _)
      (hTΩ.trans (DomainSeq.localisedSeq_Ω_subset n))
    have hd' := Scales.bondsWithin_mono hsub hd
    have he := hV n ℓ.ord_le d (hlayer hempty hTΩ) (Scales.bondsWithin_mono hTW hd)
    rw [bodySecondData, pairSecondData, DomainSeq.linkData_of_mem ℓ.ord_le hout,
      h𝒳.pairCutData_apply_of_mem_bodyDomain_sdiff hX (Nat.zero_le 3) hd'] at he
    obtain ⟨B, hB, hBn, hBe⟩ := havg n ℓ.ord_le d (mem_inter.2
      ⟨hlayer h𝒳.chainNewSeq_Ω_succ (hTℓ.trans ((h𝒳.Ω_subset_chainOldΩ n).trans
        (chainOldΩ_subset_chainNewΩ n))), Scales.bondsWithin_mono sdiff_subset hd⟩)
    refine ⟨B, hB, hBn, he.symm.trans (hBe.trans (congrArg _ (congrArg Subtype.val ?_)))⟩
    exact ((Data.piecewise_apply_of_mem ℓ.ord_le hout).trans
      (chainCutData_of_notMem_of_notMem ℓ.ord_le
        (h𝒳.notMem_chainBoxBonds_of_mem_bodyDomain_sdiff hX (Nat.zero_le 3) hd')
        (fun h ↦ (mem_chainCutTrivialBonds.1 h).1.false))).symm
  have hmid := GaugeGroup.IsMoveOn.bondDeviation_cubeData_le 𝔫.cubeTest.hr 𝔫.cubeTest.hG hT
    hδ.le hδ₁.le htop hin (Scales.mem_bondsWithin.2
      ⟨hbT (C.centre_mem_bondCells_left hi b), hbT (C.centre_mem_bondCells_right hi b)⟩)
  have hav := (bondDeviation_le_add_add _ _ _ _ b).trans
    (add_le_add (add_le_add h₁ hmid) h₂)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    bondDeviation_le_ofReal_iff_norm_sub_le (by positivity)] at hav
  obtain ⟨g, hg, hg'⟩ := Hout rfl hmT (D := ℓ.toDomainSeq) ℓ.ord_le (ℓ.Ω_of_lt _ n.lt_succ_self)
    hT hTℓ hδ.le hδo.le hpF (fun d hd ↦ hF.eq d (bondsIn_mono hTW hd)) hδ.le hδo.le hH hi hin hbT
  rw [bodyData, pairThirdData, DomainSeq.linkData_of_notMem hi hbℓ,
      secondConfig_eq_centredMinimiser, hg]
  dsimp only [bodyCentre, thirdLink, Data.toComplex_apply, DomainSeq.realLinkData]
  rw [Data.piecewise_apply_of_notMem hi hbℓ]
  have hm := Subgroup.mem_sup_right (S := G.complexified)
    (G.carrier.mul_mem g.prop (G.carrier.inv_mem (Subtype.prop
      (Data.averages 𝔫.cubeTest.hr 𝒵.chain.field₂ i b.1 b.2))))
  have hn := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hg' hav)
  rw [← LatticeKappa.norm_mul_inv_sub_one'' (G.unitary _
    (Data.averages hr 𝒵.chain.field₂ i b.1 b.2).prop)] at hn
  rw [show K₁ * δ + (Cs * δ + 2 * δ + Cs * δ) = δ * (K₁ + Cs + 2 + Cs) by ring] at hn
  obtain ⟨hB, hBn, he⟩ := Hlog (V := (fun _ _ ↦ g.val))
    (V₀ := (Data.averages 𝔫.cubeTest.hr 𝒵.chain.field₂ i).toConfig) (b := b) hm hn hlog.le
  exact ⟨_, hB, hBn.trans (by linarith), he.symm⟩

end Label.AreSmallOld

end CoreLean.WilsonLoop
