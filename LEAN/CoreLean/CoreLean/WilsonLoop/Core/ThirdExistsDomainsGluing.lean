module

public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.PlaquetteCells
public import CoreLean.WilsonLoop.Core.RegularDataPerturbation
public import CoreLean.WilsonLoop.Core.ThirdExistsDomainsSites
public import CoreLean.WilsonLoop.Core.WilsonTailAtPair

/-!
# Data on a domain of the chain with several components: gluing regular parts

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `lem:third-exists`, "The regular
data".  The data of the third configuration on a domain `Y₁` are, in every component `X ⊂ Y₁`, those
of the label in `X^{∼-1}`; on the bonds with no end in a set `X^{∼-2}` they are near the averages of
the second configuration, which are regular for the sequence of the second link.  The blocks of a
plaquette of a layer lie in one set `X^{∼-1}`, or they meet no set `X^{∼-2}`; so the data are
regular if the parts are.

## Main statements

* `CoreLean.WilsonLoop.BoundaryParams.IsOfMinimiser.exists_support_outerSeqOn_of_isUnion_grid`,
  `minimiserHyp_outerSeqOn_of_isUnion_grid`: the setting of the second link on a union of cubes of
  the side `L M_c`.
* `CoreLean.WilsonLoop.exists_isRegularData_labelSeqOn`: the gluing.
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainCutData_apply_of_forall_notMem`: the data `𝖵^c` are
  those of the term off the sets `X^{∼-2}`.

## References

* Core, `lem:third-exists`, `lem:component-hypotheses`(ii), `def:chain-pair`, `def:chain-members`,
  `thm:background-field`(iii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Label

section Setting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {𝔟 : BoundaryParams C G} {K : MinimiserConstants G 𝔟.r C.L} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (Site C.size)}

/-- **The set `Y ∩ (𝒴 ∩ W⁺)` is a support for the sequence of the second link on `Y`** (Core,
`def:chain-pair`(iv), `def:support`), for a union `Y` of cubes of the side `L M_c`. -/
theorem BoundaryParams.IsOfMinimiser.exists_support_outerSeqOn_of_isUnion_grid
    (h : 𝔟.IsOfMinimiser K) (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {hg : 𝔟.eMc + 1 ≤ C.mT + C.k}
    (hY : (C.grid (𝔟.eMc + 1) hg).IsUnion Y) :
    ∃ W : (h𝒳.outerSeqOn 𝔟 hL Y).Support K.eM₁ h.eM₁_le K.R₂,
      W.sites = Y ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) := by
  obtain ⟨S, hS⟩ := h.exists_support_toDomainSeq_eq_supportPlus ℓ
  exact ⟨(h𝒳.chainOuterInterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le (h.M₁_eq.symm ▸ K.M₁_pos)
    h.eM₁_le_eM h.R₂_mul_M₁_le S).localisedInter hY (h.eM₁_le_eMc.trans (Nat.le_succ _))
      (h.M₁_eq.symm ▸ K.M₁_pos) h.R₂_mul_M₁_le,
    congrArg (fun T ↦ Y ∩ (ℓ.chainOuterRegion P 𝒳 ∩ T)) hS⟩

/-- **The hypotheses of `thm:minimiser` hold for the sequence of the second link on a domain**
(Core, `def:chain-pair`(iv)), for a union of cubes of the side `L M_c`; `minimiserHyp_outerSeqOn` is
the case of the cubes of `π_n`. -/
theorem BoundaryParams.IsOfMinimiser.minimiserHyp_outerSeqOn_of_isUnion_grid
    (h : 𝔟.IsOfMinimiser K) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG) (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hL : 28 ≤ C.L) {hg : 𝔟.eMc + 1 ≤ C.mT + C.k} (hY : (C.grid (𝔟.eMc + 1) hg).IsUnion Y) :
    (h𝒳.outerSeqOn 𝔟 hL Y).MinimiserHyp 𝔟.hr (Y ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v K.B₃ := by
  obtain ⟨W, hW⟩ := h.exists_support_outerSeqOn_of_isUnion_grid h𝒳 hL hY
  exact hW ▸ h.minimiserHyp hK le_rfl _ W

end Setting

/-! ### The data of the second link off the sets `X^{∼-2}` -/

namespace Label.AreSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {i : ℕ} {hi : i ≤ C.k}
  {b : Fin 4 × Site (C.cellNum i)}

/-- **The data `𝖵^c` off the sets `X^{∼-2}`** (Core, `def:chain-members`(i)): on the bonds with no
end in such a set they are the data `V` of the term, as the boxes and the reduced regions lie in the
sets `X^{∼-2}`. -/
theorem chainCutData_apply_of_forall_notMem (h𝒳 : ℓ.AreSmallOld P 𝒳) (V W₀ : Data G C.toScales)
    (hb : ∀ X ∈ 𝒳, b ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2)) :
    ℓ.chainCutData P 𝒳 V W₀ i b.1 b.2 = V i b.1 b.2 := by
  have hΛ : b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P 𝒳) := fun h ↦ by
    rcases Scales.mem_bondsMeeting.1 h with h | h <;>
      obtain ⟨X, hX, hx⟩ := mem_treatedBoxRegion.1 h
    exacts [hb X hX (Scales.mem_bondsMeeting.2 (.inl
        ((h𝒳 X hX).treatedBox_subset_componentInterior_two hx))),
      hb X hX (Scales.mem_bondsMeeting.2 (.inr
        ((h𝒳 X hX).treatedBox_subset_componentInterior_two hx)))]
  rw [chainCutData, Data.piecewise_apply_of_notMem hi fun h ↦ hΛ (mem_chainBoxBonds.1 h).2,
    Data.piecewise_apply_of_notMem hi fun h ↦ hΛ (Scales.bondsMeeting_mono
      h𝒳.chainReducedRegion_subset_treatedBoxRegion (mem_chainCutTrivialBonds.1 h).2.1)]

end Label.AreSmallOld

/-! ### Gluing -/

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **Data on a domain of the chain are regular if their parts are** (Core, the proof of
`lem:third-exists`, "The regular data"): there are `c > 0` and `C ≥ 1`, depending on `G`, `r_G` and
`L` only, with the following property at numbers `𝔟` for which `thm:minimiser` holds.  Let `Y₁` be a
union of cubes of the side `L M_c` which contains the treated components that it meets.  Let data
`V` agree, for every component `X ⊆ Y₁`, on the bonds of the layers in `X^{∼-1}` with data `V₀ X`,
regular on `X` with a constant `a`.  On those with no end in a set `X^{∼-2}` let `V` be within
`ε ≤ c` of data `V₂`, regular with `ε` on `Y₁ ∖ 𝒲₂` for the sequence of the second configuration
localised to `Y₁`.  If `C ε ≤ a`, then `V` is regular on `Y₁` with the constant `a`. -/
theorem exists_isRegularData_labelSeqOn {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c Cr : ℝ, 0 < c ∧ 1 ≤ Cr ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {𝔟 : BoundaryParams C G}, 𝔟.r = r →
      ∀ {K : MinimiserConstants G 𝔟.r C.L}, 𝔟.IsOfMinimiser K → K.IsMinimalOrbit 𝔟.hr 𝔟.hG →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
        {Y₁ : Finset (Site C.size)} {hg : 𝔟.eMc + 1 ≤ C.mT + C.k},
      (C.grid (𝔟.eMc + 1) hg).IsUnion Y₁ →
      (∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty →
        (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) →
      ∀ {V V₂ : Data G C.toScales} {V₀ : Finset (C.pi n ℓ.ord_le).Idx → Data G C.toScales}
        {a ε : ℝ}, 0 ≤ ε → ε ≤ c → Cr * ε ≤ a →
      (∀ X ∈ ℓ.componentsIn 𝒳 Y₁,
        IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
          ((C.pi n ℓ.ord_le).unionSites X) (V₀ X) a) →
      IsRegularData 𝔟.hr (h𝒳.outerSeqOn 𝔟 hL Y₁)
        (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) V₂ ε →
      (∀ X ∈ ℓ.componentsIn 𝒳 Y₁, ∀ i hi, ∀ b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → V i b.1 b.2 = V₀ X i b.1 b.2) →
      (∀ i hi, ∀ b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds i hi,
        b ∈ C.bondsWithin i hi (Y₁ ∩ ℓ.chainNewSupport 𝒳) →
        (∀ X ∈ 𝒳, b ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2)) →
          bondDeviation (V i) (V₂ i) b ≤ ENNReal.ofReal ε) →
      IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 Y₁) (Y₁ ∩ ℓ.chainNewSupport 𝒳) V a := by
  classical
  obtain ⟨c, Cr, hc, hCr, hpert⟩ := exists_isRegularData_of_deviationOnLayersLe hr hG L
  refine ⟨c, Cr, hc, hCr, ?_⟩
  intro C hCL 𝔟 hrr K h𝔟 hK n ℓ P 𝒳 h𝒳 hL Y₁ hg hYg hY V V₂ V₀ a ε hε hεc hεa hV₀ hV₂ hin hout
  subst hCL hrr
  have HY := h𝔟.minimiserHyp_labelSeqOn_chainNewSupport hK h𝒳 hL hYg
  -- the data off the sets `X^{∼-2}`, with the values of `V₂` on the bonds which meet them
  set I : Finset (Site C.size) := 𝒳.biUnion fun X ↦ ℓ.componentInterior X 2 with hI
  have hIb {i} {hi : i ≤ C.k} {b} (h : b ∉ C.bondsMeeting i hi I) :
      ∀ X ∈ 𝒳, b ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2) := fun X hX hb ↦
    h (Scales.bondsMeeting_mono (subset_biUnion_of_mem (fun X ↦ ℓ.componentInterior X 2) hX) hb)
  have hIx {x} (h : x ∉ I) : ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2 := fun X hX hx ↦
    h (mem_biUnion.2 ⟨X, hX, hx⟩)
  obtain ⟨S', hS'⟩ := h𝔟.exists_support_outerSeqOn_of_isUnion_grid h𝒳 hL hYg
  have h₂ : IsRegularData 𝔟.hr (h𝒳.outerSeqOn 𝔟 hL Y₁)
      (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus))
        (Data.piecewise (fun i hi ↦ C.bondsMeeting i hi I) V₂ V) (Cr * ε) := by
    have hR₂ := K.twentyOne_mul_le_R₂
    rw [← hS'] at hV₂ ⊢
    refine hpert rfl _ HY.two_mul_L_le S' (le_trans (by omega) K.two_le_eM₁)
      (by have := C.L_pos; omega) hε hεc hV₂ fun i hi b hb h₁ h₂ ↦ ?_
    by_cases hbI : b ∈ C.bondsMeeting i hi I
    · rw [bondDeviation_congr (Data.piecewise_apply_of_mem hi hbI) rfl, bondDeviation_self]
      exact zero_le
    · rw [hS'] at h₁ h₂
      have hbY : b ∈ C.bondsWithin i hi (Y₁ ∩ ℓ.chainNewSupport 𝒳) :=
        Scales.mem_bondsWithin.2 ⟨inter_subset_inter subset_rfl
          (inter_subset_right.trans subset_union_left) h₁, inter_subset_inter subset_rfl
            (inter_subset_right.trans subset_union_left) h₂⟩
      have hbI' := not_or.1 (mt Scales.mem_bondsMeeting.2 hbI)
      rw [bondDeviation_congr (Data.piecewise_apply_of_notMem hi hbI) rfl]
      refine hout i hi b ?_ hbY (hIb hbI)
      simpa only [DomainSeq.mem_layerBonds,
        h𝒳.mem_outerSeqOn_Ω_iff_labelSeqOn_of_forall_notMem hL 𝔟 (hIx hbI'.1),
        h𝒳.mem_outerSeqOn_Ω_iff_labelSeqOn_of_forall_notMem hL 𝔟 (hIx hbI'.2)] using hb
  -- a plaquette of the data has its blocks in one set `X^{∼-1}`, or they meet no set `X^{∼-2}`
  intro j hj p hp hpY
  obtain ⟨hlt, ⟨x₀, hx₀c, hx₀⟩, -⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  have hjn : j ≤ n := (ℓ.labelSeqOn 𝔟 Y₁).le_of_mem_Ω
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hx₀
  have hcorner {x} (hx : x ∈ DomainSeq.plaqCornerSites j hj p) : x ∈ C.plaqCells hj p :=
    C.plaqCornerSites_subset_plaqCells hj p hx
  by_cases h : ∃ x ∈ C.plaqCells hj p, x ∈ I
  · obtain ⟨x, hx, hxI⟩ := h
    obtain ⟨X, hX, hxI⟩ := mem_biUnion.1 hxI
    have hcells : C.plaqCells hj p ⊆ ℓ.componentInterior X := fun y hy ↦
      mem_componentInterior_of_dinf_le hxI
        ((Scales.dinf_le_two_mul_of_mem_plaqCells hlt.ne hx hy).trans
          ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right C.L_pos hjn)).trans
            (C.two_mul_pow_le_M_mul_R_mul_pow n n)))
    have hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁ := hY X hX ⟨x₀, mem_inter.2
      ⟨componentInterior_subset X (hcells (hcorner hx₀c)), (mem_inter.1 (hpY hx₀c)).1⟩⟩
    have hXY' : X ∈ ℓ.componentsIn 𝒳 Y₁ := mem_componentsIn.2 ⟨hX, hXY⟩
    -- the domains of the label localised to `X` and to `Y₁` agree in `X^{∼-1}`
    have hΩ {x} (hx : x ∈ ℓ.componentInterior X) (j : ℕ) :
        x ∈ (ℓ.labelSeqOn 𝔟 Y₁).Ω j ↔
          x ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).Ω j := by
      rcases le_or_gt j n with hj | hj
      · have h := componentInterior_subset_minimalDomain hL 𝔟.M₁_le 𝔟.eMc_add_two_le hj hx
        rw [labelSeqOn, labelSeqOn, DomainSeq.localisedSeq_Ω_of_le hj,
          DomainSeq.localisedSeq_Ω_of_le hj, mem_inter, mem_inter]
        exact and_congr_right fun _ ↦ iff_of_true (minimalDomain_mono hXY j h) h
      · rw [labelSeqOn, labelSeqOn, DomainSeq.localisedSeq_Ω_of_lt hj,
          DomainSeq.localisedSeq_Ω_of_lt hj]
    -- the data of the label in `X`, with the values of `V` in `X^{∼-1}`
    have HX := h𝔟.minimiserHyp_labelSeqOn_chainNewSupport hK h𝒳 hL
      (𝔟.isUnion_grid_of_isUnion_pi (CubeGrid.isUnion_unionSites X))
    have hXW : (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.chainNewSupport 𝒳 :=
      (unionSites_subset_treatedRegion hX).trans subset_union_right
    rw [inter_eq_left.2 hXW] at HX
    have h₀ : IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X)
          (Data.piecewise (fun i hi ↦ C.bondsWithin i hi (ℓ.componentInterior X)) V (V₀ X)) a := by
      refine (Data.EqOnLayers.isRegularData_iff_of_containsPlaquetteBlocks ⟨fun i hi b hb _ _ ↦ ?_⟩
        HX.two_mul_L_le (HX.hasCollar.containsPlaquetteBlocks HX.two_mul_L_le)).2 (hV₀ X hXY')
      by_cases hbI : b ∈ C.bondsWithin i hi (ℓ.componentInterior X)
      · obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbI
        rw [Data.piecewise_apply_of_mem hi hbI]
        refine hin X hXY' i hi b ?_ hbI
        simpa only [DomainSeq.mem_layerBonds, hΩ h₁, hΩ h₂] using hb
      · exact Data.piecewise_apply_of_notMem hi hbI
    exact h₀.plaqDev_le_of_eqOn_plaqCells hp
      (fun y hy ↦ componentInterior_subset X (hcells (hcorner hy)))
      (fun y hy ↦ hΩ (hcells (hcorner hy)) j) (fun y hy ↦ (hΩ (hcells (hcorner hy)) (j + 1)).2)
      fun i hi _ b hb ↦ (Data.piecewise_apply_of_mem hi (Scales.bondsWithin_mono hcells hb)).symm
  · push Not at h
    have hΩ' {y} (hy : y ∈ DomainSeq.plaqCornerSites j hj p) (i : ℕ) :=
      h𝒳.mem_outerSeqOn_Ω_iff_labelSeqOn_of_forall_notMem hL 𝔟 (Y := Y₁)
        (hIx (h y (hcorner hy))) i
    refine (h₂.plaqDev_le_of_eqOn_plaqCells hp (fun y hy ↦ ?_) (fun y hy ↦ (hΩ' hy j).symm)
      (fun y hy ↦ (hΩ' hy (j + 1)).1) fun i hi _ b hb ↦ ?_).trans hεa
    · obtain ⟨hyY, hyW⟩ := mem_inter.1 (hpY hy)
      have hyI := hIx (h y (hcorner hy))
      refine mem_inter.2 ⟨hyY, h𝒳.mem_chainOuterRegion_inter_of_forall_notMem hyI hyW⟩
    · refine (Data.piecewise_apply_of_notMem hi fun hm ↦ ?_).symm
      obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
      exact (Scales.mem_bondsMeeting.1 hm).elim (h _ h₁) (h _ h₂)

end CoreLean.WilsonLoop
