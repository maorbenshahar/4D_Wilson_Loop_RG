module

public import CoreLean.WilsonLoop.Core.LinkFamilyFrameBase
public import CoreLean.WilsonLoop.Core.RootBase

/-!
# The three settings of a lower chain in the frame-base lemma

## Main statements

* `isFiner_firstSetting` compares a refinement inside the new sequence to its localisation.
* `isFrameSetting_of_chain` supplies `IsFrameSetting` for each link of a lower chain,
  given the reference fields and centres and the comparison for the new sequence.

## Implementation notes

The domains are unions of cubes of `π_n`. On the second and third links the support
excludes `𝒲₂`, while the field is given on the entire enlarged domain. Containment is
checked for the localisation of the new sequence on `Y₃` only. For an upper sequence
localised without a cut use `DomainSeq.isFiner_localisedSetting` for that check.

## References

Core `lem:frame-base`, `def:chain-base`, `lem:second-sequence`, `lem:third-sequence`,
`prop:membership-through` ("The other conditions").
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open SupportField RetainedVariational SequenceIndex LocalisedSetting

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}

/-- A refinement on a smaller domain of a sequence contained in the new one is finer
than the first setting (Core `lem:frame-base`). This also compares spacings by
`IsFiner.spacing_le`, even at sites in the boundary layer. -/
theorem isFiner_firstSetting {𝔖 : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27}
    {Y₀ Y₃ : Finset (Site C.size)} (hr : 𝔖.IsRefinement 𝔟.M₁ n (C.pi n ℓ.ord_le) Y₀)
    (hX : 𝔖.X ⊆ Y₃) (hD : ∀ i, 𝔖.D.Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i) :
    𝔖.IsFiner (h𝒳.firstSetting 𝔟 hL Y₃) where
  X_subset := hX
  unit_le x _ := DomainSeq.spacingAt_le_of_Ω_subset hD x
  Ω_subset i := by
    have hY : Y₀ ⊆ Y₃ := ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans (hr.X_eq ▸ hX)
    refine subset_inter ((𝔖.Ω_subset i).trans (hD i)) ?_
    exact (hr.Ω_subset_minimalΩ i).trans (minimalSeq_Ω_mono (he := 𝔟.heMc) (hn := ℓ.ord_le)
      (M₁ := 𝔟.M₁) hY i)

variable [NeZero N] [CompactSpace G.carrier]

/-- **The second settings of Core `lem:frame-base` in `prop:membership-through`.**
Suppose the new sequence localised to `Y₃` is finer than the upper setting. The three
choices are this localisation, the refinement of the old sequence on `Y₂ ∖ 𝒲₂` and the
refinement of the label sequence on `Y₁ ∖ 𝒲₂`. Each has the required support and minimiser
hypotheses, and inherits the axial gauge of the new sequence. The reference field and
centre in the chosen setting can have their own constant and radius. -/
theorem isFrameSetting_of_chain {K : MinimiserConstants G 𝔟.r C.L}
    (hO : 𝔟.IsOfMinimiser K) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    {ν : FlowNumbers} (h₀ : ν.a₀v = K.a₀v) (h₁ : ν.a₁v = K.a₁v)
    {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Y : Finset (Site C.size)}
    (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔟 ((C.pi n ℓ.ord_le).unionSites Y₁)
      ((C.pi n ℓ.ord_le).unionSites Y₂) ((C.pi n ℓ.ord_le).unionSites Y₃) Y)
    {e e' R R' : ℕ} [NeZero R'] {he : e ≤ C.mT} {he' : e' ≤ C.mT}
    {𝔖 : LocalisedSetting he R he' R'}
    (hf : (h𝒳.firstSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₃)).IsFiner 𝔖)
    (H : 𝔖.D'.MinimiserHyp 𝔟.hr 𝔖.Y 𝔟.hG ν.a₀v ν.a₁v K.B₃)
    {U : GField G C.size} {Z Z₂ : MinimiserCentre G C.toScales} {t t₂ c : ℝ}
    (hU : IsReferenceField 𝔖 𝔟.hG t (restrict 𝔖.X U)) (ht : 0 ≤ t)
    (hZ : 𝔖.IsReferenceCentre 𝔟.hr 𝔟.hG ν (restrict 𝔖.X U) Z)
    (hρ : Z.radius ≤ c) (hB : ν.bound * Z.radius ≤ c)
    (hax : ∀ x ∈ Y, ∀ m < (h𝒳.chainNewSeq hL).toDomSeq.sc x,
      (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG).chainStep 𝔟.hr U m x = 1)
    {𝔖₂ : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27}
    (hchoice : 𝔖₂ = h𝒳.firstSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₃) ∨
      𝔖₂ = h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂) ∨
      𝔖₂ = h𝒳.thirdSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₁))
    (hU₂ : IsReferenceField 𝔖₂ 𝔟.hG t₂ (restrict 𝔖₂.X U)) (ht₂ : 0 ≤ t₂)
    (hZ₂ : 𝔖₂.IsReferenceCentre 𝔟.hr 𝔟.hG ν (restrict 𝔖₂.X U) Z₂)
    (hB₂ : ν.bound * Z₂.radius ≤ c) :
    IsFrameSetting 𝔖₂ 𝔖 𝔟.hr 𝔟.hG ν K.B₃ c U t t₂ Z Z₂ := by
  let Q (F : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27) :=
    ∃ Y₀, F.IsRefinement 𝔟.M₁ n (C.pi n ℓ.ord_le) Y₀ ∧ (∃ h, F.IsSupport K.eM₁ h K.R₂) ∧
      F.X ⊆ Y ∧ ∀ i, F.D.Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i
  have hall := forall_setting (h𝒳 := h𝒳) (hL := hL) hO h1 hn hY₁ hY₂ hY₃ hY
    (Q := Q) (fun hr hs hX hD ↦ ⟨_, hr, hs, hX, hD⟩)
  obtain ⟨Y₀, hr, hs, hX, hD⟩ : Q 𝔖₂ := by
    rcases hchoice with rfl | rfl | rfl
    exacts [hall.1, hall.2.1, hall.2.2]
  have H₂ := hK.minimiserHyp_setting rfl hO.R₂_mul_M₁_le hs
  rw [← h₀, ← h₁] at H₂
  refine {
    two_le := C.two_le_mT
    isFiner := ?_
    one_le := Nat.mul_pos (by norm_num) (pow_pos C.L_pos _)
    minimiserHyp := H.toMinimiserUniquenessHyp
    hasCollar := H.hasCollar
    minimiserHyp₂ := H₂.toMinimiserUniquenessHyp
    hasCollar₂ := H₂.hasCollar
    isReferenceField := hU
    nonneg := ht
    isReferenceField₂ := hU₂
    nonneg₂ := ht₂
    axial := ?_
    isReferenceCentre := hZ
    isReferenceCentre₂ := hZ₂
    radius_le := hρ
    bound_mul_radius_le := hB
    bound_mul_radius_le₂ := hB₂ }
  · rcases hchoice with h | h
    · exact h.symm ▸ hf
    refine (isFiner_firstSetting hr ?_ hD).trans hf
    rcases h with rfl | rfl
    · exact hY.second
    · exact ((C.pi n ℓ.ord_le).enlargeSites_mono 1 hY.subset₁₂).trans hY.second
  · intro x hx m hm
    have hmn := Nat.le_trans hm (DomainSeq.sc_le_of_notMem
      (D := 𝔖₂.D) (i := n) (x := x) (by rw [hr.Ω_succ]; exact notMem_empty _))
    have hsc := ((h𝒳.chainNewSeq hL).toDomSeq.mem_iff x (m + 1)).1
      (hD _ ((𝔖₂.D.toDomSeq.mem_iff x _).2 hm))
    have hun : (C.pi n ℓ.ord_le).IsUnion 𝔖₂.X := hr.X_eq.symm ▸ CubeGrid.isUnion_enlargeSites _ _ _
    refine Eq.trans ?_ (hax x (hX hx) m hsc)
    exact TransportRule.chainStep_congr _ _ (hmn.trans ℓ.ord_le) (T := 𝔖₂.X)
      (hun.of_dvd ((C.cells_side_dvd_cells _ ℓ.ord_le hmn).trans (C.cells_side_dvd_pi ℓ.ord_le)))
      (fun μ y hy hy' ↦ extend_of_mem _ _ (mem_bondsIn.2 ⟨hy, hy'⟩)) hx

end CoreLean.WilsonLoop.Label.AreSmallOld
