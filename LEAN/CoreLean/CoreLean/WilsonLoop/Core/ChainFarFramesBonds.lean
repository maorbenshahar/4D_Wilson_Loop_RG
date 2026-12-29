module

public import CoreLean.WilsonLoop.Core.ChainFarFramesCut

/-!
# The outgoing bonds in the configuration estimate

## Main statements

* `Label.add_unit_mem_chainFarCut` keeps the other end of a bond starting
  outside the treated region, provided that end lies in the uncut domain.
* `Label.AreSmallOld.chainFarConfiguration_internal` gives the configuration
  identity and estimates on the actual plain configuration.

## Implementation notes

`gradU` reads the outgoing transporter and two values of the difference
form. The latter is a global form. The move at the cut centre is a specified
continuation of the plain configuration, with no assertion that its outgoing
bonds across the boundary equal those of the original minimiser.

## References

Core `lem:chain-far`, `eq:chain-far-configuration`,
`eq:chain-far-configuration-bound`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid Cubes DomainSeq SequenceIndex ChainFar Transports

variable {N : ℕ} {S : Scales} {U V : Config N S.size} {B : Form1 N S.size}
  {X : Finset (Site S.size)} {x : Site S.size} {a : ℝ}

namespace ChainFar

/-- A forward difference with transport and both form bonds internal.
An omitted component contributes zero to the maximum over directions,
Core `eq:chain-far-configuration-bound`. -/
def internalGrad (S : Scales) (X : Finset (Site S.size)) (U : Config N S.size)
    (B : Form1 N S.size) (x : Site S.size) (q : Fin 4 × Fin 4) : Matrix (Fin N) (Fin N) ℂ :=
  if (q.1, x) ∈ bondsIn X ∧ (q.2, x) ∈ bondsIn X ∧
      (q.2, x + unit S.size q.1) ∈ bondsIn X then
    gradU (S.spacing 0 : ℂ) U B q x
  else 0

/-- The full value of the global difference form and its internal differences
at the given site in Core `eq:chain-far-configuration-bound`. -/
def internalUnitNorm (X : Finset (Site S.size)) (U : Config N S.size) (B : Form1 N S.size)
    (a : ℝ) (x : Site S.size) : ℝ :=
  a * ‖fun μ ↦ B μ x‖ + a ^ 2 * ‖internalGrad S X U B x‖

/-- Only the outgoing transporter has to agree to transfer the gradient of
a globally specified form (Core `eq:chain-far-configuration-bound`). -/
theorem internalUnitNorm_le
    (h : ∀ μ, (μ, x) ∈ bondsIn X → U μ x = V μ x) :
    internalUnitNorm X U B a x ≤ unitNorm V B a x := by
  apply add_le_add le_rfl
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ?_)
    (sq_nonneg _)
  intro q
  unfold internalGrad
  split
  · next hq =>
      rw [show gradU (S.spacing 0 : ℂ) U B q x = gradU (S.spacing 0 : ℂ) V B q x by
        simp only [gradU, Dfw, h q.1 hq.1]]
      exact norm_le_pi_norm (fun j ↦ gradU (S.spacing 0 : ℂ) V B j x) q
  · rw [norm_zero]
    exact norm_nonneg _

/-- When all forward stencils stay inside, the internal norm is the
ordinary unit norm of Core `eq:unit-norms`. -/
theorem internalUnitNorm_eq (hx : x ∈ X) (h₁ : ∀ μ, x + unit S.size μ ∈ X)
    (h₂ : ∀ μ ν, x + unit S.size μ + unit S.size ν ∈ X) :
    internalUnitNorm X U B a x = unitNorm U B a x := by
  have he : internalGrad S X U B x = fun q ↦ gradU (S.spacing 0 : ℂ) U B q x := by
    funext q
    exact ite_eq_left ⟨mem_bondsIn.2 ⟨hx, h₁ _⟩, mem_bondsIn.2 ⟨hx, h₁ _⟩,
      mem_bondsIn.2 ⟨h₁ _, h₂ _ _⟩⟩
  rw [internalUnitNorm, unitNorm, he]

end ChainFar

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y₁ Y₂ Y₃ : Finset (Site C.size)}

/-- No site outside the treated components is lost to the cut of
Core `lem:chain-far`. -/
theorem sdiff_subset_chainFarCut : Y₁ \ ℓ.treatedRegion 𝒳 ⊆ ℓ.chainFarCut 𝒳 Y₁ := by
  intro x hx
  refine mem_sdiff.2 ⟨(mem_sdiff.1 hx).1, fun h ↦ (mem_sdiff.1 hx).2 ?_⟩
  obtain ⟨X, hX, hxX⟩ := mem_biUnion.1 h
  exact unionSites_subset_treatedRegion (mem_componentsIn.1 hX).1
    (unionSites_mono (shrink_subset _ _) hxX)

/-- Even an outgoing bond **entering** a component cannot reach the
shrunken component, Core `lem:chain-far`. -/
theorem add_unit_mem_chainFarCut {x : Site C.size} (hx : x ∉ ℓ.treatedRegion 𝒳)
    {μ : Fin 4} (hy : x + unit C.size μ ∈ Y₁) :
    x + unit C.size μ ∈ ℓ.chainFarCut 𝒳 Y₁ := by
  refine mem_sdiff.2 ⟨hy, fun h ↦ hx ?_⟩
  obtain ⟨X, hX, hyX⟩ := mem_biUnion.1 h
  have hd := distGE_unionSites_shrink (C.pi n ℓ.ord_le) X 1
  rw [one_mul] at hd
  exact unionSites_subset_treatedRegion (mem_componentsIn.1 hX).1
    (hd.symm.mem_of_dinf_le (C.pi n ℓ.ord_le).side_pos hyX
      ((dinf_self_add_unit x μ).trans (C.pi n ℓ.ord_le).side_pos))

namespace AreSmallOld

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {𝔟 : BoundaryParams C G}
  {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L} {Wp : Finset (Site C.size)}
  {a₁ a₂ a₃ : Comparison G C.toScales} {Q : Numbers} {u : ℝ}
  {H₁ H₂ H₃ : Site C.size → ℝ} {Z : ℓ.ChainCentre G} {A : ℓ.ChainArguments N}
  {Zp : PlainCentre G C.toScales}

local notation "𝒵" => ℓ.treatedRegion 𝒳
local notation "D₃" => h𝒳.newSeqOn 𝔟 hL Y₃
local notation "D₂" => h𝒳.outerSeqOn 𝔟 hL Y₂
local notation "D₁" => ℓ.labelSeqOn 𝔟 Y₁
local notation "Y₀" => ℓ.chainFarCut 𝒳 Y₁
local notation "D₀" => ℓ.labelSeqOn 𝔟 Y₀
local notation "𝓈" => Source.ofSeq (h𝒳.chainNewSeq hL) (↑𝒵)
local notation "c₁" => h𝒳.thirdConfig 𝔟 hL Wp Y₁ Y₂ Y₃ Z A
local notation "cp" => h𝒳.plainThird 𝔟 hL Wp Y₁ Y₂ Y₃ Zp A.config
local notation "cp₀" => DomainSeq.gaugedMove D₀ a₁.P a₁.base.toConfig
local notation "Dc" => DomainSeq.linkDifferenceForm D₀ a₁.base.toConfig a₁.K a₁.P
local notation "ω" => DomainSeq.linkGauge D₀ a₁.base.toConfig a₁.K a₁.P

local notation "W₀" => Min.min Y₀ (ℓ.chainNewSupport 𝒳)

/-- At a common cut centre the two representatives give exactly the
agreements needed below when the uncut domain is supported. Apply to
`third_representatives_cut` in Core `lem:chain-far`. -/
theorem common_cut_moves {a₀ : ℝ} {Zr : MinimiserCentre G C.toScales}
    {F : Form1 N C.size} {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {U : Config N C.size} {T : Finset (Site C.size)} (hy : Y₁ ⊆ ℓ.chainNewSupport 𝒳)
    (h : (D₀).IsLinkRepresentative 𝔟.hG W₀ a₀ Zr (C.complexAverages c₁) 1 c₁ ∧
      (D₀).IsLinkRepresentative 𝔟.hG W₀ a₀ Zr (C.complexAverages cp) 1 cp)
    (he : a₁ = Comparison.atCentre D₀ 𝔟.hG W₀ Zr (C.complexAverages c₁)
      (C.complexAverages cp) 1 F g U T) :
    EqOnBondsIn (Y₁ \ 𝒵) c₁ ((D₀).gaugedMove a₁.K a₁.base.toConfig) ∧
      EqOnBondsIn Y₀ cp cp₀ := by
  have hw : Y₀ ⊆ W₀ := subset_inter Subset.rfl (sdiff_subset.trans hy)
  subst a₁
  have hh := Comparison.moves (F := F) (g := g) (U := U) (T := T) h.1 h.2
    (sdiff_subset_chainFarCut.trans hw) (fun _ _ ↦ rfl)
  exact ⟨hh.1, hh.2.mono hw⟩

/-- For `lem:chain-far` the plain comparison need only hold on the sites
outside the components and their outgoing neighbours in the domain. -/
theorem chainFarConfiguration_internal_on {T : Finset (Site C.size)}
    (hs : Y₁ \ 𝒵 ⊆ T)
    (hout : ∀ x ∈ Y₁ \ 𝒵, ∀ μ, x + unit C.size μ ∈ Y₁ → x + unit C.size μ ∈ T)
    (h₃ : IsStep Q 𝓈 D₃ (a₃.rows D₃) 0 (a₃.error D₃) H₃)
    (h₂ : IsStep Q 𝓈 D₂ (a₂.rows D₂) (a₃.error D₃) (a₂.error D₂) H₂)
    (h₁ : IsStep Q 𝓈 D₀ (a₁.rows D₀) (a₂.error D₂) (a₁.error D₀) H₁)
    (ha : a₁.Bounds D₀ Q u) (hu : 2 * u ≤ 1 / 256)
    (hc : EqOnBondsIn (Y₁ \ 𝒵) c₁ ((D₀).gaugedMove a₁.K a₁.base.toConfig))
    (hp : EqOnBondsIn T cp cp₀) :
    EqOnBondsIn (Y₁ \ 𝒵) c₁ ((expMul (C.spacing 0 : ℂ) Dc cp).gauge ω) ∧
    ∀ x ∈ Y₁ \ 𝒵, ∀ t, 0 ≤ t → (𝓈).Far x t →
      unitNorm cp₀ Dc ((D₁).spacingAt x) x + gaugeError (ω x) ≤
        32 * Q.K₁ C.L * Real.exp (-(Q.rate / 16) * t) ∧
      internalUnitNorm Y₁ cp Dc ((D₁).spacingAt x) x + gaugeError (ω x) ≤
        32 * Q.K₁ C.L * Real.exp (-(Q.rate / 16) * t) ∧
      ((∀ μ, x + unit C.size μ ∈ Y₁) →
        unitNorm cp Dc ((D₁).spacingAt x) x + gaugeError (ω x) ≤
          32 * Q.K₁ C.L * Real.exp (-(Q.rate / 16) * t)) := by
  have h := configuration (G := G) (D := D₀) (X := univ) (P := a₁.P)
    («cp» := cp₀) (U := a₁.base) (K := a₁.K) hc (fun _ _ ↦ rfl)
    (subset_univ _) (fun _ _ _ ↦ mem_univ _) (fun x ↦ (ha.unit x).trans hu)
    (fun x ↦ (ha.unitp x).trans hu) (fun x _ ↦ ha.gauge x) (fun x _ ↦ ha.gaugep x)
    (three_links h₃ h₂ h₁).2.2.1
  constructor
  · apply h.1.trans
    intro b hb
    simp only [Config.gauge, expMul, hp.mono hs b hb]
  intro x hx t ht hz
  have hb := h.2 x hx t ht hz
  rw [chainFarCut_spacingAt hL (mem_sdiff.1 hx).2] at hb
  have hagree μ (hμ : (μ, x) ∈ bondsIn Y₁) : cp μ x = cp₀ μ x :=
    hp (μ, x) (mem_bondsIn.2 ⟨hs hx, hout x hx μ (mem_bondsIn.1 hμ).2⟩)
  refine ⟨hb, (add_le_add_left (internalUnitNorm_le hagree) _).trans hb, fun hn ↦ ?_⟩
  rw [unitNorm_congr hp (hs hx) (fun μ ↦ hout x hx μ (hn μ))]
  exact hb

/-- **Core `eq:chain-far-configuration` and the internal differences of
`eq:chain-far-configuration-bound`**. At every site outside `𝒵` the full
gradient uses the plain cut move. For the original plain configuration the
full bound holds when all four neighbours belong to `Y₁`, including those
in `𝒵`. Otherwise retain all internal differences. -/
theorem chainFarConfiguration_internal
    (h₃ : IsStep Q 𝓈 D₃ (a₃.rows D₃) 0 (a₃.error D₃) H₃)
    (h₂ : IsStep Q 𝓈 D₂ (a₂.rows D₂) (a₃.error D₃) (a₂.error D₂) H₂)
    (h₁ : IsStep Q 𝓈 D₀ (a₁.rows D₀) (a₂.error D₂) (a₁.error D₀) H₁)
    (ha : a₁.Bounds D₀ Q u) (hu : 2 * u ≤ 1 / 256)
    (hc : EqOnBondsIn (Y₁ \ 𝒵) c₁ ((D₀).gaugedMove a₁.K a₁.base.toConfig))
    (hp : EqOnBondsIn Y₀ cp cp₀) :
    EqOnBondsIn (Y₁ \ 𝒵) c₁ ((expMul (C.spacing 0 : ℂ) Dc cp).gauge ω) ∧
    ∀ x ∈ Y₁ \ 𝒵, ∀ t, 0 ≤ t → (𝓈).Far x t →
      unitNorm cp₀ Dc ((D₁).spacingAt x) x + gaugeError (ω x) ≤
        32 * Q.K₁ C.L * Real.exp (-(Q.rate / 16) * t) ∧
      internalUnitNorm Y₁ cp Dc ((D₁).spacingAt x) x + gaugeError (ω x) ≤
        32 * Q.K₁ C.L * Real.exp (-(Q.rate / 16) * t) ∧
      ((∀ μ, x + unit C.size μ ∈ Y₁) →
        unitNorm cp Dc ((D₁).spacingAt x) x + gaugeError (ω x) ≤
          32 * Q.K₁ C.L * Real.exp (-(Q.rate / 16) * t)) :=
  chainFarConfiguration_internal_on sdiff_subset_chainFarCut
    (fun _ hx _ ↦ add_unit_mem_chainFarCut (mem_sdiff.1 hx).2) h₃ h₂ h₁ ha hu hc hp

end AreSmallOld

end Label

end CoreLean.WilsonLoop
