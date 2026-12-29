module

public import CoreLean.WilsonLoop.Core.BoxPairTrivial
public import CoreLean.WilsonLoop.Core.ChainSourceFrame
public import CoreLean.WilsonLoop.Core.ThirdInsideGlue
public import CoreLean.WilsonLoop.Core.ThirdPairRegular

/-!
# The last test against the background of the term

## Main statements

* `MinimiserConstants.IsMinimalOrbit.exists_lastTestBackground` applies the second
  comparison alone to a background with the stated data on one component.
* `Label.AreSmallOld.isLastTestBackground_glue` gives the relation for the real
  configuration of the glued moves, including at the regular data.

## Implementation notes

The gauge in `IsLastTestBackground` is the inverse of the one in the second identity.
The norm bound uses the sum in the comparison estimate.

## References

Core, `lem:last-test-background`(i), `eq:last-test-background`, `prop:third-inside`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}

/-- Read the second identity of `eq:third-inside` in the gauge of
`lem:last-test-background`(i), for any background agreeing on the bonds of the boxes.

The Core names all of `Y_h^-`. By the convention after `def:successive-sequences` we read
the interior bounds on `Y_h^- ∩ W⁺` (MathePhysics#87). -/
theorem isLastTestBackground_of_move {U V R : Config N C.size} {w : Site C.size → G.carrier}
    {H : Form1 N C.size} {β e : ℝ} (hV : EqOnBondsIn (ℓ.thirdBox P 𝒳 Y) V R)
    (heq : EqOnBondsIn (ℓ.thirdBox P 𝒳 Y) R
      ((expMul (C.spacing 0 : ℂ) H U).gauge fun z ↦ w z))
    (hH : ∀ μ z, H μ z ∈ G.lie)
    (hb : ∀ x ∈ ℓ.thirdBoxInner P 𝒳 Y, InsideBoundAt C.toScales U H (fun z ↦ w z)
      (ℓ.toDomainSeq.toDomSeq.sc x) x β
      (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e)) :
    ℓ.IsLastTestBackground P 𝒳 Y e U V w⁻¹ H where
  eq := by
    have h := (hV.trans heq).gauge (u := (fun z ↦ (w z : (Matrix (Fin N) (Fin N) ℂ)ˣ))⁻¹)
      (v := (fun z ↦ (w z : (Matrix (Fin N) (Fin N) ℂ)ˣ))⁻¹) (fun _ _ ↦ rfl)
    rwa [Config.gauge_gauge_inv] at h
  mem b _ := hH b.1 b.2
  bound x hx := (hb x hx).sum_le

namespace AreSmallOld

variable {F : {X // X ∈ 𝒳 ∧ X ⊆ Y} → ThirdInsideFields G C.toScales}
  {β e : ℝ} {d : ℕ} {cr c : Config N C.size}
  (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
  (hL : 28 ≤ C.L)
include h𝒳 hY hL

/-- `eq:last-test-background` for `c₁ʳ` on all components in the domain, with the very
same number as in the bounds of the moves. -/
theorem isLastTestBackground_glue (hF : ∀ X, ℓ.IsThirdInside P X.val cr c (F X) β e d) :
    ℓ.IsLastTestBackground P 𝒳 Y e (ℓ.glueThirdInside P 𝒳 Y F).half.toConfig cr
      (ℓ.glueThirdInside P 𝒳 Y F).realGauge⁻¹ (ℓ.glueThirdInside P 𝒳 Y F).realForm :=
  isLastTestBackground_of_move (.refl _ _) (h𝒳.glueThirdInside_real_eq hY hF)
    (fun μ z ↦ (h𝒳.glueThirdInside_mem hY hF μ z).2.1)
    fun _ hx ↦ (h𝒳.glueThirdInside_bounds hY hF hL hx).2

/-- At the regular data the same conclusion of `lem:last-test-background`(i) holds for
`c₁` itself. The centre and its extension from the support agree on every box. -/
theorem isLastTestBackground_at_centre [NeZero N] {𝔫 : StageNumbers C G}
    {W Y₁ : Finset (Site C.size)} (Z : MinimiserCentre G C.toScales)
    (hW : ℓ.thirdBox P 𝒳 Y ⊆ W)
    (hF : ∀ X, ℓ.IsThirdInside P X.val ((SupportField.restrict W Z.field).extend 1).toConfig
      c (F X) β e d) :
    ℓ.IsLastTestBackground P 𝒳 Y e (ℓ.glueThirdInside P 𝒳 Y F).half.toConfig
      ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).complexAxialMinimiser 𝔫.cubeTest.hG W Z.data Z.field
        Z.radius Z.bound (Z.data.toLayer _)) (ℓ.glueThirdInside P 𝒳 Y F).realGauge⁻¹
      (ℓ.glueThirdInside P 𝒳 Y F).realForm := by
  rw [DomainSeq.complexAxialMinimiser_self]
  exact isLastTestBackground_of_move
    ((SupportField.eqOnBondsIn_toConfig_extend_restrict W Z.field 1).mono hW).symm
    (h𝒳.glueThirdInside_real_eq hY hF) (fun μ z ↦ (h𝒳.glueThirdInside_mem hY hF μ z).2.1)
    fun _ hx ↦ (h𝒳.glueThirdInside_bounds hY hF hL hx).2

end AreSmallOld

end Label

open GaugeGroup

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The last test against the term background on one component** (Core,
`lem:last-test-background`(i)). Use the second identity with the background in place
of `c₁ʳ`. The data bounds `b₀` and `t` in `IsThirdRealConfig` are respectively
`2δ'_n + 2α₁ a_h/a_n` and `C_d ε_⋆` in the Core. No complex row is required.

The Core names all of `Y_h^-`. By the convention after `def:successive-sequences` we read
the interior bounds on `Y_h^- ∩ W⁺` (MathePhysics#87). -/
theorem MinimiserConstants.IsMinimalOrbit.exists_lastTestBackground
    (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ (a ρ A : ℝ) (m : ℕ), 0 < a ∧ a ≤ K.a₁v ∧ 0 < ρ ∧ 0 ≤ A ∧
      ∀ ⦃T : CubeSystem⦄ ⦃n : ℕ⦄ ⦃ℓ : Label T n⦄ ⦃P : ROperationParams⦄
        ⦃X : Finset (T.pi n ℓ.ord_le).Idx⦄ ⦃𝔫 : StageNumbers T G⦄ ⦃eMc : ℕ⦄,
        m ≤ eMc → 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports → 28 ≤ T.L →
        ℓ.IsSmallOld P.toOperationParams X → P.aStar ≤ a →
        ∀ ⦃cR CR : ℝ⦄, K.IsLocalReferenceConstants hG eMc cR CR → K.B₃ * P.aStar ≤ cR →
        CR * (K.B₃ * P.aStar) ≤ WalkLocal.retainedVectorSchauderGaugeCutoff N →
        ∀ ⦃V : Data G T.toScales⦄, ℓ.IsBoxHalfRegular P X 𝔫 V →
        ∀ ⦃k : ℕ⦄ ⦃hk : k ≤ T.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq T.toScales k hk R⦄
          ⦃W : Finset (Site T.size)⦄ ⦃V₁ : Data G T.toScales⦄ ⦃U : SupportField G W⦄
          ⦃B : (j : ℕ) → Fin 4 × Site (T.cellNum j) → LieSpace 𝔫.cubeTest.hG⦄ ⦃t b₀ : ℝ⦄,
          ℓ.IsThirdRealConfig P X 𝔫 V D V₁ Q.a₀ U B t b₀ → t ≤ ρ → 0 ≤ b₀ →
        ∃ (H : Form1 N T.size) (w : Site T.size → G.carrier),
          ∀ ⦃β e : ℝ⦄, 0 < β → β < 1 →
          insideFactor β * (A * (b₀ + Real.exp (-(Q.δ₂ / 32 *
            (T.L * T.M * T.R (P.oldOrder n + 1)))) * t)) ≤ e →
          ℓ.IsLastTestBackgroundOnRegion P {X} X e
            ((ℓ.boxHalfMinimiser P X 𝔫 V).extend V.background).toConfig
            (U.extend V.background).toConfig w⁻¹ H ∧
          ∀ x ∈ ℓ.boxHalfInner P.toOperationParams X,
            InsideBoundAt T.toScales ((ℓ.boxHalfMinimiser P X 𝔫 V).extend V.background).toConfig H
              (fun z ↦ w z) (ℓ.toDomainSeq.toDomSeq.sc x) x β
              (oldLayerDecay T.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e) := by
  obtain ⟨a, ρ, A, m, ha, ha₁, hρ, hA, second⟩ := hK.exists_eq_move_boxHalfMinimiser hQ
  refine ⟨a, ρ, A, m, ha, ha₁, hρ, hA, ?_⟩
  intro T n ℓ P X 𝔫 eMc hm hS h𝔱 hL hX haS cR CR hR hcR hCR V hV k hk R _ D W V₁ U B t b₀
    hU ht hb₀
  obtain ⟨H, hH, w, heq, hw, hs, hbd⟩ := second hm hS h𝔱 hL hX haS hR hcR hCR hV hU ht hb₀
  have hY : Cubes.IsUnionOfComponents {X} X := fun Z hZ _ ↦ (mem_singleton.1 hZ).subset
  have hbox : ℓ.thirdBox P {X} X ⊆ ℓ.boxHalfSites P X := by
    rw [Label.thirdBox, Label.thirdBoxRegion, Label.chainNbhd_singleton]
    exact inter_subset_inter inter_subset_right Subset.rfl
  refine ⟨ℓ.extendInsideForm H, w, fun β e hβ hβ' he ↦ ?_⟩
  have hb := hbd.insideBound hX hβ hβ' he
  have heq' := eqOnBondsIn_of_restrict_spacingMove (S := T.toScales) (hH := hH) (w := w) heq
  have hu := (SupportField.eqOnBondsIn_extend 1 V.background U).mono hU.boxHalfSites_subset
  have hv := SupportField.eqOnBondsIn_extend 1 V.background (ℓ.boxHalfMinimiser P X 𝔫 V)
  have hv₀ : EqOnBondsIn (ℓ.boxHalfSites P X \ ℓ.Ω 1) (U.extend V.background).toConfig
      ((ℓ.boxHalfMinimiser P X 𝔫 V).extend V.background).toConfig := by
    intro d hd
    obtain ⟨hx, hy⟩ := mem_bondsIn.1 hd
    exact congrArg Subtype.val (hU.eq_boxHalfMinimiser_of_layer_zero hS hX hV
      (bondsIn_mono (sdiff_subset.trans inter_subset_left) hd) (mem_sdiff.1 hx).2
      (mem_sdiff.1 hy).2)
  obtain ⟨heq'', hz⟩ := Label.extend_inside_move heq' hu hv hv₀
    (fun x hx ↦ congrArg Subtype.val (hw x hx)) hs
  have hbd' := fun x hx ↦ Label.insideBoundAt_extend hX hL hx (hb x hx) hv hz
  refine ⟨⟨Label.isLastTestBackground_of_move (.refl _ _) (heq''.mono hbox) ?_
    (β := β) (fun x hx ↦ hbd' x ?_), ?_⟩, hbd'⟩
  · intro μ z
    simp only [Label.extendInsideForm]
    split_ifs
    · exact hH _ _
    · exact G.zero_mem_lie
  · obtain ⟨Z, hz⟩ := (hX.areSmallOld_singleton.mem_thirdBoxInner_iff hY).1 hx
    rwa [mem_singleton.1 Z.2.1] at hz
  · intro b hb
    rw [Label.thirdBoxRegion, Label.chainNbhd_singleton] at hb
    obtain ⟨hx, hy⟩ := mem_bondsIn.1 hb
    have hx' := (mem_sdiff.1 hx).2
    have hy' := (mem_sdiff.1 hy).2
    simp only [Config.gauge, Pi.inv_apply, hw _ hx', hw _ hy', inv_one, Subgroup.coe_one,
      one_mul, mul_one]
    exact congrArg Subtype.val (hU.eq_boxHalfMinimiser_of_layer_zero hS hX hV
      (bondsIn_mono (sdiff_subset.trans inter_subset_right) hb) hx' hy')

end CoreLean.WilsonLoop

end
