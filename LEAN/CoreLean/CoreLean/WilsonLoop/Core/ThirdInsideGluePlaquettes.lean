module

public import CoreLean.WilsonLoop.Core.ThirdInsideGlue

/-!
# Regular plaquettes of the last-test field on the union of the boxes

## Main statements

`Label.AreSmallOld.hasThirdPlaquettes_glue` gives the plaquette input of `prop:third-pair`
with the constant `B₃ a_⋆`. The corners in `Y_h^-` are in the same component and have
the same layers in the label and the sequence of the box.

## References

Core, `thm:minimiser`(i), `prop:third-inside`, `eq:regular-fields`, `prop:third-pair`(v).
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

variable [NeZero N] [CompactSpace G.carrier] {𝔫 : StageNumbers C G} {B₃ : ℝ}

/-- The measurable representative of `U_{h,1/2}` is regular with constant `B₃ a_⋆`
(Core, `thm:minimiser`(i)). Use the smaller of the two regularity bounds of `D_h`. -/
theorem IsBoxHalfRegular.mem_regularFields {X : Finset (C.pi n ℓ.ord_le).Idx}
    {V : Data G C.toScales} (hV : ℓ.IsBoxHalfRegular P X 𝔫 V)
    (hM : ℓ.BoxHalfMinimal P X 𝔫 B₃) (hB : 0 ≤ B₃) :
    ℓ.boxHalfMinimiser P X 𝔫 V ∈ regularFields (ℓ.boxHalfSeq P X 𝔫)
      (ℓ.boxHalfSites P X) 𝔫.cubeTest.hG (B₃ * P.aStar) := by
  unfold BoxHalfMinimal at hM
  rw [boxHalfMinimiser, hM.measurableAxialMinimiser_eq]
  rcases le_total P.aStar 𝔫.cubeTest.a₁v with h | h
  · exact hM.axialMinimiser_mem_regularFields 𝔫.𝔱 P.aStar_pos.le h hV.1
  exact regularFields_mono (mul_le_mul_of_nonneg_left h hB)
    (hM.axialMinimiser_mem_regularFields 𝔫.𝔱 hM.a₁v_nonneg le_rfl hV.2)

/-- The half field of the glued data is group valued everywhere. Its plaquettes on the
inner boxes satisfy `eq:regular-fields` with no loss of a factor of `L²` in passing from
the box sequence to the label (Core, `prop:third-inside`, `prop:third-pair`).

The Core names all of `Y_h^-`. Following the convention after `def:successive-sequences`,
we require the plaquette corners to lie in `Y_h^- ∩ W⁺` (MathePhysics#87). -/
theorem AreSmallOld.hasThirdPlaquettes_glue
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hL : 28 ≤ C.L) (hB : 0 ≤ B₃)
    (hM : ∀ X : {X // X ∈ 𝒳 ∧ X ⊆ Y}, ℓ.BoxHalfMinimal P X 𝔫 B₃)
    {F : {X // X ∈ 𝒳 ∧ X ⊆ Y} → ThirdInsideFields G C.toScales}
    (hF : ∀ X, ∃ V, ℓ.IsBoxHalfRegular P X.val 𝔫 V ∧
      (F X).half = (ℓ.boxHalfMinimiser P X 𝔫 V).extend V.background)
    (D : ThirdPairData N C.toScales) :
    IsGField G (D.withInside (ℓ.glueThirdInside P 𝒳 Y F)).half ∧
    ℓ.HasThirdPlaquettes P 𝒳 Y (B₃ * P.aStar) (D.withInside (ℓ.glueThirdInside P 𝒳 Y F)).half := by
  refine ⟨(ℓ.glueThirdInside P 𝒳 Y F).half.isGField_toConfig, fun i y μ ν hp ↦ ?_⟩
  have hy := (mem_inter.1 (hp (mem_plaqCorners_self _ _ _))).1
  obtain ⟨X, hx⟩ := (h𝒳.mem_thirdBoxInner_iff hY).1 hy
  have hw := hL.trans (L_le_chainWidth C n P.toOperationParams)
  have hcorner : plaqCorners y μ ν ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 := by
    have near (z) (hz : z ∈ plaqCorners y μ ν) (hd : dinf y z ≤ 2) :=
      h𝒳.mem_oldNbhd_of_dinf_le X.2.1 (by norm_num) (by norm_num)
        (mem_inter.1 (mem_boxHalfInner.1 hx).1).1
        (mem_inter.1 (mem_inter.1 (thirdBoxInner_subset_thirdBox
          (mem_inter.1 (hp hz)).1)).1).2 (by omega)
    apply plaqCorners_subset_iff.2
    have h := plaqCorners_subset_iff.1 (Subset.rfl : plaqCorners y μ ν ⊆ _)
    exact ⟨(mem_inter.1 (mem_boxHalfInner.1 hx).1).1,
      near _ h.2.1 ((dinf_self_add_unit y μ).trans one_le_two),
      near _ h.2.2.1 ((dinf_self_add_unit y ν).trans one_le_two),
      near _ h.2.2.2 ((dinf_triangle _ (y + unit _ μ) _).trans
        (add_le_add (dinf_self_add_unit y μ) (dinf_self_add_unit _ ν)))⟩
  obtain ⟨V, hV, heq⟩ := hF X
  have hΩ : plaqCorners y μ ν ⊆ ℓ.boxHalfSites P X ∩ (ℓ.boxHalfSeq P X 𝔫).Ω i := by
    intro z hz
    obtain ⟨hzY, hzi⟩ := mem_inter.1 (hp hz)
    have hzX : z ∈ ℓ.boxHalfSites P X := mem_inter.2
      ⟨hcorner hz, (mem_inter.1 (thirdBoxInner_subset_thirdBox hzY)).2⟩
    have hin : z ∈ ℓ.boxHalfInner P.toOperationParams X := by
      refine mem_boxHalfInner.2 ⟨hzX, fun w hwX ↦ ?_⟩
      by_contra! hlt
      have hwY : w ∈ ℓ.thirdBoxRegion P 𝒳 Y :=
        by_contra fun hn ↦ hlt.not_ge ((mem_filter.1 hzY).2 w hn)
      exact hwX (h𝒳.mem_oldNbhd_of_dinf_le X.2.1 (by norm_num) (by norm_num) (hcorner hz)
        (mem_inter.1 hwY).2 (by omega))
    refine mem_inter.2 ⟨hzX, ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.mem_iff z i).2 ?_⟩
    rw [(h𝒳 _ X.2.1).sc_boxHalfSeq_of_mem_boxHalfInner hL hin,
      (h𝒳 _ X.2.1).sc_truncate_of_mem_oldNbhd_three (hcorner hz)]
    exact (ℓ.toDomainSeq.toDomSeq.mem_iff z i).1 hzi
  have hi := ((ℓ.toDomainSeq.toDomSeq.mem_iff y i).1
    (mem_inter.1 (hp (mem_plaqCorners_self _ _ _))).2).trans (ℓ.toDomainSeq.toDomSeq.sc_le y)
  have he := h𝒳.glueThirdInside_half F X
  rw [heq] at he
  rw [ThirdPairData.withInside, ← plaq_congr_of_bondsIn he hcorner]
  exact plaqDev_extend_le_of_mem_regularFields _ 𝔫.cubeTest.hG (mul_nonneg hB P.aStar_pos.le)
    (hV.mem_regularFields (hM X) hB) V.background hi hΩ

end Label

end CoreLean.WilsonLoop

end
