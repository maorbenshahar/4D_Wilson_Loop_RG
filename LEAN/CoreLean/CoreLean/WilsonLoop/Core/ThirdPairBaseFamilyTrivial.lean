module

public import CoreLean.WilsonLoop.Core.ThirdPairBaseFamilyLabel
public import CoreLean.WilsonLoop.Core.ThirdPairBaseReference

/-!
# The hypotheses on the third pair hold at the trivial configuration (Core `prop:third-pair-base`)

The structure `Label.IsThirdPairFamily`, the hypotheses of `prop:third-pair-base` on the first
operation, holds for the trivial configuration, with every bound: its hypotheses can be met.

## Main statements

* `DomainSeq.minimiserAt_one`: the minimiser about the trivial centre at the trivial data.
* `Label.exists_isThirdPairFamily_one`: the family of the trivial third pair.

## References

* Core, `prop:third-pair-base`, `def:chain-pair`(v).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The minimiser at the trivial data about the trivial centre is trivial.** -/
theorem DomainSeq.minimiserAt_one {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D : DomainSeq S e he R) (hG : G.LieInput) (Y : Finset (Site S.size)) {Z : MinimiserCentre G S}
    (hd : Z.data = 1) (hf : Z.field = 1) :
    D.minimiserAt hG Y Z (1 : Data G S).toComplex = 1 := by
  rw [DomainSeq.minimiserAt, hd, ComplexData.piecewise_self, ComplexData.toLayer_toComplex,
    DomainSeq.complexAxialMinimiser_self, hf]
  rfl

namespace Label

variable [CompactSpace G.carrier] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : ROperationParams)
  (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (Y : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The hypotheses of `prop:third-pair-base` on the first operation hold for the trivial
configuration**, with every bound, on every open set of parameters, all of them real, about a
trivial centre at which the background field is defined. -/
theorem exists_isThirdPairFamily_one (𝔟 : BoundaryParams C G) (hGc : G.carrier ≤ G.complexified)
    (hL : 28 ≤ C.L) (heMc : 1 ≤ 𝔟.eMc) (W : Finset (Site C.size)) {β t e eb α₀ q a₀v ε : ℝ}
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (ht : 0 ≤ t) (he : C.spacing (P.oldOrder n) / C.spacing n * t ≤ e)
    (heb : 0 ≤ eb) (hα₀ : 0 ≤ α₀) (hq : 0 ≤ q) (hε : 0 ≤ ε)
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    {Z : MinimiserCentre G C.toScales} (hd : Z.data = 1) (hf : Z.field = 1) (hρ : 0 ≤ Z.radius)
    (hcol : (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites Y)).HasCollar
      ((C.pi n ℓ.ord_le).unionSites Y ∩ W))
    (hbase : (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites Y)).IsSupportBackgroundBase 𝔟.hG
      ((C.pi n ℓ.ord_le).unionSites Y ∩ W) a₀v 1 1 Z.radius Z.bound) {Q : Set E} (hQ : IsOpen Q) :
    ∃ D : ThirdPairData N C.toScales, ℓ.IsThirdPairFamily P 𝒳 Y 𝔟 W β β t e eb α₀ q a₀v ε 1 Z
      (fun _ ↦ 1) D Q Q (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) fun _ ↦ 0 := by
  obtain ⟨D, ⟨h₁, h₂, h₃, h₄⟩, hD⟩ := ℓ.exists_isThirdPairOperation_one P 𝒳 Y (hG := 𝔟.hG) hGc hL
    heMc 𝔟.eMc_add_two_le hβ hβ₁ ht he heb hα₀ h𝒳 hY
  have hDD : D.withThird 1 (fun _ ↦ 1) (fun _ ↦ 1) = D := by
    cases D
    simp only at h₂ h₃ h₄
    subst h₂ h₃ h₄
    rfl
  have hmin := (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites Y)).minimiserAt_one 𝔟.hG
    ((C.pi n ℓ.ord_le).unionSites Y ∩ W) hd hf
  have hdef : (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites Y)).IsMinimiserAtDefined 𝔟.hG
      ((C.pi n ℓ.ord_le).unionSites Y ∩ W) a₀v Z (1 : Data G C.toScales).toComplex := by
    have h := LocalisedSetting.isFlowArgument_one (𝔖 := ℓ.labelSetting 𝔟 hL
      ((C.pi n ℓ.ord_le).unionSites Y) W) (ν := ⟨a₀v, 0, Z.radius, Z.bound, 0, 0⟩) (hG := 𝔟.hG)
      hd hf (hR := ?_) hcol hbase hρ le_rfl le_rfl
    · have := h.isFlowBase.isDefined
      rwa [Scales.complexAverages_one] at this
    · exact Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by omega) _)
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  exact ⟨D, {
    isHolomorphicFamily := ThirdPairData.isHolomorphicFamily_const hGc hQ _ 1
      (fun _ ↦ one_mem _) fun _ ↦ one_mem _
    exists_isThirdPairOperation := fun p _ ↦ ⟨1, 1, 0, 0, 0, 0, 0, 0, 0, 1, fun _ ↦ 1,
      fun _ _ ↦ (1 : G.carrier), hDD.symm ▸ hD, by
        rw [h₁, expMul_zero_left]⟩
    frameForm_mem := fun _ _ _ _ ↦ ⟨(G.lieCSubmodule 𝔟.hG).zero_mem, by simpa using hlog⟩
    frameGauge_eq := fun _ _ _ _ _ ↦ ⟨1, 1, 1, by simp, by simpa using hq, by simpa using hq,
      by simpa using hq⟩
    third_eq := fun _ _ ↦ ⟨_, hdef, hmin.symm⟩
    exists_data := fun _ _ ↦ ⟨1, (isRegularData_one _ _ _).mono hε, hdef, by
      rw [hmin]⟩ }⟩

end Label

end CoreLean.WilsonLoop

end
