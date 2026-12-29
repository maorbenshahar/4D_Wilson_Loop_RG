module

public import CoreLean.WilsonLoop.Core.LabelDataRealExists

/-!
# The data of a real pair for the action comparisons

`RealLabelSetting` collects the lattice, component and fields of Core `lem:label-data-real`.
The estimates in `lem:old-region-configuration` and `prop:lumped-real` use different
smallness thresholds on the same data. `RealLabelSetting.IsSmall` keeps those thresholds
separate from the fields.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- A real pair and stage coordinates for a small old component (Core `lem:label-data-real`).
The minimiser constants and the block exponent are fixed before choosing the lattice. -/
structure RealLabelSetting (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) where
  C : CubeSystem
  hL : 28 ≤ C.L
  𝔫 : StageNumbers C G
  setting : 𝔫.MinimiserSetting K hr hG eMc
  mean : 𝔫.UsesMeanTransports
  n : ℕ
  ℓ : Label C n
  P : ROperationParams
  X : Finset (C.pi n ℓ.ord_le).Idx
  hX : ℓ.IsSmallOld P.toOperationParams X
  ε : ℝ
  ε_pos : 0 < ε
  R : SignedPerm (Fin 4)
  V : GField G (C.cellNum n)
  F : Data G C.toScales
  B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ
  B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG
  realFields : hX.IsRealFields hL 𝔫 ε V F B' B

/-- The three size bounds of Core `lem:label-data-real`, at the indicated thresholds. -/
def RealLabelSetting.IsSmall {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {eMc : ℕ} (d : RealLabelSetting K hr hG eMc) (δ c₁₀ cX : ℝ) : Prop :=
  (d.C.M : ℝ) ^ 16 * d.ε ≤ 5 * c₁₀ ∧ (d.C.M : ℝ) ^ 5 * d.C.R d.n * d.ε ≤ 5 * c₁₀ ∧
    Label.labelDataSize d.C d.P d.n δ d.ε ≤ cX

end CoreLean.WilsonLoop
