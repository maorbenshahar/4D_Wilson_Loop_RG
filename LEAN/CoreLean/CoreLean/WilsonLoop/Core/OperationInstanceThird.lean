module

public import CoreLean.WilsonLoop.Core.OperationInstanceCharts
public import CoreLean.WilsonLoop.Core.ConstructionMembership
public import CoreLean.WilsonLoop.Core.ThirdInsideGlue

/-!
# Identifying the third pair of the operation

Core `prop:third-pair` and `def:evaluation-pairs`(ii). The inside charts are
glued on the components of the coarse reading set. The third configuration
comes from the whole third domain, including the extra layer on the finer grid.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace ConstructionChain

variable {C : CubeSystem} {A : ConstructionNumbers C G} {n : ℕ} {ℓ : Label C n}
  {d : ConstructionChain A ℓ} {f : d.Fields}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ


variable (d) in
/-- The half-scale minimiser of the tested term in `def:box-fluctuation`. -/
def halfField (T : Finset (C.pi n ℓ.ord_le).Idx) : GField G C.size :=
  (ℓ.boxHalfMinimiser d.P T d.stages (ℓ.boxGaugedData d.P.toOperationParams T
    (d.rotation T) (d.referenceData T) (d.lastData T))).extend 1

variable (d) in
/-- Data to be glued from `prop:third-inside` and the box gauge and form of
`prop:third-pair`. Only the transformations and forms of the inside charts are used. -/
structure Gluing where
  inside : {T // T ∈ d.components ∧ T ⊆ d.reading} → ThirdInsideFields G C.toScales
  v : Site C.size → GLN
  form : Form1 N C.size
  cutoff : Site C.size → ℝ
  smooth : Site C.size → ℝ

namespace Gluing

variable (g : d.Gluing)

/-- Put the minimisers of the operation into the inside charts before gluing. -/
def charts (T : {T // T ∈ d.components ∧ T ⊆ d.reading}) : ThirdInsideFields G C.toScales :=
  { g.inside T with half := d.halfField T.val }

/-- The gluing on `D_*` of Core `prop:third-inside`. -/
def glued : ThirdInsideFields G C.toScales :=
  ℓ.glueThirdInside d.P d.components d.reading g.charts

/-- Data of `prop:third-pair`, using the actual configurations at the links. -/
def data (f : d.Fields) (k₁ : Site C.size → GLN) : ThirdPairData N C.toScales where
  hole := ℓ.chainNbhd d.P.toOperationParams d.components 2
  core := ℓ.chainNbhd d.P.toOperationParams d.components 1
  radius := 8 * C.L ^ A.boundary.eMc * C.L ^ d.P.oldOrder n
  third := f.c₁
  base := f.centre.chain.base.toConfig
  half := g.glued.half.toConfig
  frameGauge := k₁
  boxGauge := ℓ.secondFrameGauge d.P d.components d.reading g.v
  boxForm := ℓ.secondBoxForm d.P d.components d.reading g.form
  innerGauge := g.glued.innerGauge
  realGauge x := g.glued.realGauge x
  surfaceGauge x := g.glued.surfaceGauge x
  surfaceForm := g.glued.surfaceForm
  cutoff := g.cutoff
  smooth := g.smooth

/-- The neighbourhood in the half-scale comparison is the whole third
neighbourhood, including bonds outside the smaller reading. -/
theorem half (f : d.Fields) (k₁ : Site C.size → GLN)
    (T : Finset (C.pi n ℓ.ord_le).Idx) (hT : T ∈ ℓ.componentsIn d.components d.readSites) :
    EqOnBondsIn (ℓ.oldNbhd T (d.P.oldOrder n) 3) (g.data f k₁).half
      (d.halfField T).toConfig := by
  obtain ⟨ht, hs⟩ := Label.mem_componentsIn.1 hT
  exact (d.small.glueThirdInside_half (P := d.P) g.charts
    ⟨T, ht, CubeGrid.unionSites_subset_unionSites.1 hs⟩).symm

/-- The continuation in `def:evaluation-pairs`(ii) also uses the bonds added by
`fineEnlarge`. On the coarse grid this statement has empty range. -/
theorem continuation (f : d.Fields) (k₁ : Site C.size → GLN) :
    ∀ b ∈ bondsIn d.regions.first, b ∉ bondsIn d.readSites →
      (g.data f k₁).third b.1 b.2 = f.c₁ b.1 b.2 :=
  fun _ _ _ ↦ rfl

/-- The named analytic input from `prop:third-pair` and `prop:third-pair-base`.
The frame, box data, inside charts and both configurations are fixed. -/
def Analytic (f : d.Fields) (W₁ : Config N C.size) (k₁ : Site C.size → GLN) : Prop :=
  ∃ (β β' t e eb α₀ : ℝ) (cr V : Config N C.size)
    (H₁ H₂ y₁ S₀ T₁ H : Form1 N C.size) (w : Site C.size → G.carrier)
    (h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)),
    ℓ.IsThirdPairOperation d.P d.components d.reading A.boundary.hG A.boundary.eMc
      β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ g.form H g.v w h₀ (g.data f k₁)

variable {g : d.Gluing} in
/-- Core `prop:third-pair` for the glued fields of one operation. This gives
the real representative to use in the formation of `def:evaluation-pairs`. -/
theorem Analytic.isThird {W₁ : Config N C.size} {k₁ : Site C.size → GLN}
    (h : g.Analytic f W₁ k₁) :
    f.IsThird W₁ k₁ (g.data f k₁) ∧
      ∃ F : GField G C.size, F.toConfig = (g.data f k₁).gaugeField := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hop⟩ := h
  exact Fields.isThird_of_operation hop (.refl _ _) (.refl _ _) (g.half f k₁)

end Gluing

end ConstructionChain

end CoreLean.WilsonLoop
