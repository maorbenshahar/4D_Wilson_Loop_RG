module

public import CoreLean.WilsonLoop.Core.ComponentIntegralBound
public import CoreLean.WilsonLoop.Core.ComponentTermsCost
public import CoreLean.WilsonLoop.Core.ConstructionRealPoint
public import CoreLean.WilsonLoop.Core.OuterVariables

/-!
# The evaluations in the component integral — Core `def:component-cost`

`attachedTerms` selects old indices from the effective action. `realComponentPairs`
uses the two alternatives of `prop:lumped-real` on the bonds of the enlarged body.
`ComponentEvaluation.costPoint` evaluates `def:left-behind` with the given chain
families. The domain of the cost is the image of the real readings on the support
specified by the box, stage and half-step tests of `def:component-measure`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N n : ℕ} {C : CubeSystem} {G : GaugeGroup N}

namespace Label

/-- A site lies in the cell of a layer point of `Γ_i ∩ Z` for some `i ≤ h`
(Core `def:component-cost`). -/
def inOldCell (ℓ : Label C n) (Q : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (x : Site C.size) : Prop :=
  ∃ i : Fin (Q.oldOrder n + 1),
    (C.cells i (ℓ.fin_oldOrder_le_k Q i)).cubeOf x ∈
      ℓ.toDomainSeq.layer i (ℓ.fin_oldOrder_le_k Q i) ∩
        (C.cells i (ℓ.fin_oldOrder_le_k Q i)).pointsIn
          (ℓ.Z (Q.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)

end Label

namespace CoreTerm

variable (t : CoreTerm C G n) (Q : OperationParams) (X : Finset (C.pi n t.label.ord_le).Idx)

/-- Attachment of an old index, Core `def:component-cost`. For a cell we use its
centre as in `def:lower-cells`. A remainder has no distinguished base point in
`TermIndex`. We allow a point of its domain of least layer, following "The cubes"
in the proof of `thm:inductive`(iii), including ties. -/
def attachedToOld : TermIndex C → Prop
  | .boundary j hj Y => ¬ Disjoint ((t.action.B j hj).support Y)
      (t.label.Z (Q.oldOrder n) ∩ (C.pi n t.label.ord_le).unionSites X)
  | .relic r hr => ¬ Disjoint ((t.action.relic r hr).term.support {(t.action.relic r hr).cube})
      (t.label.Z (Q.oldOrder n) ∩ (C.pi n t.label.ord_le).unionSites X)
  | .cell j hj b => j ≤ Q.oldOrder n ∧ t.label.inOldCell Q X ((C.pi j hj).centre b)
  | .regular j hj z _ | .second j hj z _ | .coupling j hj z =>
    j ≤ Q.oldOrder n ∧ t.label.inOldCell Q X ((C.cells j hj).centre z)
  | .rTerm j hj Y => j ≤ Q.oldOrder n ∧
    ∃ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites Y),
      t.label.inOldCell Q X ((C.cells j hj).centre z) ∧
      ∀ w ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites Y),
        t.label.toDomainSeq.toDomSeq.sc ((C.cells j hj).centre z) ≤
          t.label.toDomainSeq.toDomSeq.sc ((C.cells j hj).centre w)

open Classical in
/-- The old indices removed from (K1) and (K2), Core `def:component-cost`. -/
def attachedTerms : Finset (TermIndex C) :=
  (t.action.terms t.label).filter (t.attachedToOld Q X)

@[simp] theorem mem_attachedTerms {k : TermIndex C} :
    k ∈ t.attachedTerms Q X ↔ k ∈ t.action.terms t.label ∧ t.attachedToOld Q X k := by
  classical
  exact mem_filter

end CoreTerm

namespace Label

variable {S : ParameterSystem} [CompactSpace G.carrier] [NeZero N]
  {t : CoreTerm S.toCubeSystem G n} {P : ROperationParams} {ρ : t.label.RChoice}
  {X : Finset (S.pi n t.label.ord_le).Idx} {hL : 28 ≤ S.L}
  {𝔫 : StageNumbers S.toCubeSystem G} {d : DensityConstants S.toCubeSystem G}
  {hLR : 27 < S.L * S.R n}

/-- Data of `def:evaluation-pairs` and `lem:real-point` for the component integral. -/
structure ComponentPairSpace (C : CubeSystem) (G : GaugeGroup N) where
  /-- The parameters of the pairs. -/
  params : PairSpaceParams N C G
  /-- Domains at each scale. -/
  domains : ℕ → Set (Finset (Site C.size))
  /-- Layer radii. -/
  radii : EvaluationRadii
  /-- Root and twist classes. -/
  classes : ConstructionClasses C G
  /-- Roots at the distinguished real parameters. -/
  roots : classes.RealRoots

/-- Core `prop:lumped-real`. Restrict the new background at a field of the term,
or take the real point of a scaled construction pair with the same formation. -/
def realComponentPairs (ℓ : Label S.toCubeSystem n) (ρ : ℓ.RChoice)
    (hLR : 27 < S.L * S.R n) (X : Finset (S.pi n ℓ.ord_le).Idx)
    (d : DensityConstants S.toCubeSystem G) (𝔫 : StageNumbers S.toCubeSystem G)
    (W : ComponentPairSpace S.toCubeSystem G) : Set (PairOn N (ℓ.bodyDomain X 3)) :=
  {p | (∃ u : CoreTerm S.toCubeSystem G n, u.label = ℓ.rLabel ρ hLR ∧
          ∃ x ∈ u.history, u.testFunction d x ≠ 0 ∧
            p = PairOn.ofCurrent (S.spacing 0 : ℂ) 𝔫.cubeTest.hG _ (u.backgroundConfig x)) ∨
    ∃ (Y : Finset (Site S.size)) (hy : ℓ.bodyDomain X 3 ⊆ Y), ∃ o κ q U B r,
      HasRealPoint W.params W.domains W.radii W.roots o κ (ℓ.rLabel ρ hLR).Ω n Y q U B r ∧
      HasScaledConditions W.params (ℓ.rLabel ρ hLR).Ω W.radii κ n q U B ∧
      r.IsReal G ∧ p = r.restrict hy}

/-- The entries of `def:left-behind` for a fixed old term and operation at a single
argument. The old action is taken from the term, the new label from the operation. -/
structure ComponentEvaluation (t : CoreTerm S.toCubeSystem G n) {ρ : t.label.RChoice}
    (hρ : t.label.AreSmallOld P.toOperationParams ρ.treated) (hL : 28 ≤ S.L)
    (𝔫 : StageNumbers S.toCubeSystem G) where
  /-- Orientations of the boxes. -/
  R : Finset (S.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)
  /-- Centres for the body chains. -/
  centre : t.label.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG
  /-- Rate of the chain. -/
  rate : ℝ
  /-- Chain families. -/
  families : ChainFamilies hρ hL 𝔫.toBoundaryParams rate
  /-- The type of history marks. -/
  Mark : Type
  /-- The trivial mark. -/
  zero : Mark
  /-- History index of the term. -/
  history : S.HistorySlot n t.label.ord_le → Mark
  /-- Frames, rotations, boundary fields and functions of (K0), (K5), (K7). -/
  entries : LeftBehindEntries N t.label Mark
  /-- The fields of the term being formed. -/
  point : t.label.LeftBehindPoint P.toOperationParams 𝔫.cubeTest.hG t.Pending
  /-- New effective action on the common pending space. -/
  newAction : TermAction N S.toCubeSystem t.Pending
  /-- Couplings of the density. -/
  couplings : DensityCouplings N S.toCubeSystem
  /-- Pair sets of the regular family. -/
  regular : (j : ℕ) → (hj : j ≤ S.k) → PairSets N (S.pi j hj)
  /-- Pair sets of the derived family. -/
  derived : (j : ℕ) → (hj : j ≤ S.k) → PairSets N (S.pi j hj)
  /-- Real gauge field of the pair, extended to the torus. -/
  U : GField G S.size

namespace ComponentEvaluation

variable {hρ : t.label.AreSmallOld P.toOperationParams ρ.treated}
  (e : ComponentEvaluation t hρ hL 𝔫)

/-- Values in Core `def:component-cost`, with (K1)–(K7) evaluated by `def:left-behind`. -/
def costPoint (hLR : 27 < S.L * S.R n) (X : Finset (S.pi n t.label.ord_le).Idx)
    (s : ℝ) (φ : ℕ → Site S.size → ℝ) : t.label.ComponentCostPoint P X 𝔫 where
  values := hρ.leftBehindValues hL 𝔫 e.R s φ e.centre e.families e.entries e.point
    t.action e.newAction e.couplings (t.label.rLabel ρ hLR) e.regular e.derived
    e.zero e.history P.width ρ.first
  centre := e.centre.label X
  V := Data.averages 𝔫.cubeTest.hr e.U n
  R := e.R X

variable {hX : t.label.IsSmallOld P.toOperationParams X}
  {O : t.label.OldRegionFields G P X} {R : SignedPerm (Fin 4)}

/-- The field identifications of a real evaluation of Core `def:left-behind`. They are
asked on the measured bonds, with the unit-lattice identification for the stars.
The old field is the datum of the projection of `def:component-measure`. -/
structure ReadsAt (q : PairOn N (t.label.bodyDomain X 3))
    (y : hX.TreatedVariables hL 𝔫 O R) : Prop where
  /-- Both entries on bonds with both ends in the enlarged body. -/
  pair : PairOn.ofConfig (t.label.bodyDomain X 3) e.point.frame.pairConfig
    (e.point.frame.pairEntry (S.spacing 0 : ℂ)) = q
  /-- The chosen extension represents the first entry on these bonds. -/
  config : ∀ b, e.U.toConfig b.1.1 b.1.2 = q.U b
  /-- Orientation used in the integral. -/
  orientation : e.R X = R
  /-- Fields of the old component. -/
  old : e.point.old X = O.data y.2
  /-- The real coordinates used for the cost. -/
  centre : (e.centre.label X).coord = e.point.coord X
  /-- `B'` on the free bonds off the tree. -/
  box : ∀ b : hX.boxVariableBonds hL R,
    e.point.box X b.1.1 b.1.2 = LieSpace.val (y.1.1 b)
  /-- `g_j B_j` on the stars of the stages. -/
  star : ∀ (m : Fin P.depth) b b',
    S.unitBond (P.oldOrder n + m) ((hX.isActive.oldOrder_add_lt m.2).trans_le t.label.ord_le)
      b.1 = b'.1 →
    e.point.coord X m (hX.isActive.oldOrder_add_lt m.2) b' =
      𝔫.g (P.oldOrder n + m) • y.1.2.1 m b
  /-- `A'_j` on the outer bonds. -/
  outer : ∀ (m : Fin P.depth) b,
    S.latticeForm e.point.fields (P.oldOrder n + m) b.1.1 b.1.2 = LieSpace.val (y.1.2.2 m b)

end ComponentEvaluation

namespace IsSmallOld

variable {hρ : t.label.AreSmallOld P.toOperationParams ρ.treated}
  {hX : t.label.IsSmallOld P.toOperationParams X} {O : t.label.OldRegionFields G P X}
  {R : SignedPerm (Fin 4)} {W : ComponentPairSpace S.toCubeSystem G}

/-- Real fields on the support used by Core `def:component-cost`. We use the explicit
cutoffs, since the old field space need only be measurable. -/
def OnComponentSupport (y : hX.TreatedVariables hL 𝔫 O R) : Prop :=
  (∀ b, ‖LieSpace.val (y.1.1 b)‖ < P.δ' n) ∧
  (∀ (m : Fin P.depth) b, 𝔫.g (P.oldOrder n + m) * ‖LieSpace.val (y.1.2.1 m b)‖ <
    P.δ' (P.oldOrder n + m)) ∧ t.label.boxHalfFactorAt P X 𝔫 (O.data y.2) ≠ 0

omit [NeZero N] in
/-- The cutoffs hold almost everywhere for each orientation, Core `def:component-measure`. -/
theorem ae_onComponentSupport (hX : t.label.IsSmallOld P.toOperationParams X) (hL : 28 ≤ S.L)
    (𝔫 : StageNumbers S.toCubeSystem G) (t' : ℕ → ℝ≥0∞) (O : t.label.OldRegionFields G P X)
    (R : SignedPerm (Fin 4)) :
    ∀ᵐ y ∂hX.treatedMeasure hL 𝔫 t' O R, OnComponentSupport (t := t) y := by
  have ha : ∀ᵐ z ∂O.measure 𝔫, t.label.boxHalfFactorAt P X 𝔫 (O.data z) ≠ 0 := by
    apply (ae_withDensity_iff (O.measurable_boxHalfFactorAt_data 𝔫).ennreal_ofReal).2
    exact ae_of_all _ fun z hz he ↦ hz (by rw [he, ENNReal.ofReal_zero])
  filter_upwards [hX.ae_treatedMeasure hL 𝔫 t' O R,
    (Measure.quasiMeasurePreserving_snd (μ := hX.fluctVariableMeasure hL 𝔫 t' R)).ae ha]
    with y hy hz
  exact ⟨hy.1, hy.2, hz⟩

/-- The family of evaluations of `def:left-behind` on the real pairs, for all box
orientations and all variables of the integral. -/
abbrev RealReadings (hX : t.label.IsSmallOld P.toOperationParams X)
    (hρ : t.label.AreSmallOld P.toOperationParams ρ.treated) (hL : 28 ≤ S.L)
    (𝔫 : StageNumbers S.toCubeSystem G) (hLR : 27 < S.L * S.R n)
    (d : DensityConstants S.toCubeSystem G) (W : ComponentPairSpace S.toCubeSystem G)
    (O : t.label.OldRegionFields G P X) :=
  (t.label.realComponentPairs ρ hLR X d 𝔫 W) → (Σ R, hX.TreatedVariables hL 𝔫 O R) →
    ComponentEvaluation t hρ hL 𝔫

/-- The image defining the domain of the supremum in Core `def:component-cost`. -/
def realEvaluations (s : ℝ) (φ : ℕ → Site S.size → ℝ)
    (v : RealReadings (t := t) hX hρ hL 𝔫 hLR d W O) :
    Set (t.label.ComponentCostPoint P X 𝔫) :=
  {p | ∃ q R y, OnComponentSupport (t := t) (hX := hX) (hL := hL) (𝔫 := 𝔫)
      (O := O) (R := R) y ∧ (v q ⟨R, y⟩).ReadsAt q.1 y ∧
      p = (v q ⟨R, y⟩).costPoint hLR X s φ}

/-- The coordinate estimate in Core `lem:component-cost` follows from the star
cutoffs on the measured variables. -/
theorem norm_coord_le_of_mem_realEvaluations {s : ℝ} {φ : ℕ → Site S.size → ℝ}
    {v : RealReadings (t := t) hX hρ hL 𝔫 hLR d W O}
    (hg : ∀ i < n, 0 < 𝔫.g i) {p : t.label.ComponentCostPoint P X 𝔫}
    (hp : p ∈ realEvaluations s φ v) (m : ℕ) (hm : P.oldOrder n + m < n) (b) :
    ‖LieSpace.val (p.centre.coord m hm b)‖ ≤ P.δ' (P.oldOrder n + m) := by
  obtain ⟨q, R, y, hy, hr, rfl⟩ := hp
  have hm' : m < P.depth := by unfold OperationParams.oldOrder at hm; omega
  obtain ⟨b₀, hb₀, he⟩ := mem_map.1 ((Finset.ext_iff.1 (starBonds_stageCoordinateSets _ hm)
    _).1 b.2)
  simp only [ComponentEvaluation.costPoint, hr.centre]
  rw [hr.star ⟨m, hm'⟩ ⟨b₀, hb₀⟩ b he, map_smul, norm_smul, Real.norm_of_nonneg (hg _ hm).le]
  exact (hy.2.1 ⟨m, hm'⟩ ⟨b₀, hb₀⟩).le

/-- Every supplied real reading on the support belongs to the cost domain almost
everywhere, for each fixed real pair (Core `cor:component-integral`). -/
theorem ae_mem_realEvaluations (s : ℝ) (φ : ℕ → Site S.size → ℝ)
    (v : RealReadings (t := t) hX hρ hL 𝔫 hLR d W O) (q : t.label.realComponentPairs ρ hLR X d 𝔫 W)
    (t' : ℕ → ℝ≥0∞) (R : SignedPerm (Fin 4))
    (hv : ∀ᵐ y ∂hX.treatedMeasure hL 𝔫 t' O R, (v q ⟨R, y⟩).ReadsAt q.1 y) :
    ∀ᵐ y ∂hX.treatedMeasure hL 𝔫 t' O R,
      (v q ⟨R, y⟩).costPoint hLR X s φ ∈ realEvaluations s φ v := by
  filter_upwards [ae_onComponentSupport (t := t) hX hL 𝔫 t' O R, hv] with y hy hr
  exact ⟨q, R, y, hy, hr, rfl⟩

open Filter DensityTerm.ComponentForm ComponentCostPoint
open scoped NNReal Topology

/-- Both inequalities of Core `cor:component-integral` for the real readings of
`def:left-behind`. The attached indices and the domain are determined by the old
action and the family of readings. The label cost and the stage coordinate bounds
are consequences of the family estimates and the support tests. -/
theorem exists_eventually_realComponentIntegral_le {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {c₉ Cd : ℝ} {Mmin : ℕ}
    {ρmin : ℕ → ℝ} (hK : K.IsBoxDenominatorConstants hr hG eMc c₉ Cd Mmin ρmin)
    (hL : 1 < L) {M : ℕ} (hM : Mmin ≤ M) {M₀ γ₀ low E₀ B₀ c Cω Bβ : ℝ} (hM₀ : 0 < M₀)
    (hγ₀ : 0 < γ₀) (hlow : 0 ≤ low) (hE₀ : 0 ≤ E₀) (hB₀ : 0 ≤ B₀)
    (hc : 0 < c) (hω : 0 ≤ Cω) (hβ : 0 ≤ Bβ)
    (a₀ b₀ aStar : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : AdmissibleConstants,
      0 < a.p₀ ∨ a.p₀ = 0 ∧ ρmin M ≤ M₀ * a.A₀ → ∀ p : ℝ, 4 * a.r + 1 < p →
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → S.M = M →
    ∀ (hL₂₈ : 28 ≤ S.L) (d : DensityConstants S.toCubeSystem G)
      (he : d.minimiser.eM₁ ≤ S.mT + S.k) (𝔫 : StageNumbers S.toCubeSystem G),
      𝔫 = d.stageNumbers S.coupling →
    ∀ {n : ℕ} {b : CoreTerm S.toCubeSystem G n} {P : ROperationParams}
      {X : Finset (S.pi n b.label.ord_le).Idx} (hX : b.label.IsSmallOld P.toOperationParams X)
      (ρ : b.label.RChoice) (hLR : 27 < S.L * S.R n)
      (κ : ℕ × Finset (Site S.size) → ℝ) (_hx : X ∈ ρ.treated)
      (hρ : b.label.AreSmallOld P.toOperationParams ρ.treated),
      b.HasCountableBoundaryTerms → b.label.IsolatedRelics →
      𝔫.HasSystemNumbers n → P.M₀ = M₀ → P.aStar = aStar →
      P.depth = S.depth a ĝ n → (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
    ∀ (φ : ℕ → Site S.size → ℝ) (η ω : ℝ), b.label.Separated → b.label.AreCutoffs φ →
      b.label.HasOldRegionFactorBound P X d he S.coupling ω → 0 ≤ ω →
      ω ≤ Cω * P.depth ^ 2 * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r) →
      η ≤ 1 + 3 * ω + max (12 * Bβ * (2 * K.B₃ * P.aStar) ^ 2)
        (6 * Bβ * ((L : ℝ) ^ 2 * (2 * K.B₃ * P.aStar)) ^ 2) *
        (P.depth + 1) * b.label.wilsonCount P.toOperationParams X
          (b.label.labelSeqOn 𝔫.toBoundaryParams (b.label.bodyDomain X 0)).toDomSeq.sc →
    ∀ (O : b.label.OldRegionFields G P X) (Ĉ : O.Φ → ℝ)
      {u : CoreTerm S.toCubeSystem G (P.oldOrder n)} {f : u.ComponentForm}
      {Z : u.label.largeComponents} {e : O.Φ ≃ᵐ f.Φ Z},
      O.IsComponentProjection f Z e →
      b.label.ExtendsIn u.label ((S.pi n b.label.ord_le).unionSites X) →
      (S.pi _ u.label.ord_le).unionSites Z.1 ⊆
        u.label.Z (P.oldOrder n) ∩ (S.pi n b.label.ord_le).unionSites X →
      (∀ i, 1 ≤ i → i ≤ P.oldOrder n → ∀ x ∈ (S.pi _ u.label.ord_le).unionSites Z.1,
        u.action.cutoff i x = φ i x) →
    ∀ (T : f.OuterSplitting d Z) (𝔖 : DensitySpaces N S.toCubeSystem)
      (w : f.Φ Z → (u.haarBonds → G.carrier) → ℝ≥0),
      (∀ U, ∃ V, ∀ y, b.label.boxHalfFactorAt P X 𝔫 (O.data (U, y)) ≠ 0 →
        OuterSplitting.IsOuterValue (c := d) (Z := Z) f (T.equiv (e y)).1 V ∧
        ENNReal.ofReal (Real.exp (Ĉ y)) ≤ f.relicFactor 𝔖 Z (e y) * w (e y) V) →
    ∀ KZ B E : ℝ,
      ENNReal.ofReal (Real.exp (KZ + B + E)) * T.componentFactor 𝔖 he (2 * P.aStar) S.coupling w ≤
        ENNReal.ofReal (Real.exp (-(c / 4 * Real.log (ĝ (P.oldOrder n) ^ (-2 : ℤ)) ^ p))) →
    ∀ (t : ℕ → ℝ≥0∞) (W : ComponentPairSpace S.toCubeSystem G)
      (v : RealReadings (t := b) hX hρ hL₂₈ 𝔫 hLR d W O)
      (q : b.label.realComponentPairs ρ hLR X d 𝔫 W),
      (∀ z ∈ realEvaluations (c₉ * (S.M : ℝ)⁻¹ ^ 10) φ v,
        ComponentCostPoint.HasRealTermBounds b ρ z (b.attachedTerms P.toOperationParams X)
          low E₀ B₀) →
      (∀ z ∈ realEvaluations (c₉ * (S.M : ℝ)⁻¹ ^ 10) φ v,
        b.label.DenominatorHyp K hr hG eMc a γ S ĝ 𝔫 P X z.V) →
      (∀ R, ∀ᵐ y ∂hX.treatedMeasure hL₂₈ 𝔫 t O R, (v q ⟨R, y⟩).ReadsAt q.1 y ∧
        ∃ δ ε : ℝ, HasRealLumpedBounds
          ((v q ⟨R, y⟩).costPoint hLR X (c₉ * (S.M : ℝ)⁻¹ ^ 10) φ) ρ
          (b.attachedTerms P.toOperationParams X) KZ B E
          (componentNumber hG P ρ hLR X a₀ b₀ κ)
          (((v q ⟨R, y⟩).costPoint hLR X (c₉ * (S.M : ℝ)⁻¹ ^ 10) φ).stageCost hX hL₂₈)
          (((v q ⟨R, y⟩).costPoint hLR X (c₉ * (S.M : ℝ)⁻¹ ^ 10) φ).boxCost ρ
            (c₉ * (S.M : ℝ)⁻¹ ^ 10))
          (O.oldExponent 𝔫 φ Ĉ y.2 - Ĉ y.2.2) (Ĉ y.2.2) (γ₀ / 8 * outerNormSq y.1) η δ ε) →
      (∫⁻ y, ENNReal.ofReal (Real.exp
        (((v q y).costPoint hLR X (c₉ * (S.M : ℝ)⁻¹ ^ 10) φ).values.lumped ρ.treated X).re)
          ∂hX.treatedMeasureMean hL₂₈ 𝔫 t O) ≤
        ENNReal.ofReal (Real.exp (C * (Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) * P.depth) +
          η + ω - c / 4 * Real.log (ĝ (P.oldOrder n) ^ (-2 : ℤ)) ^ p)) ∧
      ENNReal.ofReal (Real.exp (C * (Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) * P.depth) +
          η + ω - c / 4 * Real.log (ĝ (P.oldOrder n) ^ (-2 : ℤ)) ^ p)) ≤
        ENNReal.ofReal (Real.exp (-(c / 8 * Real.log (ĝ n ^ (-2 : ℤ)) ^ p))) := by
  have hcst : 0 ≤ termCoefficient low E₀ B₀ * (5 * (104 * (L * M * (L : ℝ) ^ 2)) ^ 4) := by
    have := PolymerGrid.D7_pos
    unfold termCoefficient
    positivity
  obtain ⟨C, hC, H⟩ := exists_eventually_componentIntegral_le hK hL hM hM₀ hγ₀ hcst
    hc hω hβ a₀ b₀ aStar
  refine ⟨C, hC, fun a ha p hp ↦ ?_⟩
  filter_upwards [H a ha p hp, eventually_hasLabelCostBound (G := G) a hL M hlow hE₀ hB₀]
    with γ H Ht S ĝ h hg hSL hSM hL₂₈ d he 𝔫 hd n b P X hX ρ hLR κ hx hρ hcount hi h𝔫
      hP haStar hN hδ φ η ω hℓ hφ ho hω₀ hω' hη O Ĉ u f Z e he' hA hZ hcut T 𝔖 w hw
      KZ B E hT t W v q ht hv hy
  have hpos (i) (hi : i < n) : 0 < 𝔫.g i := by
    rw [h𝔫.g_eq _ hi.le]
    exact h.coupling_pos (hi.le.trans b.label.ord_le)
  refine H h hg hSL hSM hL₂₈ d he 𝔫 hd hX ρ hLR κ _ _ hx hρ hi h𝔫 hP haStar hN hδ
    (Ht h hg hSL hSM hcount hρ hx hN ht) hv
    (fun _ hz ↦ norm_coord_le_of_mem_realEvaluations hpos hz)
    φ η ω hℓ hφ ho hω₀ hω' hη O Ĉ he' hA hZ hcut T 𝔖 w hw KZ B E hT t
    (fun y ↦ (v q y).costPoint hLR X (c₉ * (S.M : ℝ)⁻¹ ^ 10) φ) ?_
  intro R
  filter_upwards [hy R, ae_mem_realEvaluations (c₉ * (S.M : ℝ)⁻¹ ^ 10) φ v q t R
    ((hy R).mono fun _ h ↦ h.1)] with y hy hz
  exact ⟨hz, hy.2⟩

end IsSmallOld
end Label

end CoreLean.WilsonLoop
