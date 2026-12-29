module

public import CoreLean.WilsonLoop.Core.ComponentEvaluation
public import CoreLean.WilsonLoop.Core.ChainFieldsNonempty
public import CoreLean.WilsonLoop.Core.PairMoveFamilies

/-!
# Reading the measured variables of a component — Core `def:component-measure`

`ComponentEvaluation.atVariables` inserts a real pair and the fields of one treated
component into an evaluation with given action, families and remaining data.
The box and stage variables have different bond indices. The outer field is stored
at the next scale, at the record of the bond on the fine lattice.

`readsAt_atVariables` verifies every identification of `def:left-behind` used by
`ReadsAt` before imposing the cutoffs. The last theorem applies the support result
of `def:component-measure` to the resulting family of readings.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace CoreLean.WilsonLoop.Label

open GaugeGroup

variable {N n : ℕ} {S : ParameterSystem} {G : GaugeGroup N} [CompactSpace G.carrier]
  [NeZero N] {t : CoreTerm S.toCubeSystem G n} {P : ROperationParams}
  {ρ : t.label.RChoice} {X : Finset (S.pi n t.label.ord_le).Idx}
  {hρ : t.label.AreSmallOld P.toOperationParams ρ.treated} {hL : 28 ≤ S.L}
  {𝔫 : StageNumbers S.toCubeSystem G} {hLR : 27 < S.L * S.R n}
  {d : DensityConstants S.toCubeSystem G} {W : ComponentPairSpace S.toCubeSystem G}
  {hX : t.label.IsSmallOld P.toOperationParams X} {O : t.label.OldRegionFields G P X}
  {R : SignedPerm (Fin 4)} {q : PairOn N (t.label.bodyDomain X 3)}

/-- Both alternatives in Core `prop:lumped-real` give real pairs on the enlarged body. -/
theorem isReal_of_mem_realComponentPairs
    (hq : q ∈ t.label.realComponentPairs ρ hLR X d 𝔫 W) : q.IsReal G := by
  rcases hq with ⟨u, -, x, -, -, rfl⟩ | ⟨_, hy, _, _, _, _, _, _, _, -, hr, rfl⟩
  · exact PairOn.isReal_ofCurrent 𝔫.cubeTest.hG (Complex.ofReal_im _)
      (u.isGField_backgroundConfig x)
  exact hr.restrict hy

namespace ComponentEvaluation

variable (e : ComponentEvaluation t hρ hL 𝔫) (y : hX.TreatedVariables hL 𝔫 O R)

/-- The box form in `def:component-measure`, extended by zero. -/
def measuredBox (i : ℕ) (b : Fin 4 × Site (S.cellNum i)) :
    Matrix (Fin N) (Fin N) ℂ := by
  classical
  exact if hi : i < S.k + 1 then
    if hb : (⟨⟨i, hi⟩, b⟩ : Σ j : Fin (S.k + 1), Fin 4 × Site (S.cellNum j)) ∈
        hX.boxVariableBonds hL R then LieSpace.val (y.1.1 ⟨_, hb⟩) else 0
    else 0

/-- Embed the stars at their stage and multiply by the coupling. -/
def measuredStars : t.label.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG :=
  fun m hm b ↦
    if h : m < P.depth then
      Function.extend (fun c : t.label.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm ↦
        S.unitBond _ (hm.trans_le t.label.ord_le) c.1)
        (fun c ↦ 𝔫.g (P.oldOrder n + m) • y.1.2.1 ⟨m, h⟩ c) 0 b.1
    else 0

/-- Insert the outer bonds at the next scale of the fine lattice. -/
def measuredOuter : ScaleForms N S.size :=
  Function.extend (fun m : Fin P.depth ↦ P.oldOrder n + m + 1)
    (fun m μ x ↦ Function.extend
      (fun b : t.label.componentOuterBonds X (P.oldOrder n + m)
          (hX.isActive.oldOrder_add_lt m.2) ↦
        S.fineBond _ ((hX.isActive.oldOrder_add_lt m.2).trans_le t.label.ord_le).le b.1)
      (fun b ↦ LieSpace.val (y.1.2.2 m b))
      (fun b ↦ e.point.fields (P.oldOrder n + m + 1) b.1 b.2) (μ, x))
    e.point.fields

/-- Insert the fields of `def:component-measure` for one orientation and the pair
of `prop:lumped-real`. The pair uses the identity and zero extensions and its
trivial frame. The box is zero off the measured bonds. Other components retain
their data, and the outer form retains its unmeasured entries. -/
def atVariables (hq : q.IsReal G) : ComponentEvaluation t hρ hL 𝔫 := { e with
  U := fun μ x ↦ ⟨q.toConfig μ x, hq.isGField_toConfig μ x⟩
  R := Function.update e.R X R
  centre := { e.centre with
    label := Function.update e.centre.label X
      { e.centre.label X with coord := measuredStars (t := t) y } }
  point := { e.point with
    frame := PairFrame.ofPair q.toConfig q.toForm
    fields := e.measuredOuter y
    old := Function.update e.point.old X (O.data y.2)
    box := Function.update e.point.box X (measuredBox (t := t) y)
    coord := Function.update e.point.coord X (measuredStars (t := t) y) } }

omit [CompactSpace G.carrier] in
/-- Core `def:component-measure`: the measured entries agree pointwise, including
the factor `g_j` on each star and the scale shift for the outer field. -/
theorem readsAt_atVariables (hq : q.IsReal G) : (e.atVariables y hq).ReadsAt q y where
  pair := by
    simp only [atVariables, PairFrame.pairConfig_ofPair, PairFrame.pairEntry_ofPair]
    exact PairOn.ext (funext fun b ↦ q.toConfig_of_mem b.2) (funext q.toForm_apply)
  config b := q.toConfig_of_mem b.2
  orientation := Function.update_self _ _ _
  old := Function.update_self _ _ _
  centre := by simp [atVariables]
  box b := by
    simp only [atVariables, Function.update_self, measuredBox, dite_eq_left b.1.1.2,
      dite_eq_left b.2]
  star m b b' he := by
    simp only [atVariables, Function.update_self, measuredStars, dite_eq_left m.2]
    rw [← he]
    exact Function.Injective.extend_apply
      ((S.unitBond _ _).injective.comp Subtype.val_injective) _ _ b
  outer m b := by
    have hinj : Function.Injective (fun m : Fin P.depth ↦ P.oldOrder n + m + 1) :=
      fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (Nat.add_right_cancel h))
    have hj := ((hX.isActive.oldOrder_add_lt m.2).trans_le t.label.ord_le).le
    rw [Scales.latticeForm_fineBond hj]
    simp only [atVariables, measuredOuter, hinj.extend_apply]
    exact Function.Injective.extend_apply
      ((S.fineBond_injective _ hj).comp Subtype.val_injective) _ _ b

/-- Read each real pair and each fibre of the integral, using `e` for the data
which are not variables of `def:component-measure`. -/
def readings : IsSmallOld.RealReadings (t := t) hX hρ hL 𝔫 hLR d W O :=
  fun q p ↦ e.atVariables p.2 (isReal_of_mem_realComponentPairs (t := t) q.2)

/-- Each reading agrees with the fields on all the bonds specified in
`def:component-measure`, even outside the cutoffs. -/
theorem readsAt_readings (q : t.label.realComponentPairs ρ hLR X d 𝔫 W) :
    (e.readings q ⟨R, y⟩).ReadsAt q.1 y :=
  e.readsAt_atVariables y (isReal_of_mem_realComponentPairs (t := t) q.2)

/-- The readings from the fields in `def:component-measure` are in the domain of
`def:component-cost` almost everywhere in every orientation. -/
theorem ae_mem_realEvaluations_readings (s : ℝ) (φ : ℕ → Site S.size → ℝ)
    (q : t.label.realComponentPairs ρ hLR X d 𝔫 W) (t' : ℕ → ℝ≥0∞) (R : SignedPerm (Fin 4)) :
    ∀ᵐ y ∂hX.treatedMeasure hL 𝔫 t' O R,
      (e.readings q ⟨R, y⟩).costPoint hLR X s φ ∈ IsSmallOld.realEvaluations s φ
        (e.readings (hX := hX) (O := O) (hLR := hLR) (d := d) (W := W)) :=
  IsSmallOld.ae_mem_realEvaluations s φ _ q t' R (ae_of_all _ fun y ↦ e.readsAt_readings y q)

end ComponentEvaluation
end CoreLean.WilsonLoop.Label
