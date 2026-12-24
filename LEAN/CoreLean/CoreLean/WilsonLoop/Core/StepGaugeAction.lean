import CoreLean.WilsonLoop.Core.ComponentGaugeAction
import CoreLean.WilsonLoop.Core.StepComponentForm
import CoreLean.WilsonLoop.Core.StepDataLocality
import CoreLean.WilsonLoop.Core.StepTermGauge

/-!
# A step keeps the action of the gauge transformations — `lem:step-term`

If the gauge transformations of the label of a term act on the product structure of the term
(`DensityTerm.ComponentForm.GaugeAction`), then those of the new label act on that of the new term
of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-term`,
`def:step-operation`).  The fields of a component `X` of `Z_{n+1}` are the fields `φ_Y` of the
components `Y ⊆ X` of `Z_n`, on which `w` acts as on the old term, the values of `V^{out}_n` at the
bonds which meet `X`, which `w` transforms as a gauge field, and those of the outer variable
`A'^{out}`, on which it acts by `Ad_w`.

The new action keeps the two properties of which the induction along a run consists:

* the state of the new term transforms with its fields (`StateCovariant`), if that of the old one
  does and reads the fields of the components only (`StateLocal`);
* the integrand of the new term is invariant, if that of the old one is.

## Main definitions

* `CoreTerm.stepVarAct`: the action on one variable of the new term.
* `CoreTerm.stepTermGaugeAction`, `CoreTerm.newStepTermGaugeAction`: the action on the component
  form of the new term.

## Main statements

* `CoreTerm.fieldAct_stepTermGaugeAction`: the map of the fields `(φ, V^{out}_n, W, A'^{out})`
  (`CoreTerm.stepTermGauge`).
* `CoreTerm.stateCovariant_stepTermGaugeAction`: the state of the new term.
* `CoreTerm.isInvariant_stepTermIntegrand`, `CoreTerm.isInvariant_integrand_newStepTerm`: the
  integrand of the new term.

## Implementation notes

* **Not in the Core**, which reads the invariance of a term off the closed formula of its
  integrand.
* The data of the old term at the transformed fields are the transformed data on the bonds `𝖣` of
  the label only, so the invariance of the integrand needs that it reads them there only
  (`StepIdentitySetting.stepTermIntegrand_withData_congr`).

## References

* Core `def:density`(iv), `def:step-operation`, `lem:step-term`, `thm:step-identity`,
  `lem:average`(iii).
-/

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup HistoryTests

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

/-! ### The action on the fields of a fibre -/

namespace DensityTerm.ComponentForm.GaugeAction

variable [CompactSpace G.carrier]

section DensityTerm

variable {t : DensityTerm C G n} {f : t.ComponentForm} (a : f.GaugeAction)

/-- **The action on the fields of all the components.** -/
abbrev actFields (w : t.label.gaugeGroup G) (φ : f.Fields) : f.Fields := fun X ↦ a.act X w (φ X)

/-- The map of the fields of the term at a fibre point. -/
theorem fieldAct_fibrePoint (w : t.label.gaugeGroup G) (φ : f.Fields)
    (Vj : t.haarBonds → G.carrier) :
    a.fieldAct w (f.fibrePoint φ Vj) =
      f.fibrePoint (a.actFields w φ) (C.gaugeAt n t.label.ord_le w.1 • Vj) := by
  rw [fieldAct, split_fibrePoint]
  rfl

/-- The field `V_n` off the Haar distributed bonds transforms by the induced transformation. -/
theorem rest_actFields (w : t.label.gaugeGroup G) (φ : f.Fields) :
    f.rest (a.actFields w φ) ∈
      GField.extensions t.haarBonds (C.gaugeAt n t.label.ord_le w.1 • f.rest φ) :=
  a.rest_act w φ

end DensityTerm

variable {t : CoreTerm C G n} {f : t.ComponentForm} {a : f.GaugeAction}

/-- **The reduced integrand of the fibres is invariant** if that of the term is. -/
theorem IsInvariant.fibreReducedIntegrand_actFields [NeZero N] (h : a.IsInvariant t.integrand)
    (c : DensityConstants C G) (w : t.label.gaugeGroup G) (φ : f.Fields)
    (F : GField G (C.cellNum n)) :
    f.fibreReducedIntegrand c (a.actFields w φ) (C.gaugeAt n t.label.ord_le w.1 • F) =
      f.fibreReducedIntegrand c φ F := by
  have hred : a.IsInvariant (t.reducedIntegrand c) :=
    h.comp₂ (a.isInvariant_comp_toBlock fun u V ↦ c.historyTests.labelTest_gauge t.label V u)
      fun z s ↦ z / (s : ℂ)
  have key := hred w (f.fibrePoint φ (GField.restrict t.haarBonds F))
  rwa [fieldAct_fibrePoint, ← GField.restrict_smul] at key

namespace StateCovariant

variable (h : a.StateCovariant) (hf : f.StateLocal) (w : t.label.gaugeGroup G) (φ : f.Fields)
include h hf

/-- **The data of the fibres transform on `𝖣` below the scale `n`** (at the scale `n` they are the
block field). -/
theorem eqOn_fibreData :
    Set.EqOn (f.fibreData (a.actFields w φ)).toBond ((f.fibreData φ).gauge w.1).toBond
      (t.label.termDataBonds ∩ {b | b.1 < n}) := by
  rintro ⟨j, b⟩ ⟨hb, hj⟩
  have h1 := h.data_fieldAct w (f.fibrePoint φ 1) hb
  rw [a.fieldAct_fibrePoint, hf.data_fibrePoint] at h1
  simp only [Data.toBond_apply, Function.update_of_ne (Nat.ne_of_lt hj)] at h1
  exact h1

/-- The outer variables of the fibres transform by the adjoint action. -/
theorem outerVariables_fibrePoint :
    t.outerVariables (f.fibrePoint (a.actFields w φ) 1) =
      C.adLatticeForms (fun y ↦ (w.1 y : (Matrix (Fin N) (Fin N) ℂ)ˣ))
        (t.outerVariables (f.fibrePoint φ 1)) := by
  rw [← h.outerVariables_fieldAct, a.fieldAct_fibrePoint, CoreTerm.outerVariables_eq_latticeForm,
    CoreTerm.outerVariables_eq_latticeForm, hf.fluct_fibrePoint _ 1 _]

/-- The pending variables of the fibres do not move. -/
theorem pending_fibrePoint :
    t.pending (f.fibrePoint (a.actFields w φ) 1) = t.pending (f.fibrePoint φ 1) := by
  rw [← h.pending_fieldAct w (f.fibrePoint φ 1), a.fieldAct_fibrePoint,
    hf.pending_fibrePoint _ 1 _]

end StateCovariant

end DensityTerm.ComponentForm.GaugeAction

/-- The adjoint action of `G` on `𝔤` is continuous, jointly.  Its home is next to
`LieSpace.adHom`; it is here because of the downstream count of that file. -/
theorem _root_.CoreLean.GaugeGroup.LieSpace.continuous_adIsometry (hG : G.LieInput) :
    Continuous fun p : G.carrier × LieSpace hG ↦ LieSpace.adIsometry hG p.1.2 p.2 := by
  have hv : Topology.IsInducing (LieSpace.val (hG := hG)) :=
    (LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.2 LieSpace.val_injective)).isInducing
  have hc : Continuous fun w : G.carrier ↦ (w.1 : Matrix (Fin N) (Fin N) ℂ) :=
    Units.continuous_val.comp continuous_subtype_val
  exact hv.continuous_iff.2 (((hc.comp continuous_fst).mul
    (LieSpace.continuous_val.comp continuous_snd)).mul (hc.comp continuous_fst.inv))

/-- **The action of a gauge transformation on the value of a gauge field at a bond `b`**, by the
values at its ends: `v ↦ u(b₋) v u(b₊)⁻¹` (`GaugeTransform.smul_bonds_apply`). -/
def GaugeTransform.bondPerm {K : Type*} [Group K] {m : ℕ} (b : Fin 4 × Site m) :
    GaugeTransform K m →* Equiv.Perm K where
  toFun u := (Equiv.mulLeft (u b.2)).trans (Equiv.mulRight (u (b.2 + unit _ b.1))⁻¹)
  map_one' := Equiv.ext fun v ↦ by
    change (1 : K) * v * (1 : K)⁻¹ = v
    simp
  map_mul' u u' := Equiv.ext fun v ↦ by
    change u _ * u' _ * v * (u _ * u' _)⁻¹ = u _ * (u' _ * v * (u' _)⁻¹) * (u _)⁻¹
    group

theorem GaugeTransform.bondPerm_apply {K : Type*} [Group K] {m : ℕ} (b : Fin 4 × Site m)
    (u : GaugeTransform K m) (v : K) :
    bondPerm b u v = u b.2 * v * (u (b.2 + unit _ b.1))⁻¹ :=
  rfl

/-- A transformation which is `1` at the ends of a bond fixes the values there. -/
theorem GaugeTransform.bondPerm_of_eq_one {K : Type*} [Group K] {m : ℕ} {b : Fin 4 × Site m}
    {u : GaugeTransform K m} (h : u b.2 = 1) (h' : u (b.2 + unit _ b.1) = 1) (v : K) :
    bondPerm b u v = v := by
  rw [bondPerm_apply, h, h', one_mul, inv_one, mul_one]

theorem GaugeTransform.measurable_bondPerm {α : Type*} [MeasurableSpace α] {m : ℕ}
    {u : α → GaugeTransform G.carrier m} (hu : Measurable u) (b : Fin 4 × Site m) :
    Measurable fun p : α × G.carrier ↦ bondPerm b (u p.1) p.2 := by
  have h (x : Site m) : Measurable fun p : α × G.carrier ↦ u p.1 x :=
    (measurable_pi_apply x).comp (hu.comp measurable_fst)
  exact ((h b.2).mul measurable_snd).mul (h (b.2 + unit _ b.1)).inv

/-- The action at a bond preserves the Haar measure. -/
theorem GaugeTransform.measurePreserving_bondPerm [CompactSpace G.carrier] {m : ℕ}
    (b : Fin 4 × Site m) (u : GaugeTransform G.carrier m) :
    MeasurePreserving (bondPerm b u) (haar G) (haar G) :=
  (measurePreserving_mul_right (haar G) (u (b.2 + unit _ b.1))⁻¹).comp
    (measurePreserving_mul_left (haar G) (u b.2))

/-- **The adjoint action of `G` on `𝔤`** as a group of permutations (`LieSpace.adHom`). -/
def _root_.CoreLean.GaugeGroup.LieSpace.adPerm (hG : G.LieInput) :
    G.carrier →* Equiv.Perm (LieSpace hG) where
  toFun w := (LieSpace.adIsometry hG w.2).toEquiv
  map_one' := Equiv.ext fun X ↦ congrArg (· X) LieSpace.adIsometry_one
  map_mul' w w' := Equiv.ext fun X ↦ congrArg (· X) (LieSpace.adIsometry_mul w.2 w'.2)

theorem _root_.CoreLean.GaugeGroup.LieSpace.measurable_adPerm (hG : G.LieInput) :
    Measurable fun p : G.carrier × LieSpace hG ↦ LieSpace.adPerm hG p.1 p.2 :=
  (LieSpace.continuous_adIsometry hG).measurable

theorem _root_.Measurable.adPerm {α : Type*} [MeasurableSpace α] {u : α → G.carrier}
    (hu : Measurable u) (hG : G.LieInput) :
    Measurable fun p : α × LieSpace hG ↦ LieSpace.adPerm hG (u p.1) p.2 :=
  Measurable.comp (g := fun p : G.carrier × LieSpace hG ↦ LieSpace.adPerm hG p.1 p.2)
    (f := fun p : α × LieSpace hG ↦ (u p.1, p.2)) (LieSpace.measurable_adPerm hG)
      ((hu.comp measurable_fst).prodMk measurable_snd)

/-- The transport of the values on `B` to `B' = B` commutes with the gauge transformations. -/
theorem GField.piCongrLeft_equivOfEq_smul {m : ℕ} {B B' : Finset (Fin 4 × Site m)} (h : B = B')
    (u : GaugeTransform G.carrier m) (v : B → G.carrier) :
    MeasurableEquiv.piCongrLeft (fun _ ↦ G.carrier) (Finset.equivOfEq h) (u • v) =
      u • MeasurableEquiv.piCongrLeft (fun _ ↦ G.carrier) (Finset.equivOfEq h) v := by
  subst h
  rfl

namespace CoreTerm

open DensityTerm.ComponentForm

variable [CompactSpace G.carrier] [NeZero N] (t : CoreTerm C G n) (c : DensityConstants C G)
  (f : t.ComponentForm) {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
  {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx}

/-! ### The action on the variables of the new term -/

/-- The group of the label of a step in that of the old label. -/
abbrev stepGroupInclusion : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G →*
    t.label.gaugeGroup G :=
  Subgroup.inclusion (Label.gaugeGroup_step_le (.ofCascade Ω R Λ) T.hLR)

variable {f} (a : f.GaugeAction)

/-- **The action on a variable of the new term** (see the module docstring): that of the old term on
the fields of a component of `Z_n`, `v ↦ w(b₋) v w(b₊)⁻¹` on the value of `V^{out}_n` at a bond `b`
of `T^{(n)}`, and `Ad_{w(b₋)}` on that of `A'^{out}`. -/
def stepVarAct : ∀ i, (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G →*
    Equiv.Perm (t.StepVar c f Ω R Λ i)
  | .inl Y => (a.act Y).comp (t.stepGroupInclusion c T)
  | .inr (.inl b) => (GaugeTransform.bondPerm (K := G.carrier) b.1).comp
      { toFun w := C.gaugeAt n hk.le w.1
        map_one' := rfl
        map_mul' _ _ := rfl }
  | .inr (.inr b) => (LieSpace.adPerm c.historyTests.cubeTest.hG).comp
      { toFun w := C.unitGaugeAt n hk w.1 b.1.2
        map_one' := rfl
        map_mul' _ _ := rfl }

/-- The action on a variable is Borel, jointly in the transformation and the variable. -/
theorem measurable_stepVarAct (i : t.StepVarIndex Ω R Λ) :
    Measurable fun p : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G ×
      t.StepVar c f Ω R Λ i ↦ t.stepVarAct c T a i p.1 p.2 := by
  have h : Measurable (t.stepGroupInclusion c T (Ω := Ω) (R := R) (Λ := Λ)) :=
    measurable_inclusion (Label.gaugeGroup_step_le (.ofCascade Ω R Λ) T.hLR)
  have hw : Measurable fun w : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G ↦
      C.gaugeAt n hk.le w.1 :=
    GaugeTransform.measurable_ofFun.comp
      (.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_subtype_coe)
  rcases i with Y | b | b
  · exact (a.measurable_act Y).comp ((h.comp measurable_fst).prodMk measurable_snd)
  · exact GaugeTransform.measurable_bondPerm hw b.1
  · obtain ⟨x, hx⟩ : ∃ x, ∀ w : Site C.size → G.carrier, C.unitGaugeAt n hk w b.1.2 = w x :=
      ⟨_, fun _ ↦ rfl⟩
    have hb : Measurable fun w : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G ↦
        C.unitGaugeAt n hk w.1 b.1.2 := by
      simp only [hx]
      exact (measurable_pi_apply x).comp measurable_subtype_coe
    exact hb.adPerm c.historyTests.cubeTest.hG

/-- The action on a variable preserves its measure: `τ_Y`, the Haar measure or the Lebesgue
measure. -/
theorem measurePreserving_stepVarAct (w : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G)
    (i : t.StepVarIndex Ω R Λ) :
    MeasurePreserving (t.stepVarAct c T a i w) (t.stepVarMeasure c f Ω R Λ i)
      (t.stepVarMeasure c f Ω R Λ i) := by
  rcases i with Y | b | b
  · exact a.measurePreserving_act Y _
  · exact GaugeTransform.measurePreserving_bondPerm b.1 (C.gaugeAt n hk.le w.1)
  · exact (LieSpace.adIsometry c.historyTests.cubeTest.hG
      (C.unitGaugeAt n hk w.1 b.1.2).2).measurePreserving

/-- A transformation which is `id` within `a_{n+1}` of a component `X` of `Z_{n+1}` fixes the
variables which belong to `X`. -/
theorem stepVarAct_of_eq_one {w : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G}
    {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : X ∈ (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents)
    (hw : ∀ x ∈ siteNbhd ((C.pi (n + 1) hk).unionSites X) (C.L ^ (n + 1)), w.1 x = 1)
    {i : t.StepVarIndex Ω R Λ} (hi : t.stepVarComponent c T Ω R Λ i = X)
    (v : t.StepVar c f Ω R Λ i) : t.stepVarAct c T a i w v = v := by
  have hL : C.L ^ n ≤ C.L ^ (n + 1) := Nat.pow_le_pow_right C.L_pos n.le_succ
  have key {b : Fin 4 × Site (C.cellNum n)}
      (hb : b ∈ C.bondsMeeting n hk.le ((C.pi (n + 1) hk).unionSites X)) {y}
      (hy : y ∈ bondEnds b) : C.gaugeAt n hk.le w.1 y = 1 :=
    hw _ (siteNbhd_mono Subset.rfl hL (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting hb hy))
  rcases i with Y | b | b
  · exact a.act_of_eq_one Y _ (fun x hx ↦ hw x (siteNbhd_mono
      ((t.stepVarComponent_inl_eq_iff c T Ω R Λ hX).1 hi) hL hx)) v
  · have hb := (t.stepVarComponent_inr_inl_eq_iff c T Ω R Λ hX).1 hi
    exact GaugeTransform.bondPerm_of_eq_one (key hb (Sym2.mem_mk_left ..))
      (key hb (Sym2.mem_mk_right ..)) v
  · have hb := (t.stepVarComponent_inr_inr_eq_iff c T Ω R Λ hX).1 hi
    have h1 : C.unitGaugeAt n hk w.1 b.1.2 = 1 := key hb (Sym2.mem_mk_left ..)
    exact congrArg (· v) ((congrArg (LieSpace.adPerm c.historyTests.cubeTest.hG) h1).trans
      (map_one _))

/-! ### The action on the component form of the new term -/

/-- **The map of the fields `(φ, V^{out}_n, W, A'^{out})` of the new term** by a gauge
transformation of the new label: the action on `φ`, the transformations of `V^{out}_n` and `W` as
gauge fields, and `Ad_w` on `A'^{out}`. -/
def stepTermGauge (w : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G)
    (y : t.stepTermField c f T Ω R Λ) : t.stepTermField c f T Ω R Λ :=
  (a.actFields (t.stepGroupInclusion c T w) (stepTermFibre y),
    C.gaugeAt n hk.le w.1 • stepTermVout y, C.gaugeAt (n + 1) hk w.1 • stepTermW y,
    (C.unitGaugeAt n hk w.1).lieAd _ _ (stepTermAout y))

/-- The field `V^{out}_n ∪ rest φ` transforms by the induced transformation, up to its values on
`𝖻(Ω_{n+1})`, which the new term does not read. -/
theorem stepTermOutField_stepTermGauge
    (w : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G) (y : t.stepTermField c f T Ω R Λ) :
    stepTermOutField (t.stepTermGauge c T a w y) ∈ GField.extensions (C.stepBonds hk Ω)
      (C.gaugeAt n hk.le w.1 • stepTermOutField y) := by
  rw [← GField.glue_smul_smul]
  have h : f.rest (a.actFields (t.stepGroupInclusion c T w) (stepTermFibre y)) ∈
      GField.extensions t.label.haarBonds (C.gaugeAt n hk.le w.1 • f.rest (stepTermFibre y)) :=
    a.rest_actFields (t.stepGroupInclusion c T w) (stepTermFibre y)
  exact Label.glue_stepOutBonds_mem_extensions h

section Form

variable (hΛ : (Label.StepChoice.ofCascade Ω R Λ).newΛ ⊆ Λ)

/-- The map `stepTermGauge` acts on the field `W` on the Haar distributed bonds of the new label
as on a gauge field, and on the fields of the components of `Z_{n+1}` variable by variable. -/
theorem stepTermSplit_stepTermGauge
    (w : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G) (y : t.stepTermField c f T Ω R Λ) :
    t.stepTermSplit c f T hΛ (t.stepTermGauge c T a w y) =
      (C.gaugeAt (n + 1) hk w.1 • (t.stepTermSplit c f T hΛ y).1,
        fun X i ↦ t.stepVarAct c T a i.1 w ((t.stepTermSplit c f T hΛ y).2 X i)) := by
  refine Prod.ext (GField.piCongrLeft_equivOfEq_smul _ _ _) (funext₂ ?_)
  rintro X ⟨Y | b | b, hi⟩ <;> rfl

/-- The block field of the new term off the Haar distributed bonds transforms by the induced
transformation. -/
theorem stepTermRest_stepVarAct (w : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G)
    (φ : ∀ X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents,
      ∀ i : {i // t.stepVarComponent c T Ω R Λ i = X}, t.StepVar c f Ω R Λ i)
    {b : Fin 4 × Site (C.cellNum (n + 1))}
    (hb : b ∉ (t.label.step (.ofCascade Ω R Λ) T.hLR).haarBonds) :
    t.stepTermRest c f T hΛ (fun X i ↦ t.stepVarAct c T a i.1 w (φ X i)) b.1 b.2 =
      (C.gaugeAt (n + 1) hk w.1 • t.stepTermRest c f T hΛ φ) b.1 b.2 := by
  obtain ⟨y, rfl⟩ : ∃ y, (t.stepTermSplit c f T hΛ y).2 = φ :=
    ⟨(t.stepTermSplit c f T hΛ).symm (1, φ), by rw [MeasurableEquiv.apply_symm_apply]⟩
  have hy := congrArg (fun p ↦ t.stepTermRest c f T hΛ p.2)
    (t.stepTermSplit_stepTermGauge c T a hΛ w y)
  refine (congrFun (congrFun hy b.1) b.2).symm.trans ?_
  rw [stepTermRest_stepTermSplit, stepTermRest_stepTermSplit, ← stepAverage_gaugeAt_smul]
  exact c.historyTests.stepAverage_apply_congr_of_notMem_coarse
    (t.stepTermOutField_stepTermGauge c T a w y)
    fun hb' ↦ hb ((Label.haarBonds_step (.ofCascade Ω R Λ) T.hLR).ge hb')

variable (F : t.stepTermField c f T Ω R Λ → ℂ) (hF : Measurable F)

/-- **The action of the gauge transformations of the new label on the component form of the new term
of a step** (Core, `lem:step-term`, `def:step-operation`), for any integrand, made from an action on
the form of the old term. -/
def stepTermGaugeAction : (t.stepTermComponentForm c f T hΛ F hF).GaugeAction where
  act _ :=
    { toFun w := Equiv.piCongrRight fun i ↦ t.stepVarAct c T a i.1 w
      map_one' := Equiv.ext fun φ ↦ funext fun i ↦
        congrArg (· (φ i)) (map_one (t.stepVarAct c T a i.1))
      map_mul' w w' := Equiv.ext fun φ ↦ funext fun i ↦
        congrArg (· (φ i)) (map_mul (t.stepVarAct c T a i.1) w w') }
  measurable_act _ := measurable_pi_iff.2 fun i ↦ (t.measurable_stepVarAct c T a i.1).comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  measurePreserving_act _ w := measurePreserving_pi _ _ fun i ↦
    t.measurePreserving_stepVarAct c T a w i.1
  act_of_eq_one X _ hw φ := funext fun i ↦ t.stepVarAct_of_eq_one c T a X.2 hw i.2 (φ i)
  rest_act w φ _ hb := t.stepTermRest_stepVarAct c T a hΛ w φ hb

/-- **The map of the fields of the new term by the new action** is `stepTermGauge`. -/
theorem fieldAct_stepTermGaugeAction
    (w : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G) (y : t.stepTermField c f T Ω R Λ) :
    (t.stepTermGaugeAction c T a hΛ F hF).fieldAct w y = t.stepTermGauge c T a w y :=
  (t.stepTermSplit c f T hΛ).injective <|
    ((t.stepTermGaugeAction c T a hΛ F hF).split_fieldAct w y).trans
      (t.stepTermSplit_stepTermGauge c T a hΛ w y).symm

variable {a}

/-- **The state of the new term transforms with its fields** (`StateCovariant`), if that of the old
term does and reads the fields of the components only. -/
theorem stateCovariant_stepTermGaugeAction (h : a.StateCovariant) (hf : f.StateLocal) :
    (t.stepTermGaugeAction c T a hΛ F hF).StateCovariant where
  data_fieldAct w y := by
    refine Eq.subst (motive := fun z : t.stepTermField c f T Ω R Λ ↦
      Set.EqOn (t.stepTermData c f T Ω R Λ z).toBond
        ((t.stepTermData c f T Ω R Λ y).gauge w.1).toBond
        ((t.label.step (.ofCascade Ω R Λ) T.hLR).toDomainSeq.dataBonds (n + 1)))
      (t.fieldAct_stepTermGaugeAction c T a hΛ F hF w y).symm ?_
    rw [Label.toDomainSeq_step, stepTermData.eq_1 (y := y), ← stepNewData_gauge]
    exact c.historyTests.eqOn_stepNewData (h.eqOn_fibreData hf (t.stepGroupInclusion c T w) _)
      (t.stepTermOutField_stepTermGauge c T a w y)
  outerVariables_fieldAct w y :=
    (congrArg (t.stepTermOfIntegrand c f T Ω R Λ F hF).outerVariables
      (t.fieldAct_stepTermGaugeAction c T a hΛ F hF w y)).trans
        (h.outerVariables_fibrePoint hf (t.stepGroupInclusion c T w) (stepTermFibre y))
  pending_fieldAct w y :=
    (congrArg (t.stepTermOfIntegrand c f T Ω R Λ F hF).pending
      (t.fieldAct_stepTermGaugeAction c T a hΛ F hF w y)).trans
        (h.pending_fibrePoint hf (t.stepGroupInclusion c T w) (stepTermFibre y))

variable (hT : T.HasReferenceFamilies) (t' : ℝ≥0∞)

/-- **The integrand of the new term of a step is invariant** under the action of the gauge
transformations of the new label (Core, `lem:step-term` and its proof), if that of the old term is
and its state transforms with the fields, for a separated label and supports which contain the
boundary hull. -/
theorem isInvariant_stepTermIntegrand (hℓ : t.label.Separated) (hΩ : T.ContainsBoundaryHull Ω)
    (hi : a.IsInvariant t.integrand) (h : a.StateCovariant) (hf : f.StateLocal) :
    (t.stepTermGaugeAction c T a hΛ F hF).IsInvariant
      (t.stepTermIntegrand c f T hT Ω R t' Λ) := fun w y ↦ by
  refine (congrArg (t.stepTermIntegrand c f T hT Ω R t' Λ)
    (t.fieldAct_stepTermGaugeAction c T a hΛ F hF w y)).trans ?_
  let T₀ := T.componentFibre hT f y.1
  have hw : w.1 ∈ t.label.stepGaugeGroup hk G :=
    Label.gaugeGroup_step (.ofCascade Ω R Λ) T.hLR ▸ w.2
  let φ' := a.actFields (t.stepGroupInclusion c T w) y.1
  have hV : Set.EqOn (f.fibreData φ').toBond (T₀.V.gauge w.1).toBond
      (t.label.termDataBonds ∩ {b | b.1 < n}) :=
    h.eqOn_fibreData hf (t.stepGroupInclusion c T w) y.1
  have hF' : f.rest φ' ∈ GField.extensions t.label.haarBonds (C.gaugeAt n hk.le w.1 • T₀.F) :=
    a.rest_actFields (t.stepGroupInclusion c T w) y.1
  have e₁ := (T₀.gauge (hT _ _)).stepTermIntegrand_withData_congr (hT _ _)
    (W := C.gaugeAt (n + 1) hk w.1 • y.2.2.1) (Vout := C.gaugeAt n hk.le w.1 • y.2.1)
    hV hF' R t' Λ (f.fibreReducedIntegrand c φ')
    ((C.unitGaugeAt n hk w.1).lieAd _ _ y.2.2.2)
  have e₂ := T₀.stepTermIntegrand_gauge hℓ hw (hT _ _) hΩ R t' Λ (W := y.2.2.1)
    (Vout := y.2.1)
    (hi.fibreReducedIntegrand_actFields c (t.stepGroupInclusion c T w) y.1)
    y.2.2.2
  exact e₁.trans e₂

end Form

/-! ### The new term of a step -/

section NewStepTerm

variable (hΛ : (Label.StepChoice.ofCascade Ω R Λ).newΛ ⊆ Λ) (hT : T.HasReferenceFamilies)
  (t' : ℝ≥0∞)

/-- **The action on the component form of the new term** `newStepTerm`. -/
def newStepTermGaugeAction : (t.newStepTermComponentForm c f T hΛ hT t').GaugeAction :=
  t.stepTermGaugeAction c T a hΛ _ _

variable {a}

/-- The state of the new term `newStepTerm` transforms with its fields. -/
theorem stateCovariant_newStepTermGaugeAction (h : a.StateCovariant) (hf : f.StateLocal) :
    (t.newStepTermGaugeAction c T a hΛ hT t').StateCovariant :=
  t.stateCovariant_stepTermGaugeAction c T hΛ _ _ h hf

/-- The integrand of the new term `newStepTerm` is invariant (`isInvariant_stepTermIntegrand`). -/
theorem isInvariant_integrand_newStepTerm (hℓ : t.label.Separated)
    (hΩ : T.ContainsBoundaryHull Ω) (hi : a.IsInvariant t.integrand) (h : a.StateCovariant)
    (hf : f.StateLocal) : (t.newStepTermGaugeAction c T a hΛ hT t').IsInvariant
      (t.newStepTerm c f T hT Ω R t' Λ).integrand := fun w y ↦ by
  classical
  rw [integrand_newStepTerm, integrand_newStepTerm]
  exact if_congr Iff.rfl (t.isInvariant_stepTermIntegrand c T hΛ _ _ hT t' hℓ hΩ hi h hf w y) rfl

end NewStepTerm

end CoreTerm

end WilsonLoop

end CoreLean
