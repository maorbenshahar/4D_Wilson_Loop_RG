import CoreLean.WilsonLoop.Core.FluctuationJacobianMeasurability
import CoreLean.WilsonLoop.Core.TorusOldActionBound

/-!
# The objects of a step on the torus are Borel along Borel families

The fluctuation integral of the step `n → n + 1` on a torus (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:small-field-step`(iii), `eq:step-torus-identity`)
integrates the exponent `Σ_Y 𝐕(Y; A)` over the fluctuation `A`, at a field `W` of `T^{(n+1)}`; the
old action of the later steps integrates these integrals again, over fluctuations on which `W`
depends.  The exponent is meaningful only where the reference field `V^{(n)}` of `W` is a setting
of the coordinates and `g ‖A(b)‖ ≤ a₈` (`thm:fluctuation-coordinates`): there the coordinates `Ψ`
are continuous, and the exponent is Borel.  This file states this along Borel families
`a ↦ (W(a), A(a))` of any measurable space of parameters (`IsChartFamily`), so that it holds
jointly in the field and the fluctuation; the statements at a fixed field are the case of the
parameters `A` of the set `g ‖A(b)‖ ≤ t`.

## Main definitions

* `IsChartFamily`: a Borel family of fields `W(a)` and fluctuations `A(a)` at which the reference
  field is a setting of the coordinates and `g ‖A(a)(b)‖ ≤ a₈`.

## Main statements

* `continuousOn_glue_fluctCoord`: the field `Ψ(V, B̃) ∪ V` is continuous on the domain of the
  coordinates (`thm:fluctuation-coordinates`(iii)).
* `measurable_torusBackground`, `measurable_torusReference`: `U_p(W)` and `V^{(n)}` are Borel in
  `W` under `thm:minimiser`.
* `IsChartFamily.measurable_torusMovedField`, `IsChartFamily.measurable_torusJacobianRatio`,
  `IsChartFamily.measurable_torusRemainder`: the moved field `e^{iB'(gA)} V^{(n)}`, the Jacobian
  ratio and the remainder `𝐏^{(n)}` are Borel along a chart family.
* `measurable_domRestrict_torusRemainder`, `measurable_domRestrict_torusExponent`: at a fixed field,
  the remainder and the exponent are Borel on the set `g ‖A(b)‖ ≤ t`.

## References

* Core `thm:small-field-step`(iii), `eq:step-torus-identity`, `eq:fluctuation-weight`,
  `thm:fluctuation-coordinates`(iii), `thm:minimiser`.
-/

open MeasureTheory Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-- **A fluctuation `A` with `g ‖A(b)‖ ≤ a` at every bond has `‖g A‖_∞ ≤ a`**, the norm of the
form `lieForm` of `g A`, for `g, a ≥ 0`. -/
theorem norm_lieForm_smul_le_of_mem_fluctDomain {G : GaugeGroup N} {hG : G.LieInput} {m : ℕ}
    [NeZero m] {T : Finset (Fin 4 × Site m)} {g a : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a)
    {A : T → LieSpace hG} (hA : A ∈ fluctDomain hG g a) : ‖lieForm hG T (g • A)‖ ≤ a :=
  (norm_lieForm_le_iff ha).2 fun b ↦ norm_val_smul_le_of_mem_fluctDomain hg hA b

/-! ### The radius of the coordinates of the fluctuation -/

section Radius

variable (r : ℝ) (L : ℕ)

/-- **The radius `a₈` of the coordinates of the fluctuation** (Core,
`thm:fluctuation-coordinates`): `a₇/(2 + 4 L³ C_ul)`, the largest radius with
`(2 + 4 L³ C_ul) a₈ ≤ a₇`, the hypothesis on `a₈` of the coordinates
(`Core/FluctuationCoordinates.lean`), for the radius `a₇` (`unitFixedRadius`) and the constant
`C_ul` (`unitConst`) of `lem:unit-average-bond`. -/
noncomputable def fluctCoordRadius : ℝ :=
  unitFixedRadius r L / (2 + 4 * L ^ 3 * unitConst r L)

variable {r L}

theorem fluctCoordRadius_pos (hr : 0 < r) (hL : 0 < L) : 0 < fluctCoordRadius r L :=
  div_pos (unitFixedRadius_pos hr hL) (by have := unitConst_pos hr hL; positivity)

/-- `(2 + 4 L³ C_ul) a₈ ≤ a₇`, the hypothesis of `thm:fluctuation-coordinates`. -/
theorem mul_fluctCoordRadius_le (hr : 0 < r) (hL : 0 < L) :
    (2 + 4 * L ^ 3 * unitConst r L) * fluctCoordRadius r L ≤ unitFixedRadius r L :=
  (mul_div_cancel₀ _ (by have := unitConst_pos hr hL; positivity)).le

theorem fluctCoordRadius_le_unitFixedRadius (hr : 0 < r) (hL : 0 < L) :
    fluctCoordRadius r L ≤ unitFixedRadius r L :=
  (le_mul_of_one_le_left (fluctCoordRadius_pos hr hL).le
    (by have := unitConst_pos hr hL; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) L) 3,
      mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) L) 3) this.le])).trans
    (mul_fluctCoordRadius_le hr hL)

end Radius

/-- **The field `Ψ(V, B̃) ∪ V` is continuous on the domain of the coordinates** (Core,
`thm:fluctuation-coordinates`(iii)): the coordinates `Ψ` are continuous on `fluctChartDomain`
(`continuousOn_fluctCoord_prod`), and so is the gluing to the reference field. -/
theorem continuousOn_glue_fluctCoord [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {hG : G.LieInput} {r : ℝ} {L m : ℕ} [NeZero (L * m)] {S : CoordinateSets L m} {a₈ : ℝ}
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) :
    ContinuousOn (fun q : GField G (L * m) × (S.starBonds → LieSpace hG) ↦
      GField.glue S.fine (fluctCoord hG r L S q.1 q.2) q.1) (fluctChartDomain hG r S a₈) :=
  (GField.continuous_glue S.fine).comp_continuousOn
    ((continuousOn_fluctCoord_prod hr hL hm ha₈').prodMk continuousOn_fst)

section Torus

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  (hG : G.LieInput) (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R] (a₀v a₁v : ℝ)

/-! ### The minimiser and the reference field -/

/-- **The minimal configuration `U_p(W)` of the torus is a Borel function of the field `W`** where
the minimiser of the torus sequence of the order `p` is (`measurable_axialMinimiser_of_le`, under
`thm:minimiser`); at `p = 0` it is the field itself. -/
theorem measurable_torusBackground {p : ℕ} (hp : p ≤ S.k) (hRM : 2 * S.L ≤ R * S.L ^ e)
    {B₃ : ℝ} (H : MinimalOrbit hr (DomainSeq.torus S e he R p hp) Finset.univ hG a₀v a₁v B₃)
    (ha₁ : 0 ≤ a₁v) (ha₀ : 0 ≤ a₀v) (hc : a₀v ≤ regAvgSmallConst G r S.L) :
    Measurable (torusBackground hr hG S e he R a₀v a₁v p hp) := by
  have hV : Measurable (Data.ofLayer (G := G) (S := S) p) :=
    measurable_update (1 : (j : ℕ) → GField G (S.cellNum j)) (a := p)
  unfold torusBackground
  by_cases hp0 : p = 0
  · simp only [hp0, ↓reduceIte]
    exact Data.continuous_background.measurable.comp (hp0 ▸ hV)
  · simp only [hp0, ↓reduceIte]
    exact (Data.continuous_background.measurable.supportFieldExtend
      (measurable_axialMinimiser_of_le (𝔱 := TransportRule.mean S hr hG) hRM
        DomainSeq.containsLayerBlocks_univ DomainSeq.containsΩOneBonds_univ H ha₁ ha₀ hc)).comp hV

variable (n : ℕ) (hn : n + 1 ≤ S.k)

omit [NeZero N] [NeZero R] in
/-- **The reference field `V^{(n)}` is the average of the order `n` of `U_{n+1}(W)`** (Core,
`def:step-setting`(iii), `eq:evaluation-field`), read on the unit lattice of `T^{(n+1)}`. -/
theorem torusReference_eq_fieldAverage (W : GField G (S.cellNum (n + 1))) :
    torusReference hr hG S e he R a₀v a₁v n hn W =
      (fieldAverage S hr n (by omega) (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W)).cast
        (S.L_mul_cellNum_succ (by omega)).symm := by
  rw [torusReference, evaluationField,
    torusBackground_of_ne_zero hr hG S e he R a₀v a₁v hn n.succ_ne_zero]

omit [NeZero N] [NeZero R] in
/-- **The reference field `V^{(n)}` is Borel along a family of fields** whose minimal
configurations `U_{n+1}(W)` are Borel (`torusReference_eq_fieldAverage`). -/
theorem measurable_torusReference_comp {α : Type*} [MeasurableSpace α]
    {W : α → GField G (S.cellNum (n + 1))}
    (hU : Measurable fun x ↦ torusBackground hr hG S e he R a₀v a₁v (n + 1) hn (W x)) :
    Measurable fun x ↦ torusReference hr hG S e he R a₀v a₁v n hn (W x) := by
  simp_rw [torusReference_eq_fieldAverage]
  exact (GField.continuous_cast _).measurable.comp ((measurable_fieldAverage S hr n _).comp hU)

/-! ### Borel families of points of the chart -/

variable {hr hG S e he R a₀v a₁v n hn}

/-- **A Borel family of points of the chart of the step** (Core,
`thm:fluctuation-coordinates`): fields `W(a)` of `T^{(n+1)}` and fluctuations `A(a)` of the step,
indexed by a measurable space of parameters, such that the minimal configurations `U_{n+1}(W(a))`
and the fluctuations are Borel in the parameter, the reference field `V^{(n)}` of `W(a)` is a
setting of the coordinates and `‖g A(a)‖_∞ ≤ a₈`: the pairs `(V^{(n)}, g A)` lie in the domain
`fluctChartDomain` of the coordinates.  The objects of the step read `W` only through `U_{n+1}(W)`,
whence the measurability of `U_{n+1}(W(a))` rather than of `W(a)`. -/
structure IsChartFamily (hr : G.IsLogRadius r) (a₀v a₁v : ℝ) {α : Type*} [MeasurableSpace α]
    (g a₈ : ℝ)
    (W : α → GField G (S.cellNum (n + 1))) (A : α → TorusFluct hG S e he R n hn) : Prop where
  /-- The minimal configurations `U_{n+1}(W)` are Borel in the parameter. -/
  measurable_background : Measurable fun x ↦ torusBackground hr hG S e he R a₀v a₁v (n + 1) hn (W x)
  /-- The fluctuations are Borel in the parameter. -/
  measurable_fluct : Measurable A
  /-- The reference field is a setting of the coordinates. -/
  isCoordinateSetting : ∀ x, IsCoordinateSetting G r (torusStepSets S e he R n hn)
    (torusReference hr hG S e he R a₀v a₁v n hn (W x)).toConfig
    (torusReference hr hG S e he R a₀v a₁v n hn (W x)).toConfig
  /-- The scaled fluctuations lie in the ball of radius `a₈`. -/
  norm_le : ∀ x, ‖lieForm hG (torusStepSets S e he R n hn).starBonds (g • A x)‖ ≤ a₈

namespace IsChartFamily

variable {α : Type*} [MeasurableSpace α] {g a₈ : ℝ} {W : α → GField G (S.cellNum (n + 1))}
  {A : α → TorusFluct hG S e he R n hn}

omit [NeZero N] [NeZero R] in
/-- **A chart family of the fluctuations with `g ‖A(b)‖ ≤ t`**, for `0 ≤ t ≤ a₈` and `g ≥ 0`. -/
theorem of_mem_fluctDomain {t : ℝ} (ht : 0 ≤ t) (hta : t ≤ a₈) (hg : 0 ≤ g)
    (hU : Measurable fun x ↦ torusBackground hr hG S e he R a₀v a₁v (n + 1) hn (W x))
    (hAm : Measurable A)
    (hW : ∀ x, IsCoordinateSetting G r (torusStepSets S e he R n hn)
      (torusReference hr hG S e he R a₀v a₁v n hn (W x)).toConfig
      (torusReference hr hG S e he R a₀v a₁v n hn (W x)).toConfig)
    (hA : ∀ x, A x ∈ fluctDomain hG g t) :
    IsChartFamily hr a₀v a₁v g a₈ W A :=
  ⟨hU, hAm, hW, fun x ↦ (norm_lieForm_smul_le_of_mem_fluctDomain hg ht (hA x)).trans hta⟩

variable (h : IsChartFamily hr a₀v a₁v g a₈ W A)
include h

omit [NeZero N] [NeZero R] in
/-- The reference fields of a chart family are Borel in the parameter. -/
theorem measurable_reference :
    Measurable fun x ↦ torusReference hr hG S e he R a₀v a₁v n hn (W x) :=
  measurable_torusReference_comp hr hG S e he R a₀v a₁v n hn h.measurable_background

omit [NeZero N] [NeZero R] in
/-- The pairs `(V^{(n)}, g A)` of a chart family lie in the domain of the coordinates. -/
theorem mem_fluctChartDomain (x : α) :
    (torusReference hr hG S e he R a₀v a₁v n hn (W x), g • A x) ∈
      fluctChartDomain hG r (torusStepSets S e he R n hn) a₈ :=
  (h.isCoordinateSetting x).mk_mem_fluctChartDomain (h.norm_le x)

omit [NeZero R] in
/-- **The moved field `e^{iB'(gA)} V^{(n)}` is Borel along a chart family** (Core,
`thm:fluctuation-coordinates`(iii)): it is continuous on the domain of the coordinates
(`continuousOn_glue_fluctCoord`). -/
theorem measurable_torusMovedField
    (ha₈' : (2 + 4 * S.L ^ 3 * unitConst r S.L) * a₈ ≤ unitFixedRadius r S.L) :
    Measurable fun x ↦ torusMovedField hr hG S e he R a₀v a₁v n hn g (W x) (A x) :=
  (GField.continuous_cast _).measurable.comp
    ((continuousOn_glue_fluctCoord hr S.odd_L (Nat.le_of_succ_le (S.three_le_cellNum_succ hn))
      ha₈').domRestrict.measurable.comp ((h.measurable_reference.prodMk
        (h.measurable_fluct.const_smul g)).subtype_mk (h := h.mem_fluctChartDomain)))

omit [NeZero N] [NeZero R] in
/-- **The Jacobian ratio `𝒥(gA)/𝒥(0)` is Borel along a chart family** (Core, `eq:jacobian`): `𝒥`
is continuous on the domain of the coordinates (`continuousOn_fluctJacobian`), which contains the
pairs `(V^{(n)}, g A)` and `(V^{(n)}, 0)`. -/
theorem measurable_torusJacobianRatio (ha₈ : 0 ≤ a₈)
    (ha₈' : (2 + 4 * S.L ^ 3 * unitConst r S.L) * a₈ ≤ unitFixedRadius r S.L) :
    Measurable fun x ↦ torusJacobianRatio hr hG S e he R a₀v a₁v n hn g (W x) (A x) := by
  have hJ := (continuousOn_fluctJacobian (hG := hG) (S := torusStepSets S e he R n hn) hr S.odd_L
    (S.three_le_cellNum_succ hn) ha₈').domRestrict
  have h0 : ∀ x, (torusReference hr hG S e he R a₀v a₁v n hn (W x),
      (0 : TorusFluct hG S e he R n hn)) ∈ fluctChartDomain hG r (torusStepSets S e he R n hn) a₈ :=
    fun x ↦ (h.isCoordinateSetting x).mk_mem_fluctChartDomain (by simpa using ha₈)
  have hq := (hJ.measurable.comp ((h.measurable_reference.prodMk
    (h.measurable_fluct.const_smul g)).subtype_mk (h := h.mem_fluctChartDomain))).div
    (hJ.measurable.comp ((h.measurable_reference.prodMk measurable_const).subtype_mk (h := h0)))
  dsimp only [Function.comp_def, Set.domRestrict_apply] at hq
  unfold torusJacobianRatio
  exact hq

/-- **The remainder `𝐏^{(n)}` is Borel along a chart family** (Core, `eq:fluctuation-weight`,
`thm:fluctuation-coordinates`(iii)), where the minimal configuration `U_n` of the old sequence is a
Borel function of its data and the form `Γ` is Borel along the family: the moved field and the
Jacobian ratio are (`measurable_torusMovedField`, `measurable_torusJacobianRatio`), and the
actions and the gauge-fixing function are continuous. -/
theorem measurable_torusRemainder (ha₈ : 0 ≤ a₈)
    (ha₈' : (2 + 4 * S.L ^ 3 * unitConst r S.L) * a₈ ≤ unitFixedRadius r S.L)
    (hU : Measurable (torusBackground hr hG S e he R a₀v a₁v n (by omega)))
    (hΓ : Measurable fun x ↦ torusGaussForm hr hG S e he R a₀v a₁v n hn (W x) (A x)) :
    Measurable fun x ↦ torusRemainder hr hG S e he R a₀v a₁v n hn g (W x) (A x) := by
  have hmov := h.measurable_torusMovedField ha₈'
  have hre : Measurable fun V : GField G S.size ↦ (CoreLean.action V.toConfig).re :=
    Complex.measurable_re.comp
      (CoreLean.continuous_action.comp GField.continuous_toConfig).measurable
  have hfix : Measurable fun x ↦ torusGaugeFixing hr hG S e he R a₀v a₁v n hn g (W x) (A x) :=
    ((TransportRule.mean S hr hG).measurable_gaugeFixingFunction n hn Finset.univ).comp hmov
  exact ((measurable_const.mul (((hre.comp (hU.comp hmov)).sub
    (hre.comp h.measurable_background)).add hfix)).add
    (Real.measurable_log.comp (h.measurable_torusJacobianRatio ha₈ ha₈'))).add (hΓ.div_const 2)

end IsChartFamily

/-! ### At a fixed field -/

variable (hr hG S e he R a₀v a₁v n hn) {a₈ t g : ℝ}

omit [NeZero N] [NeZero R] in
/-- **`A ↦ (V^{(n)}, g A)` maps the set `g ‖A(b)‖ ≤ t` into the domain of the coordinates**
(`fluctChartDomain`, `thm:fluctuation-coordinates`), at a field `W` whose reference field `V^{(n)}`
is a setting of the coordinates, for `0 ≤ t ≤ a₈`. -/
theorem mapsTo_fluctChartDomain_torusReference (ht : 0 ≤ t) (hta : t ≤ a₈)
    (hg : 0 ≤ g) {W : GField G (S.cellNum (n + 1))}
    (hW : IsCoordinateSetting G r (torusStepSets S e he R n hn)
      (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig
      (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig) :
    Set.MapsTo (fun A : TorusFluct hG S e he R n hn ↦
        (torusReference hr hG S e he R a₀v a₁v n hn W, g • A)) (fluctDomain hG g t)
      (fluctChartDomain hG r (torusStepSets S e he R n hn) a₈) := fun _ hA ↦
  hW.mk_mem_fluctChartDomain ((norm_lieForm_smul_le_of_mem_fluctDomain hg ht hA).trans hta)

omit [NeZero R] in
/-- **The moved field `e^{iB'(gA)} V^{(n)}` is continuous in the fluctuation** on the set
`g ‖A(b)‖ ≤ t` (Core, `thm:fluctuation-coordinates`(iii)), at a field `W` whose reference field
`V^{(n)}` is a setting of the coordinates, for `0 ≤ t ≤ a₈`, `a₈` a radius of
`thm:fluctuation-coordinates` (`continuousOn_glue_fluctCoord`). -/
theorem continuousOn_torusMovedField (ht : 0 ≤ t) (hta : t ≤ a₈)
    (ha₈' : (2 + 4 * S.L ^ 3 * unitConst r S.L) * a₈ ≤ unitFixedRadius r S.L) (hg : 0 ≤ g)
    {W : GField G (S.cellNum (n + 1))}
    (hW : IsCoordinateSetting G r (torusStepSets S e he R n hn)
      (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig
      (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig) :
    ContinuousOn (torusMovedField hr hG S e he R a₀v a₁v n hn g W) (fluctDomain hG g t) := by
  -- the compositions are unfolded by `dsimp` before they meet the definition: the unifier would
  -- otherwise unfold `fluctCoord` first
  have hc := (GField.continuous_cast (S.L_mul_cellNum_succ (by omega))).comp_continuousOn
    ((continuousOn_glue_fluctCoord hr S.odd_L (Nat.le_of_succ_le (S.three_le_cellNum_succ hn))
      ha₈').comp (continuous_const.prodMk (continuous_const_smul g)).continuousOn
      (mapsTo_fluctChartDomain_torusReference hr hG S e he R a₀v a₁v n hn ht hta hg hW))
  dsimp only [Function.comp_def] at hc
  exact hc

/-- **The remainder is Borel on the set `g ‖A(b)‖ ≤ t`** (Core, `eq:fluctuation-weight`,
`thm:fluctuation-coordinates`(iii)), at a field `W` whose reference field `V^{(n)}` is a setting of
the coordinates, for `0 ≤ t ≤ a₈`, `a₈` a radius of `thm:fluctuation-coordinates`, when the
minimal configuration `U_n` of the old sequence is a Borel function of its data: the case of the
constant field of `IsChartFamily.measurable_torusRemainder`, `Γ` being continuous. -/
theorem measurable_domRestrict_torusRemainder (ht : 0 ≤ t) (hta : t ≤ a₈)
    (ha₈' : (2 + 4 * S.L ^ 3 * unitConst r S.L) * a₈ ≤ unitFixedRadius r S.L) (hg : 0 ≤ g)
    {W : GField G (S.cellNum (n + 1))}
    (hW : IsCoordinateSetting G r (torusStepSets S e he R n hn)
      (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig
      (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig)
    (hU : Measurable (torusBackground hr hG S e he R a₀v a₁v n (by omega))) :
    Measurable ((fluctDomain hG g t).domRestrict
      (torusRemainder hr hG S e he R a₀v a₁v n hn g W)) :=
  (IsChartFamily.of_mem_fluctDomain (W := fun _ : fluctDomain hG g t ↦ W) ht hta hg
    measurable_const measurable_subtype_coe (fun _ ↦ hW) fun A ↦ A.2).measurable_torusRemainder
    (ht.trans hta) ha₈' hU
    ((QuadraticMap.continuous_of_finiteDimensional _).measurable.comp measurable_subtype_coe)

/-- **The exponent is Borel on the set `g ‖A(b)‖ ≤ t`** where the remainder and the old action at
the moved minimiser `U_n(A)` are: `Σ_Y 𝐕(Y; A) = 𝐏^{(n)}(g; A) + E(U_n(A)) - E(U_{n+1})`, the last
term a constant. -/
theorem measurable_domRestrict_torusExponent {s : Set (TorusFluct hG S e he R n hn)}
    {E : GField G S.size → ℝ} {W : GField G (S.cellNum (n + 1))}
    (hP : Measurable (s.domRestrict (torusRemainder hr hG S e he R a₀v a₁v n hn g W)))
    (hE : Measurable (s.domRestrict fun A ↦ E (torusBackground hr hG S e he R a₀v a₁v n
      (by omega) (torusMovedField hr hG S e he R a₀v a₁v n hn g W A)))) :
    Measurable (s.domRestrict (torusExponent hr hG S e he R a₀v a₁v n hn g E W)) :=
  (hP.add hE).sub_const _

end Torus

end CoreLean.WilsonLoop
