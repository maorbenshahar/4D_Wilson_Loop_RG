module

public import CoreLean.WilsonLoop.Core.ComplexAxialMinimiser
public import CoreLean.WilsonLoop.Core.ComplexConstraintField
public import CoreLean.WilsonLoop.Core.CriticalBall
public import CoreLean.WilsonLoop.Core.PairData
public import CoreLean.WilsonLoop.Core.ParameterFieldDecay
public import CoreLean.WilsonLoop.Core.ParameterFieldOnCubesAtOne
public import CoreLean.WilsonLoop.Core.SupportBackgroundReblock
public import CoreLean.WilsonLoop.Core.SupportInnerDomain

/-!
# The background field on a support is the critical solution on the torus

The identities of the chain of the Core have the background fields `𝓗(𝔟)` of the supports as their
arguments, and the fields with parameters are formed on the torus.  If the data are moved only on
the bonds of the layers in the support, the two agree (Core, the remark after `def:chain-fields`,
`lem:nested-dirichlet`).  For real data this follows from uniqueness: the background field on the
support is a critical field in the Landau gauge on the torus too, and there is only one with its
averages (`thm:critical`(ii)).

## Main statements

* `LandauCriticalFieldOn.of_rows_eq_zero`: a Landau critical field on a domain, for rows which
  vanish off this domain, is one on every larger domain.
* `LandauCriticalField.eq_retainedCriticalSolution`: a small Landau critical field on the torus is
  the function of `thm:critical` at its constraint.
* `DomainSeq.IsSupportBackgroundBase.cast_complexAxialForm_eq_retainedCriticalSolution`: the
  background field on a support is the critical solution on the torus, for any smaller block size of
  the latter.
* `DomainSeq.paramCubeField_one_eq_complexAxialForm`: the field with parameters at the parameters
  one is the background field on the support.
* `DomainSeq.IsCriticalAtOnes`: the conditions at the parameters one, and
  `DomainSeq.IsCriticalAtOnes.paramCubeField_eq_complexAxialForm`: the same under these conditions,
  for data which differ from those of the base on one layer only.

## Implementation notes

* The Core compares the operators of the two domains (`lem:nested-dirichlet`), which also gives the
  case of complex data (`Core/NestedDirichletSolutions.lean`).  Here the data are real, as they are
  at the new background, and no fixed point has to be compared.
* The projections `R` of the two domains are equal by upstream's `retained_nested_scalar_remainder`,
  from the pair data on both.
* The uniqueness on the torus is `CriticalBall.IsUniqueOn`, the second clause of upstream's
  `RetainedCriticalConfigurationsConclusion`; `exists_uniqueCriticalBall` gives such balls.
* A critical ball asks that the base is regular and critical on the whole torus.  A continuation of
  a minimal configuration on a support is critical there, but its regularity off the support is a
  property of the continuation.

## References

* Core `lem:nested-dirichlet`, `thm:critical`(ii), `def:chain-fields`, `lem:term-pieces`(i).
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal PairConcrete
  BlockFormDirichlet BlockFormDirichlet.LayerBump SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}
  {W Ω : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
  {A : Form1 N (SequenceAverages.N0 S)} {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {B : LBond S → Matrix (Fin N) (Fin N) ℂ}

/-- **A Landau critical field on a domain is one on every larger domain**, if its rows vanish off
the smaller one (Core `lem:nested-dirichlet`, `thm:critical`(ii)): then the prescribed values on the
bonds between the two domains are zero. -/
theorem LandauCriticalFieldOn.of_rows_eq_zero {J : Form1 N (SequenceAverages.N0 S)}
    (h : LandauCriticalFieldOn S hG Ω V₀ U B A) (hΩ : S.IsWide Ω) (hΩW : Ω ⊆ W) (hm : 2 ≤ S.mM)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hP : RetainedNestedDirichletPairData hG Ω U J)
    (hP' : RetainedNestedDirichletPairData hG W U J) (hBl : ∀ c, B c ∈ G.lie)
    (hB : ‖B‖ < Real.log 2) (h₀ : ∀ c ∉ retainedLayerBonds S Ω, B c = 0) :
    LandauCriticalFieldOn S hG W V₀ U B A := by
  have hE : retainedSupportExteriorForm (S.ef ⁻¹' W) Ω hΩ B = 0 := by
    funext i x
    by_cases hx : x ∈ bondsOf (S.ef ⁻¹' W) i ∧ x ∉ bondsOf (S.ef ⁻¹' Ω) i
    · refine (dite_eq_left hx).trans ?_
      rw [h₀ _ fun hc ↦ hx.2 ?_, smul_zero]
      · rfl
      · have := (mem_retainedLayerBonds_iff_of_scale_eq_zero (by rfl)).1 hc
        rwa [show initialFine S (supportZeroBond S i x _) = x from crd_zero_emb S x] at this
    · exact dite_eq_right hx
  have hD : retainedSupportExteriorData (S.ef ⁻¹' W) Ω B = 0 := by
    funext c
    rw [retainedSupportExteriorData]
    split_ifs with hc
    exacts [h₀ c hc.2, rfl]
  have key := landauCriticalFieldOn_add_exterior_iff (V₀ := V₀) (H := A) hΩ hΩW hm hRM
    (retained_nested_scalar_remainder hG hΩW hΩ U J hP hP')
    (retained_support_exterior_in_landau hG _ Ω hΩ U J B hP) hBl hB
  rw [hE, hD, add_zero, sub_zero] at key
  exact key.2 h

/-- **A small Landau critical field on the torus is the solution of a critical ball** at its
constraint, where the solution is unique (Core `thm:critical`(ii)). -/
theorem LandauCriticalField.eq_retainedCriticalSolution {a₀ a a₅ : ℝ}
    (h : LandauCriticalField S hG V₀ U B A) {T : WilsonLoop.CriticalBall S hG U a₀ a}
    (hT : T.IsUniqueOn a₅) (hA : landauFieldNorm U (fun _ ↦ 1) A ≤ a₅) :
    A = retainedCriticalSolution T.d fun c ↦ retainedBackgroundConstraint V₀ B c.val :=
  (hT A h.mem_lie h.inLandauGauge hA h.criticalField).trans
    (congrArg _ (landauCriticalFieldOn_univ_iff.2 h).constraint_eq)

end CoreLean.RetainedVariational

namespace CoreLean.WilsonLoop.DomainSeq

open RetainedVariational SequenceIndex PairConcrete RetainedGauge WalkLocal BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput} {W : Finset (Site S.size)}
  {a₀v ρ B₆ : ℝ} {V₀ : Data G S} {U₀ : GField G S.size}
  {V : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The background field on a support is the critical solution on the torus** (Core
`lem:nested-dirichlet`(iv) for real data, with `thm:critical`(ii)).  Let `(V₀, U₀)` be a base of the
background field on `W`, let `V` be data in `G` near `V₀` which are equal to `V₀` on the bonds of
the layers off `W`, and let the pair data hold on `W` and on the torus.  Let `T` be a critical ball
at `U₀` for the sequence with a block size `L^{e'}`, `e' ≤ e`, with uniqueness on the ball of radius
`a₅ ≥ B₆ρ`.  Then `𝓗(𝔟)` on `W` is the critical solution on the torus at `𝔟 = 𝖻(V, V₀)`. -/
theorem IsSupportBackgroundBase.cast_complexAxialForm_eq_retainedCriticalSolution {e' : ℕ}
    {he' : e' ≤ e} {J : Form1 N (SequenceAverages.N0 D.toSeqDom)} {a₀ a a₅ : ℝ}
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆) (hW : D.toSeqDom.IsWide (S.toTorus W))
    (he₂ : 2 ≤ e) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hP : RetainedNestedDirichletPairData (S := D.toSeqDom) hG (S.toTorus W)
      (U₀.toConfig.cast D.size_eq_N0) J)
    (hP' : RetainedNestedDirichletPairData (S := D.toSeqDom) hG univ
      (U₀.toConfig.cast D.size_eq_N0) J)
    (hB : WilsonLoop.layerRows V (V₀.toLayer D) ∈ rowPolydisc G (LBond D.toSeqDom) ρ)
    (hρ : ρ < Real.log 2) (hB₆ : 0 ≤ B₆)
    (hV : ∀ c, ‖((V c * (V₀.toLayer D c)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1)
    (h₀ : ∀ c ∉ retainedLayerBonds D.toSeqDom (S.toTorus W), V c = V₀.toLayer D c)
    {T : CriticalBall (D.reblock e' he').toSeqDom hG (U₀.toConfig.cast D.size_eq_N0) a₀ a}
    (hT : T.IsUniqueOn a₅) (ha : B₆ * ρ ≤ a₅) :
    Form1.cast D.size_eq_N0 (D.complexAxialForm hG W V₀ U₀ ρ B₆ V) =
      retainedCriticalSolution T.d fun c ↦
        principalConstraintField (D.reblock e' he').toSeqDom V (V₀.toLayer D) c.val := by
  have hC : RetainedBaseCells D.toSeqDom e' := retained_base_cells he'
  have hφ := h.isLandauFamilyOn_supportBackgroundField
  set B := WilsonLoop.layerRows V (V₀.toLayer D) with hBdef
  set A := D.supportBackgroundField hG W V₀ U₀ ρ B₆ B with hA
  have hBρ := hB.2
  have hmoved : retainedBackgroundMovedData (V₀.toLayer D) B = V :=
    funext fun c ↦ expU_I_smul_layerRows_mul (hV c)
  have hcrit : LandauCriticalFieldOn D.toSeqDom hG univ (V₀.toLayer D)
      (U₀.toConfig.cast D.size_eq_N0) B A :=
    (hφ.3 B hB).of_rows_eq_zero hW (subset_univ _) he₂ hRM hP hP' hB.1 (hBρ.trans_lt hρ)
      fun c hc ↦ by simp [hBdef, WilsonLoop.layerRows, h₀ c hc]
  have hcrit' := (landauCriticalFieldOn_retainedBaseReblock_iff he' hC).2 hcrit
  have hnorm : landauFieldNorm (S := (D.reblock e' he').toSeqDom) (U₀.toConfig.cast D.size_eq_N0)
      (fun _ ↦ 1) A ≤ a₅ :=
    (landauFieldNorm_le_backgroundFieldNorm _ _).trans <| ((hφ.2 B
      (rowPolydisc_subset_rowPolydiscC hB)).backgroundFieldNorm_le.trans
        (mul_le_mul_of_nonneg_left hBρ hB₆)).trans ha
  rw [cast_complexAxialForm]
  refine ((landauCriticalFieldOn_univ_iff.1 hcrit').eq_retainedCriticalSolution hT hnorm).trans ?_
  exact congrArg (fun v ↦ retainedCriticalSolution T.d fun c ↦
    principalConstraintField (D.reblock e' he').toSeqDom v (V₀.toLayer D) c.val) hmoved

/-- **The field with parameters at the parameters one is the background field on the support**
(Core, the proof of `lem:term-pieces`(i), with `lem:nested-dirichlet` and
`prop:parameter-field`(i)), at real data: let the frame be the base `U₀` with its current and the
trivial transformation, let the families of the sequence with the block size of the walks expand the
three operators there, and let the data `V` move the base data `V₀` on the bonds of the support only
(`IsSupportBackgroundBase.cast_complexAxialForm_eq_retainedCriticalSolution`).  Then the field
`𝓗°((1, …, 1); 𝖻(V, V₀))`, formed on the torus about any centre, is `𝓗(𝖻(V, V₀))` on `W`. -/
theorem paramCubeField_one_eq_complexAxialForm {C : CubeSystem} {e : ℕ} {he : e ≤ C.mT} {n : ℕ}
    {D : DomainSeq C.toScales e he R} {W : Finset (Site C.size)} {V₀ : Data G C.toScales}
    {U₀ : GField G C.size} {V : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ} {e' : ℕ}
    {he' : e' ≤ e} {J : Form1 N (SequenceAverages.N0 D.toSeqDom)} {a₀ a a₅ κ : ℝ} {hn : n ≤ C.k}
    {E : ParameterFamilies (D.reblock e' he').toSeqDom hG C.eM n κ} {F : PairFrame N C.size}
    {A₀ B : Finset (C.pi n hn).Idx}
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆) (hW : D.toSeqDom.IsWide (C.toTorus W))
    (he₂ : 2 ≤ e) (hRM : 2 * C.L ≤ R * C.L ^ e)
    (hP : RetainedNestedDirichletPairData (S := D.toSeqDom) hG (C.toTorus W)
      (U₀.toConfig.cast D.size_eq_N0) J)
    (hP' : RetainedNestedDirichletPairData (S := D.toSeqDom) hG univ
      (U₀.toConfig.cast D.size_eq_N0) J)
    (hB : WilsonLoop.layerRows V (V₀.toLayer D) ∈ rowPolydisc G (LBond D.toSeqDom) ρ)
    (hρ : ρ < Real.log 2) (hB₆ : 0 ≤ B₆)
    (hV : ∀ c, ‖((V c * (V₀.toLayer D c)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1)
    (h₀ : ∀ c ∉ retainedLayerBonds D.toSeqDom (C.toTorus W), V c = V₀.toLayer D c)
    (hU : F.config = U₀.toConfig) (hk : F.gauge = 1)
    {T : CriticalBall (D.reblock e' he').toSeqDom hG (F.toQuad (D.reblock e' he')).U a₀ a}
    (hT : T.IsUniqueOn a₅) (ha : B₆ * ρ ≤ a₅) (hκ : 0 < κ)
    (hF : (D.reblock e' he').IsCubeFieldDefined E A₀ 1 F B)
    (hE : E.ExpandsAt (F.toQuad (D.reblock e' he')))
    (hJ : (F.toQuad (D.reblock e' he')).J =
      current (aC (D.reblock e' he').toSeqDom) hG (F.toQuad (D.reblock e' he')).U) (hc : 0 < E.c₁₂)
    (hmem : ∀ c, principalConstraintField (D.reblock e' he').toSeqDom V (V₀.toLayer D) c ∈ G.lieC)
    (h𝔟 : (D.reblock e' he').IsSmallCubeData E A₀ 1 F 1
      (principalConstraintField (D.reblock e' he').toSeqDom V (V₀.toLayer D)))
    (ha' : nearbyCriticalLayerNorm (D.reblock e' he').toSeqDom
      (principalConstraintField (D.reblock e' he').toSeqDom V (V₀.toLayer D)) ≤ a) :
    (D.reblock e' he').paramCubeField E A₀ 1 F
        (principalConstraintField (D.reblock e' he').toSeqDom V (V₀.toLayer D)) =
      D.complexAxialForm hG W V₀ U₀ ρ B₆ V := by
  obtain ⟨_, K, ψ, p, _⟩ := F
  subst hU hk
  have hrow (𝔟 : LBond (D.reblock e' he').toSeqDom → Matrix (Fin N) (Fin N) ℂ) :
      ParameterFamilies.gaugeRow
        (PairFrame.toGauge (D.reblock e' he') ⟨U₀.toConfig, K, ψ, p, 1⟩)⁻¹ 𝔟 = 𝔟 :=
    funext fun c ↦ by simp [ParameterFamilies.gaugeRow, Ad, PairFrame.toGauge]
  rw [paramCubeField_one hκ hF hE hJ hc T (by rwa [hrow]) h𝔟 (by rwa [hrow]), hrow]
  have key := h.cast_complexAxialForm_eq_retainedCriticalSolution hW he₂ hRM hP hP' hB hρ hB₆ hV h₀
    hT ha
  refine Eq.trans ?_ ((congrArg (Form1.cast D.size_eq_N0.symm) key.symm).trans (by
    rw [Form1.cast_cast, Form1.cast_rfl]))
  refine congrArg (Form1.cast D.size_eq_N0.symm) ?_
  funext μ x
  simp only [AdF1, Ad, PairFrame.toGauge, Pi.one_apply, Units.val_one, inv_one, one_mul, mul_one]
  rfl

/-- **The conditions at the parameters one** under which the field with parameters of a frame with
the transformation `1` is the critical solution on the torus, for constraint fields of norm at most
`r` in the units (Core `prop:parameter-field`(i), `thm:critical`): the field is defined, the
families expand the three operators at the pair `(U, J(U))` of the frame, the data are small, and
there is a critical ball at `U` with uniqueness on the ball of radius `a₅`.

By `exists_uniqueCriticalBall` the last condition holds if `U` is regular and critical on the
torus. -/
structure IsCriticalAtOnes {C : CubeSystem} {e : ℕ} {he : e ≤ C.mT} {n : ℕ}
    (D : DomainSeq C.toScales e he R) {κ : ℝ} {hn : n ≤ C.k}
    (E : ParameterFamilies D.toSeqDom hG C.eM n κ) (A₀ B : Finset (C.pi n hn).Idx)
    (F : PairFrame N C.size) (a₅ r : ℝ) : Prop where
  /-- The rate is positive. -/
  κ_pos : 0 < κ
  /-- The transformation of the frame is `1`. -/
  gauge_eq : F.gauge = 1
  /-- The field is defined at the parameters one. -/
  isDefined : D.IsCubeFieldDefined E A₀ 1 F B
  /-- The families expand the three operators at the quadruple of the frame. -/
  expandsAt : E.ExpandsAt (F.toQuad D)
  /-- The second entry is the current. -/
  entry_eq : (F.toQuad D).J = current (aC D.toSeqDom) hG (F.toQuad D).U
  /-- The radius of the data is positive. -/
  c₁₂_pos : 0 < E.c₁₂
  /-- The data are small. -/
  small : Real.exp (112 * κ) * r ≤ E.c₁₂
  /-- There is a critical ball with uniqueness, whose radius is at least `r`. -/
  exists_ball : ∃ a₀ a : ℝ, r ≤ a ∧
    ∃ T : CriticalBall D.toSeqDom hG (F.toQuad D).U a₀ a, T.IsUniqueOn a₅

/-- **The field with parameters at the parameters one is the background field on the support**
(`paramCubeField_one_eq_complexAxialForm`), for data which differ from those of the base on one
layer only: then both factors of the constraint field are `1` (Core `eq:constraint-field`), and the
conditions on it follow from the bound of the rows of the data. -/
theorem IsCriticalAtOnes.paramCubeField_eq_complexAxialForm {C : CubeSystem} {e : ℕ}
    {he : e ≤ C.mT} {n : ℕ} {D : DomainSeq C.toScales e he R} {W : Finset (Site C.size)}
    {V₀ : Data G C.toScales} {U₀ : GField G C.size}
    {V : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ} {e' : ℕ} {he' : e' ≤ e}
    {J : Form1 N (SequenceAverages.N0 D.toSeqDom)} {a₅ κ : ℝ} {hn : n ≤ C.k}
    {E : ParameterFamilies (D.reblock e' he').toSeqDom hG C.eM n κ} {F : PairFrame N C.size}
    {A₀ B : Finset (C.pi n hn).Idx} (H : (D.reblock e' he').IsCriticalAtOnes E A₀ B F a₅ ρ)
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆) (hW : D.toSeqDom.IsWide (C.toTorus W))
    (he₂ : 2 ≤ e) (hRM : 2 * C.L ≤ R * C.L ^ e)
    (hP : RetainedNestedDirichletPairData (S := D.toSeqDom) hG (C.toTorus W)
      (U₀.toConfig.cast D.size_eq_N0) J)
    (hP' : RetainedNestedDirichletPairData (S := D.toSeqDom) hG univ
      (U₀.toConfig.cast D.size_eq_N0) J)
    (hB : WilsonLoop.layerRows V (V₀.toLayer D) ∈ rowPolydisc G (LBond D.toSeqDom) ρ)
    (hρ : ρ < Real.log 2) (hB₆ : 0 ≤ B₆)
    (hV : ∀ c, ‖((V c * (V₀.toLayer D c)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1)
    (h₀ : ∀ c ∉ retainedLayerBonds D.toSeqDom (C.toTorus W), V c = V₀.toLayer D c)
    (h₁ : ∀ c b, criticalRegularConstraintUses (D.reblock e' he').toSeqDom c b → b ≠ c →
      V b = V₀.toLayer D b)
    (hU : F.config = U₀.toConfig) (ha : B₆ * ρ ≤ a₅) :
    (D.reblock e' he').paramCubeField E A₀ 1 F
        (principalConstraintField (D.reblock e' he').toSeqDom V (V₀.toLayer D)) =
      D.complexAxialForm hG W V₀ U₀ ρ B₆ V := by
  obtain ⟨a₀, a, hρa, T, hT⟩ := H.exists_ball
  have hrow (c : LBond (D.reblock e' he').toSeqDom) :
      principalConstraintField (D.reblock e' he').toSeqDom V (V₀.toLayer D) c =
        (c.ac : ℂ)⁻¹ • WilsonLoop.layerRows V (V₀.toLayer D) c :=
    principalConstraintField_eq_smul_layerRows (S := (D.reblock e' he').toSeqDom)
      (h₁ c) (hV c)
  have hmem (c) : principalConstraintField (D.reblock e' he').toSeqDom V (V₀.toLayer D) c ∈
      G.lieC := by
    rw [hrow]
    exact (G.lieCSubmodule hG).smul_mem _ (GaugeGroup.lie_subset_lieC (hB.1 c))
  have hle (c) : c.ac * ‖principalConstraintField (D.reblock e' he').toSeqDom V
      (V₀.toLayer D) c‖ ≤ ρ := by
    have hac := c.ac_pos
    rw [hrow, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hac.le,
      mul_inv_cancel_left₀ hac.ne']
    exact (norm_le_pi_norm _ c).trans hB.2
  have hρ₀ : 0 ≤ ρ := (norm_nonneg _).trans hB.2
  have hk (𝔟 : LBond (D.reblock e' he').toSeqDom → Matrix (Fin N) (Fin N) ℂ) :
      ParameterFamilies.gaugeRow (F.toGauge (D.reblock e' he'))⁻¹ 𝔟 = 𝔟 :=
    funext fun c ↦ by simp [ParameterFamilies.gaugeRow, Ad, PairFrame.toGauge, H.gauge_eq]
  exact paramCubeField_one_eq_complexAxialForm h hW he₂ hRM hP hP' hB hρ hB₆ hV h₀ hU H.gauge_eq hT
    ha H.κ_pos H.isDefined H.expandsAt H.entry_eq H.c₁₂_pos hmem
    (IsSmallCubeData.of_le zero_le_one hρ₀ (fun c _ ↦ by rw [hk]; exact hmem c)
      (fun c _ ↦ by rw [hk]; exact hle c) (by rw [one_mul]; exact H.small))
    ((Real.sSup_le (by rintro _ ⟨c, rfl⟩; exact hle c) hρ₀).trans hρa)

end CoreLean.WilsonLoop.DomainSeq
