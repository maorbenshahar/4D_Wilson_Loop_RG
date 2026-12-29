module

public import CoreLean.WilsonLoop.Core.ArgumentAdmissibleOnCubes
public import CoreLean.WilsonLoop.Core.NestedDirichletTriples
public import CoreLean.WilsonLoop.Core.ParameterFieldOnCubesAtOne

/-!
# The functions with parameters on nested Dirichlet domains, at the parameters one

The functions `𝓗(s; 𝔟)` and `𝓗_𝔧(s; 𝔟)` of Core `def:parameter-operators` are formed with families
of walk terms of a sequence on a Dirichlet domain (`ParameterFamilies`).  At the parameters one the
operators are those of the domain (Core `prop:parameter-field`(i)).  So the functions of the
families on two nested domains agree there, for data which vanish off the bonds of the smaller
domain (Core `lem:nested-dirichlet`; it is used in this way after `def:chain-fields`).

## Main statements

* `ParameterFamilies.isDirichletTriple_operators`: at the parameters one the operators of the
  families are those of the Dirichlet domain.
* `ParameterFamilies.sourceSolution_one_eq_of_subset`, `ParameterFamilies.field_one_eq_of_subset`:
  the functions on two nested domains agree.
* `LocalisationWalkConstants.IsSupplied.isDefinedAt_of_univ`,
  `LocalisationWalkConstants.IsSupplied.isSmallData_of_univ`,
  `LocalisationWalkConstants.IsSupplied.expandsAt_of_univ`: for two families with the same numbers
  the conditions on the torus imply those on a domain.
* `DomainSeq.paramCubeField_one_eq_univ`, `DomainSeq.paramCubeSourceField_one_eq_univ`: the fields
  on the cubes of `π_n`, formed on a Dirichlet domain, are those on the torus.

## Implementation notes

* **No criticality.**  The pair of the second and of the third field of the chain is not critical,
  and the third field has a source which is not its second entry.  So the comparison is one of the
  fixed-point maps (`IsDirichletTriple.tripleSolCan_eq`), and not of the critical solutions
  (`ParameterFamilies.field_one_eq_criticalSolution`).
* **The radii `a₃`, `a₅`** of the balls of the fixed-point map are data of the families, and the two
  families must have the same ones.  In the construction of the families they depend on the numbers
  `W` and on `κ` only.
* **The operators of the pair** on the two domains exist by hypothesis
  (`RetainedNestedDirichletPairData`), as in the statements of `lem:nested-dirichlet`.

## References

* Core `lem:nested-dirichlet`(i), (iv), `prop:parameter-field`(i), (ix), `def:parameter-operators`,
  `def:chain-fields`, `prop:triple-fixed-points`(ii).
-/

@[expose] public section

/-! ### Families on nested domains at the parameters one -/

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkBridge WalkLocal
  WalkFamilies RetainedVariational BlockFormDirichlet PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ}
  {κ κ' : ℝ} {Ω Ω' : Set (Tor (ellT T.L T.mT))}
  {E : ParameterFamilies T hG m n κ Ω} {E' : ParameterFamilies T hG m n κ' Ω'}
  {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))} {Φ : Quad T N}
  {𝔟 : LBond T → Matrix (Fin N) (Fin N) ℂ}

/-- The parameters one on all the cubes. -/
private theorem extendParam_one_apply
    (hσ : (σ : Set (Tor (ellT T.L T.mT))) = WalkFamilies.paramCubes (S := T) m n Yc) :
    ∀ c ∈ WalkFamilies.paramCubes (S := T) m n Yc, extendParam σ (fun _ ↦ 1) c = 1 := fun c hc ↦ by
  have hc' : c ∈ σ := by rw [← Finset.mem_coe, hσ]; exact hc
  simp only [extendParam, dite_eq_left hc']

/-- **At the parameters one the operators of the families are those of the Dirichlet domain** (Core
`prop:parameter-field`(i)): all cubes off the centre carry a parameter, and the families expand the
three operators at the quadruple. -/
theorem isDirichletTriple_operators (hκ : 0 < κ)
    (hσ : (σ : Set (Tor (ellT T.L T.mT))) = WalkFamilies.paramCubes (S := T) m n Yc)
    (h : E.IsDefinedAt Yc σ 1 Φ) (hE : E.ExpandsAt Φ) :
    IsDirichletTriple Ω (ZSigma E.hD m n Yc σ) Φ.U Φ.J (E.operators Yc σ 1 Φ) := by
  have hc := E.pf Yc σ h.cells Φ.U (fun _ ↦ 1) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  obtain ⟨⟨hopH, -, hopG, -⟩, -⟩ :=
    hc h.adm fun _ ↦ by rw [norm_one]; exact Real.one_lt_exp_iff.mpr hκ
  obtain ⟨hH, hHid, -, hT, hTid⟩ := hE
  have hs := extendParam_one_apply hσ
  have hrows : ∀ c ∈ retainedLayerBonds T Ω, c.1.2.1 ∈ ZSigma E.hD m n Yc σ := by
    rw [hσ]
    exact ZSigma_all_rows E.hD m n Yc
  have hsites : T.ef ⁻¹' Ω ⊆ T.ef ⁻¹' ZSigma E.hD m n Yc σ := by
    rw [hσ]
    exact ef_preimage_ZSigma_all E.hD m n Yc
  refine ⟨hsites, hrows, fun ν ↦ ?_, fun X ↦ ?_⟩
  · refine (hopH ν).trans ?_
    rw [opParam_of_one E.le_top hs E.ωH E.KH Φ _ hH]
    change hpiD hG _ Φ (extRows _ ν) = _
    rw [hHid, ← dirichletHpi_extend_restrict, restrict_extRows hrows]
    rfl
  · refine (hopG _).trans ?_
    rw [opParam_of_one E.le_top hs E.ωT E.KT Φ _ hT]
    change gtD hG _ Φ (fSource Φ.U (0, 0, piF1 hG _ X)) = _
    have hf (Y : Form1 N (SequenceAverages.N0 T)) : fSource Φ.U (0, 0, Y) = Y := by
      simp only [fSource, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, map_zero, zero_add]
    rw [hf, hTid, ← retained_nested_projected_green_compress,
      WalkFamilies.piF1_piF1_sub (hG := hG) hsites, retained_nested_projected_green_compress]

/-- At the parameters one the lift `H₀` of the families is that of the Dirichlet domain, at data
with values in `𝔤ᶜ` which vanish off the bonds of the domain. -/
theorem operators_H₀ (hκ : 0 < κ)
    (hσ : (σ : Set (Tor (ellT T.L T.mT))) = WalkFamilies.paramCubes (S := T) m n Yc)
    (h : E.IsDefinedAt Yc σ 1 Φ) (hE : E.ExpandsAt Φ) (h𝔟 : ∀ c, 𝔟 c ∈ G.lieC)
    (hs : RetainedDirichletLayerSupport Ω 𝔟) :
    ((E.operators Yc σ 1 Φ).H₀ (rowsOf _ 𝔟)).val = dirichletH0 hG Ω Φ.U 𝔟 := by
  have hc := E.pf Yc σ h.cells Φ.U (fun _ ↦ 1) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  obtain ⟨⟨-, hopH₀, -⟩, -⟩ :=
    hc h.adm fun _ ↦ by rw [norm_one]; exact Real.one_lt_exp_iff.mpr hκ
  obtain ⟨-, -, ⟨I, h₀, hid⟩, -⟩ := hE
  have hrows : ∀ c ∈ retainedLayerBonds T Ω, c.1.2.1 ∈ ZSigma E.hD m n Yc σ := by
    rw [hσ]
    exact ZSigma_all_rows E.hD m n Yc
  have hext : extRows (ZSigma E.hD m n Yc σ) (rowsOf _ 𝔟) = 𝔟 := funext fun c ↦ by
    by_cases hc : c ∈ retainedTripleSetRows (ZSigma E.hD m n Yc σ)
    · exact dite_eq_left hc
    · rw [extRows, dite_eq_right hc, hs c fun h ↦ hc (hrows c h)]
  have hp : projD hG T 𝔟 = 𝔟 := funext fun c ↦ by
    rw [projD_apply]
    exact RelativeAverage.piProj_self hG (h𝔟 c)
  refine (hopH₀ _).trans ?_
  rw [opParam_of_one E.le_top (extendParam_one_apply hσ) E.ω₀ E.K₀ Φ _ h₀, hext, hid, hp]
  rfl

/-- The separation of a sequence with families is larger than its block. -/
private theorem two_mul_L_le (E : ParameterFamilies T hG m n κ Ω) :
    2 * T.L ≤ T.R * T.L ^ T.mM :=
  le_trans (by have := E.hR; omega) (Nat.le_mul_of_pos_right T.R (pow_pos T.Lpos T.mM))

/-- **At the parameters one the source terms `G̃𝔧` of the families on two nested domains agree**
(Core `lem:nested-dirichlet`(i)), for every source `𝔧`. -/
theorem force_one_eq_of_subset (hκ : 0 < κ) (hκ' : 0 < κ') (hsub : Ω ⊆ Ω')
    (hσ : (σ : Set (Tor (ellT T.L T.mT))) = WalkFamilies.paramCubes (S := T) m n Yc)
    (h : E.IsDefinedAt Yc σ 1 Φ) (h' : E'.IsDefinedAt Yc σ 1 Φ)
    (hE : E.ExpandsAt Φ) (hE' : E'.ExpandsAt Φ)
    (hP : RetainedNestedDirichletPairData hG Ω Φ.U Φ.J)
    (hP' : RetainedNestedDirichletPairData hG Ω' Φ.U Φ.J) {𝔧 : Form1 N (SequenceAverages.N0 T)} :
    (E'.force Yc σ 1 Φ 𝔧).val = (E.force Yc σ 1 Φ 𝔧).val :=
  ((isDirichletTriple_operators hκ' hσ h' hE').green 𝔧).trans
    ((IsDirichletTriple.green_eq hsub (retainedSupportedTripleOperators_eq_of_subset hsub E.wide
      (two_mul_L_le E) hP hP').1 𝔧).trans
        ((isDirichletTriple_operators hκ hσ h hE).green 𝔧).symm)

/-- **At the parameters one the function of the families on a domain is that on a larger one**
(Core, `lem:nested-dirichlet`(iv), `prop:parameter-field`(i), (ix)), for any source `𝔧`: let all
cubes off the centre carry a parameter, let both families be formed with the same radii `a₃`, `a₅`
and expand the operators of their domains at the quadruple, and let the data vanish off the bonds of
the smaller domain `Ω`. -/
theorem sourceSolution_one_eq_of_subset (hκ : 0 < κ) (hκ' : 0 < κ') (hsub : Ω ⊆ Ω')
    (hσ : (σ : Set (Tor (ellT T.L T.mT))) = WalkFamilies.paramCubes (S := T) m n Yc)
    (h₃ : E'.a₃ = E.a₃) (h₅ : E'.a₅ = E.a₅)
    (h : E.IsDefinedAt Yc σ 1 Φ) (h' : E'.IsDefinedAt Yc σ 1 Φ)
    (hE : E.ExpandsAt Φ) (hE' : E'.ExpandsAt Φ)
    (hP : RetainedNestedDirichletPairData hG Ω Φ.U Φ.J)
    (hP' : RetainedNestedDirichletPairData hG Ω' Φ.U Φ.J)
    (hs : RetainedDirichletLayerSupport Ω 𝔟) (h𝔟 : E.IsSmallData Yc σ 1 𝔟)
    {𝔧 : Form1 N (SequenceAverages.N0 T)}
    (h𝔧 : landauFieldNorm Φ.U (fun _ ↦ 1) (E'.force Yc σ 1 Φ 𝔧).val ≤ E'.a₅ / 4) :
    (E'.sourceSolution Yc σ 1 Φ 𝔧 𝔟).val = (E.sourceSolution Yc σ 1 Φ 𝔧 𝔟).val := by
  have hRM := two_mul_L_le E
  have t := isDirichletTriple_operators hκ hσ h hE
  have hmem (c : LBond T) : 𝔟 c ∈ G.lieC := by
    by_cases hc : c ∈ retainedLayerBonds T Ω
    · exact h𝔟.mem c (t.rows c hc)
    · rw [hs c hc]
      exact G.lieCSubmodule hG |>.zero_mem
  have t' := isDirichletTriple_operators hκ' hσ h' hE'
  have hc := E.pf Yc σ h.cells Φ.U (fun _ ↦ 1) _ h.lie h.skew
  have hc' := E'.pf Yc σ h'.cells Φ.U (fun _ ↦ 1) _ h'.lie h'.skew
  rw [Quad.move_zero_eq] at hc hc'
  obtain ⟨-, -, -, -, -, -, -, -, ⟨_, _, _, _, _, ha₃, ha₅, h4, -, -, -, -, -, _, -, hp⟩, hx, -⟩ :=
    hc h.adm fun _ ↦ by rw [norm_one]; exact Real.one_lt_exp_iff.mpr hκ
  obtain ⟨-, -, -, -, -, -, -, -, ⟨_, _, _, _, _, ha₃', -, -, -, -, -, -, -, _, -, hp'⟩, -⟩ :=
    hc' h'.adm fun _ ↦ by rw [norm_one]; exact Real.one_lt_exp_iff.mpr hκ'
  rw [h₃] at ha₃'
  rw [h₅] at hp'
  have hf : (E.force Yc σ 1 Φ 𝔧).val = retainedSecondProjectedGreen hG Ω Φ.U Φ.J 𝔧 := t.green 𝔧
  have hff' := force_one_eq_of_subset hκ hκ' hsub hσ h h' hE hE' hP hP' (𝔧 := 𝔧)
  rw [hff', h₅] at h𝔧
  have key := IsDirichletTriple.tripleSolCan_eq (q := (0 : ℂ)) (V := fun _ ↦ Φ.U)
    (s := fun _ ↦ (Φ.K, Φ.ψ, Φ.p)) (o := fun _ ↦ E.operators Yc σ 1 Φ)
    (o' := fun _ ↦ E'.operators Yc σ 1 Φ) t t' hsub E.wide hRM hP hP' hp ha₃ hp' ha₃' ha₅ h4 hs
    (operators_H₀ hκ hσ h hE hmem hs)
    (operators_H₀ hκ' hσ h' hE' hmem fun c hc ↦ hs c fun h ↦
      hc (retained_nested_layer_subset hsub h))
    (f := E.force Yc σ 1 Φ 𝔧) (f' := E'.force Yc σ 1 Φ 𝔧)
    (by rw [hf, retained_nested_projected_green_supported])
    hff'
    (hx (rowsOf _ 𝔟) (fun c ↦ h𝔟.mem _ c.prop) (by simpa using h𝔟.le)).1 h𝔧
  unfold sourceSolution paramFieldSrc
  rw [h₃, h₅]
  exact key

/-- **The source term of the second entry of the quadruple is in the ball of the fixed-point map**
(Core `prop:parameter-field`, the condition on `γ`). -/
theorem force_J_le (hκ : 0 < κ) (h : E.IsDefinedAt Yc σ 1 Φ) (h𝔟 : E.IsSmallData Yc σ 1 𝔟) :
    landauFieldNorm Φ.U (fun _ ↦ 1) (E.force Yc σ 1 Φ Φ.J).val ≤ E.a₅ / 4 := by
  have hc := E.pf Yc σ h.cells Φ.U (fun _ ↦ 1) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  obtain ⟨-, -, -, -, -, -, -, -, -, hx, -⟩ :=
    hc h.adm fun _ ↦ by rw [norm_one]; exact Real.one_lt_exp_iff.mpr hκ
  exact (hx (rowsOf _ 𝔟) (fun c ↦ h𝔟.mem _ c.prop) (by simpa using h𝔟.le)).2

/-- **At the parameters one the function of the fluctuation on a domain is that on a larger one**
(Core `lem:nested-dirichlet`(iv), `prop:parameter-field`(i)): `sourceSolution_one_eq_of_subset` for
the second entry of the quadruple as the source. -/
theorem solution_one_eq_of_subset (hκ : 0 < κ) (hκ' : 0 < κ') (hsub : Ω ⊆ Ω')
    (hσ : (σ : Set (Tor (ellT T.L T.mT))) = WalkFamilies.paramCubes (S := T) m n Yc)
    (h₃ : E'.a₃ = E.a₃) (h₅ : E'.a₅ = E.a₅)
    (h : E.IsDefinedAt Yc σ 1 Φ) (h' : E'.IsDefinedAt Yc σ 1 Φ)
    (hE : E.ExpandsAt Φ) (hE' : E'.ExpandsAt Φ)
    (hP : RetainedNestedDirichletPairData hG Ω Φ.U Φ.J)
    (hP' : RetainedNestedDirichletPairData hG Ω' Φ.U Φ.J)
    (hs : RetainedDirichletLayerSupport Ω 𝔟) (h𝔟 : E.IsSmallData Yc σ 1 𝔟) :
    (E'.solution Yc σ 1 Φ 𝔟).val = (E.solution Yc σ 1 Φ 𝔟).val :=
  sourceSolution_one_eq_of_subset hκ hκ' hsub hσ h₃ h₅ h h' hE hE' hP hP' hs h𝔟
    (by
      rw [force_one_eq_of_subset hκ hκ' hsub hσ h h' hE hE' hP hP', h₅]
      exact force_J_le hκ h h𝔟)

/-- **At the parameters one the field `𝓗°` on a domain is that on a larger one** (Core
`lem:nested-dirichlet`(iv), `eq:chain-field`), under the hypotheses of
`sourceSolution_one_eq_of_subset`. -/
theorem field_one_eq_of_subset (hκ : 0 < κ) (hκ' : 0 < κ') (hsub : Ω ⊆ Ω')
    (hσ : (σ : Set (Tor (ellT T.L T.mT))) = WalkFamilies.paramCubes (S := T) m n Yc)
    (h₃ : E'.a₃ = E.a₃) (h₅ : E'.a₅ = E.a₅)
    (h : E.IsDefinedAt Yc σ 1 Φ) (h' : E'.IsDefinedAt Yc σ 1 Φ)
    (hE : E.ExpandsAt Φ) (hE' : E'.ExpandsAt Φ)
    (hP : RetainedNestedDirichletPairData hG Ω Φ.U Φ.J)
    (hP' : RetainedNestedDirichletPairData hG Ω' Φ.U Φ.J)
    (hs : RetainedDirichletLayerSupport Ω 𝔟) (h𝔟 : E.IsSmallData Yc σ 1 𝔟) :
    E'.field Yc σ 1 Φ 𝔟 = E.field Yc σ 1 Φ 𝔟 :=
  congrArg₂ (· - ·)
    (solution_one_eq_of_subset hκ hκ' hsub hσ h₃ h₅ h h' hE hE' hP hP' hs h𝔟)
    (solution_one_eq_of_subset hκ hκ' hsub hσ h₃ h₅ h h' hE hE' hP hP' (fun _ _ ↦ rfl)
      (h𝔟.zero zero_le_one))

end

end CoreLean.WilsonLoop.ParameterFamilies

/-! ### Supplied families: from the torus to a domain -/

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies
  RetainedVariational BlockFormDirichlet PairConcrete
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {G : GaugeGroup N} {T : SeqDom}

/-- **A configuration as in `thm:walks` for a Dirichlet domain is one for every smaller domain**
(Core `thm:walks`): its conditions are on the sites near the domain. -/
theorem WalkFamilies.walkConfig_mono_domain {Ω Ω' : Set (Tor (ellT T.L T.mT))} (hsub : Ω ⊆ Ω')
    {a : ℝ} {U : Config N (SequenceAverages.N0 T)} (h : WalkConfig G T Ω' a U) :
    WalkConfig G T Ω a U := by
  obtain ⟨U₀, α₀, A, α₁, h₀, hU₀, hreg, hA, h₁, hcov, hU, ha, hUG⟩ := h
  have hn : SFBounds.nearD T (T.ef ⁻¹' Ω) ⊆ SFBounds.nearD T (T.ef ⁻¹' Ω') :=
    fun _ ⟨y, hy, hxy⟩ ↦ ⟨y, hsub hy, hxy⟩
  have hr : dirichletRegularSites T Ω ⊆ dirichletRegularSites T Ω' :=
    fun _ ⟨j, hj, y, hy, ⟨v, hv, hyv⟩, hx⟩ ↦ ⟨j, hj, y, hy, ⟨v, hsub hv, hyv⟩, hx⟩
  exact ⟨U₀, α₀, A, α₁, h₀, hU₀, fun j hj c s hs hz ↦ hreg j hj c s hs fun z h ↦ hr (hz z h),
    fun μ x hx ↦ hA μ x (hn hx), h₁,
    ⟨fun i μ x hx ↦ hcov.value i μ x (hn hx),
      fun i μ ν x hx hx' ↦ hcov.difference i μ ν x (hn hx) (hn hx')⟩,
    fun μ x hx ↦ hU μ x (hn hx), ha, hUG⟩

variable {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}

/-- The set `Z(σ)` of a Dirichlet domain lies in that of the torus (Core
`def:parameter-operators`(i)). -/
theorem WalkFamilies.ZSigma_subset_univ {Ω : Set (Tor (ellT T.L T.mT))}
    (hD : GridDirichlet T hM hR Ω) (hD' : GridDirichlet T hM hR Set.univ) (m n : ℕ)
    (Yc σ : Set (Tor (ellT T.L T.mT))) :
    ZSigma hD m n Yc σ ⊆ ZSigma hD' m n Yc σ :=
  fun _ ⟨q, hq, h⟩ ↦ ⟨q, inDdir_univ hD hq, h⟩

namespace WilsonLoop

noncomputable section

namespace LocalisationWalkConstants.IsSupplied

variable [NeZero N] {hG : G.LieInput} {L m n : ℕ} {W : LocalisationWalkConstants L} {γ κ : ℝ}
  {Ω : Set (Tor (ellT T.L T.mT))} {E : ParameterFamilies T hG m n κ Ω}
  {E' : ParameterFamilies T hG m n κ Set.univ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {Φ : Quad T N}

/-- **Where the function on the torus is defined, that on a Dirichlet domain is** (Core
`prop:parameter-field`), for families with the same numbers: a quadruple which is admissible on the
torus is admissible on the domain. -/
theorem isDefinedAt_of_univ (hE : W.IsSupplied γ E) (hE' : W.IsSupplied γ E')
    {s : Tor (ellT T.L T.mT) → ℂ} (h : E'.IsDefinedAt Yc σ s Φ) : E.IsDefinedAt Yc σ s Φ where
  cells := h.cells
  norm_lt := h.norm_lt
  lie := h.lie
  skew := h.skew
  adm := by
    have hadm := h.adm
    rw [hE'.RW_eq, hE'.RX_eq, hE'.β_eq, hE'.ccube_eq, hE'.cE_eq, hE'.γ_eq] at hadm
    rw [hE.RW_eq, hE.RX_eq, hE.β_eq, hE.ccube_eq, hE.cE_eq, hE.γ_eq]
    exact WalkFamilies.Admissible.of_univ E.hD hadm

/-- Data which are small for the function on the torus are small for that on a Dirichlet domain. -/
theorem isSmallData_of_univ (hE : W.IsSupplied γ E) (hE' : W.IsSupplied γ E') {a : ℝ}
    (ha : 0 ≤ a) {𝔟 : LBond T → Matrix (Fin N) (Fin N) ℂ} (h : E'.IsSmallData Yc σ a 𝔟) :
    E.IsSmallData Yc σ a 𝔟 := by
  have hZ := ZSigma_subset_univ E.hD E'.hD m n Yc σ
  refine ⟨fun c hc ↦ h.mem c (hZ hc), ?_⟩
  rw [hE.c₁₂_eq, ← hE'.c₁₂_eq]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h.le
  refine (retainedTripleSetLayerNorm_le _ _ _
    (retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _)).2 fun c ↦ ?_
  exact (retainedTripleSetLayerNorm_le (ZSigma E'.hD m n Yc σ) _ (rowsOf _ 𝔟)
    (retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _)).1 le_rfl ⟨c.val, hZ c.prop⟩

/-- **Supplied families expand the operators of their domain at a quadruple which is admissible on
the torus** (Core `prop:parameter-field`(i)), if its configuration is one of `thm:walks` on the
torus. -/
theorem expandsAt_of_univ (hE : W.IsSupplied γ E) (hE' : W.IsSupplied γ E')
    (hσ : (σ : Set (Tor (ellT T.L T.mT))) = WalkFamilies.paramCubes (S := T) m n Yc)
    {s : Tor (ellT T.L T.mT) → ℂ} (h : E'.IsDefinedAt Yc σ s Φ)
    (hU : WalkConfig G T Set.univ W.aw Φ.U) : E.ExpandsAt Φ := by
  have hadm := (hE.isDefinedAt_of_univ hE' h).adm
  rw [hσ, YSigma_all] at hadm
  exact hE.expandsAt Φ hadm (walkConfig_mono_domain (Set.subset_univ _) hU)
    (fun μ ν x ↦ h.skew ν μ x) h.lie.2.2.1

end LocalisationWalkConstants.IsSupplied

namespace DomainSeq

variable [NeZero N] {hG : G.LieInput} {C : CubeSystem} {e R n : ℕ} {he : e ≤ C.mT} [NeZero R]
  {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {L : ℕ} {W : LocalisationWalkConstants L}
  {γ κ : ℝ} {A₀ B : Finset (C.pi n hn).Idx} {Ω : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
  {E : ParameterFamilies D.toSeqDom hG C.eM n κ Ω}
  {E' : ParameterFamilies D.toSeqDom hG C.eM n κ Set.univ} {F : PairFrame N C.size}
  {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

omit [NeZero N] in
/-- The action of a gauge transformation keeps the bonds at which the data vanish. -/
private theorem layerSupport_gaugeRow (hs : RetainedDirichletLayerSupport Ω 𝔟)
    (u : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    RetainedDirichletLayerSupport Ω (ParameterFamilies.gaugeRow u 𝔟) := fun c hc ↦ by
  rw [ParameterFamilies.gaugeRow, hs c hc, Ad, mul_zero, zero_mul]

/-- **At the parameters one the field `𝓗°(s; 𝔟)` on the cubes of `π_n`, formed on a Dirichlet
domain, is the field on the torus** (Core `lem:nested-dirichlet`(iv), `def:chain-fields`), where the
field on the torus is defined and the data are small for it, for data which vanish off the bonds of
the domain.  The families have the same numbers `W`, `γ` and the same radii `a₃`, `a₅`; the
configuration of the frame is one of `thm:walks` on the torus, and the operators of its pair on the
domain and on the torus exist. -/
theorem paramCubeField_one_eq_univ (hκ : 0 < κ) (hE : W.IsSupplied γ E) (hE' : W.IsSupplied γ E')
    (h₃ : E'.a₃ = E.a₃) (h₅ : E'.a₅ = E.a₅) (h : D.IsCubeFieldDefined E' A₀ 1 F B)
    (hU : WalkConfig G D.toSeqDom Set.univ W.aw (F.toQuad D).U)
    (hP : RetainedNestedDirichletPairData hG Ω (F.toQuad D).U (F.toQuad D).J)
    (hP' : RetainedNestedDirichletPairData hG Set.univ (F.toQuad D).U (F.toQuad D).J)
    (hs : RetainedDirichletLayerSupport Ω 𝔟) (h𝔟 : D.IsSmallCubeData E' A₀ 1 F 1 𝔟) :
    D.paramCubeField E A₀ 1 F 𝔟 = D.paramCubeField E' A₀ 1 F 𝔟 :=
  congrArg (fun H ↦ Form1.cast D.size_eq_N0.symm (AdF1 (F.toGauge D) H))
    (ParameterFamilies.field_one_eq_of_subset hκ hκ (Set.subset_univ _)
      torusCubes_parameterCubes_one h₃ h₅ (hE.isDefinedAt_of_univ hE' h.isDefinedAt) h.isDefinedAt
      (hE.expandsAt_of_univ hE' torusCubes_parameterCubes_one h.isDefinedAt hU)
      (hE'.expandsAt_of_univ hE' torusCubes_parameterCubes_one h.isDefinedAt hU) hP hP'
      (layerSupport_gaugeRow hs _) (hE.isSmallData_of_univ hE' zero_le_one h𝔟)).symm

/-- **At the parameters one the function `𝓗_𝔧(s; 𝔟)` with a source on the cubes of `π_n`, formed on
a Dirichlet domain, is the function on the torus** (Core `lem:nested-dirichlet`(iv),
`def:chain-fields`, the third field): as `paramCubeField_one_eq_univ`, if the source term `G̃𝔧` is
in the ball of radius `a₅ / 4` of the fixed-point map (Core `prop:triple-fixed-points`(ii)).  The
source is not restricted to the domain. -/
theorem paramCubeSourceField_one_eq_univ (hκ : 0 < κ) (hE : W.IsSupplied γ E)
    (hE' : W.IsSupplied γ E') (h₃ : E'.a₃ = E.a₃) (h₅ : E'.a₅ = E.a₅)
    (h : D.IsCubeFieldDefined E' A₀ 1 F B)
    (hU : WalkConfig G D.toSeqDom Set.univ W.aw (F.toQuad D).U)
    (hP : RetainedNestedDirichletPairData hG Ω (F.toQuad D).U (F.toQuad D).J)
    (hP' : RetainedNestedDirichletPairData hG Set.univ (F.toQuad D).U (F.toQuad D).J)
    (hs : RetainedDirichletLayerSupport Ω 𝔟) (h𝔟 : D.IsSmallCubeData E' A₀ 1 F 1 𝔟)
    {𝔧 : Form1 N C.size}
    (h𝔧 : landauFieldNorm (F.toQuad D).U (fun _ ↦ 1) (E'.force (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ 1)) 1 (F.toQuad D)
      (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 𝔧))).val ≤ E'.a₅ / 4) :
    D.paramCubeSourceField E A₀ 1 F 𝔧 𝔟 = D.paramCubeSourceField E' A₀ 1 F 𝔧 𝔟 :=
  congrArg (fun H ↦ Form1.cast D.size_eq_N0.symm (AdF1 (F.toGauge D) H))
    (ParameterFamilies.sourceSolution_one_eq_of_subset hκ hκ (Set.subset_univ _)
      torusCubes_parameterCubes_one h₃ h₅ (hE.isDefinedAt_of_univ hE' h.isDefinedAt) h.isDefinedAt
      (hE.expandsAt_of_univ hE' torusCubes_parameterCubes_one h.isDefinedAt hU)
      (hE'.expandsAt_of_univ hE' torusCubes_parameterCubes_one h.isDefinedAt hU) hP hP'
      (layerSupport_gaugeRow hs _) (hE.isSmallData_of_univ hE' zero_le_one h𝔟) h𝔧).symm

end DomainSeq

end

end WilsonLoop

end CoreLean
