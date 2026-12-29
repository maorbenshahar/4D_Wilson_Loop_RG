module

public import CoreLean.WilsonLoop.Core.BoundaryFieldsAtPairSecond
public import CoreLean.WilsonLoop.Core.ChainFirstAdmissible
public import CoreLean.WilsonLoop.Core.ChainFrameAway
public import CoreLean.WilsonLoop.Core.LinkFieldModulus
public import CoreLean.WilsonLoop.Core.RegularFieldFrame
public import CoreLean.WilsonLoop.Core.UnitSizeLayers

/-!
# The frame of the first configuration is admissible — `lem:first-frame-admissible`(iii)

The second field of the chain of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) is a function
of the pair `(W₃, 𝕁_{W₃})` of the frame of the first configuration, `W₃ = e^{ia₀𝔶₃}W₀`, formed for
the outer part of the cut sequence.  This file shows that the function is defined at this pair
(`lem:first-frame-admissible`(iii)).  The parts (i) and (ii) of the lemma, in
`Core/ChainFirstAdmissible.lean` and `Core/MoveOfBase.lean`, make the pair a regular argument over
the gauge field `U` of the base; the rest is `lem:argument-admissible`(ii), which enters through
its numbers, `ArgumentNumbers.Supplies`.

## Main definitions

* `FlowBase.movedForms`: the forms `K`, `ψ`, `p''` of the current of `e^{ia₀𝔶}W₀`, from those of the
  current of the base `W₀`.

## Main statements

* `IsBaseRep.isRegularArgument_ofMove`: the pair `(e^{ia₀𝔶}W₀, J(e^{ia₀𝔶}W₀))` of a move of a base
  is a regular argument for every sequence with smaller domains.
* `Label.AreSmallOld.IsFirstConfig.isCubeFieldDefined_second`: `lem:first-frame-admissible`(iii) for
  the outer part of the cut sequence.
* `Label.AreSmallOld.IsFirstOutput.isCubeFieldDefined_second`: the same with the bounds of the field
  `𝔶₃` which the first configuration has, in terms of the number `ς₃`.

## Implementation notes

* **The region.**  The bounds of `𝔶₃` are used on the cubes of the side `M_ca_n` within two cubes of
  `Y₃⁻`.  They are at a distance of more than `(4M_c + 2)a_n` from the complement of `Y₃`, which is
  the region where the Core takes the supremum `ν₃`; there the localised sequence has the units of
  the new sequence.
* **The number `s_⋆`** of the Core, a bound of `N(𝔶₃; x)` on all of `Y₃`, is not needed: the lemma
  uses the bound on the same region, where `ν₃` is one.

## References

* Core `lem:first-frame-admissible`, `lem:argument-admissible`, `lem:two-moves`, `def:chain-base`,
  `def:chain-sequences`, `prop:first-configuration`, `prop:boundary-fields`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks SequenceIndex SupportField Transports

open scoped Label

variable {N : ℕ} [NeZero N]

/-- The current at an interior bond of `X` has its value in `𝔤^c`, for a configuration with values
in `G^c` on the bonds of `X`. -/
theorem current_mem_of_mem_innerBondsIn {G : GaugeGroup N} {n : ℕ} [NeZero n] (a : ℂ)
    (hG : G.LieInput) {U : Config N n} {X : Finset (Site n)}
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.complexified) {b : Fin 4 × Site n}
    (hb : b ∈ innerBondsIn X) : current a hG U b.1 b.2 ∈ G.lieC := by
  rw [← current_congr_of_eqOnBondsIn a hG (Config.eqOnBondsIn_restrictOn X U) hb]
  refine current_mem a hG (fun μ x ↦ ?_) _ _
  unfold Config.restrictOn
  split_ifs with h
  exacts [hU _ h, one_mem _]

/-! ### A move of a base as a regular argument -/

omit [NeZero N] in
/-- A move of a base by a field with values in `𝔤^c` has its values in `G^c`. -/
theorem IsBaseRep.expMul_mem_complexified {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    {R R' : ℕ} {𝔖 : LocalisedSetting he R he' R'} {G : GaugeGroup N} [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {hG : G.LieInput} {V : SupportField G 𝔖.X} {W₀ : Config N S.size}
    {A y : Form1 N S.size} {βd τ₀ : ℝ} (h : IsBaseRep 𝔖 hG βd τ₀ (V.extend 1).toConfig A W₀)
    (hy : ∀ b ∈ bondsIn 𝔖.X, y b.1 b.2 ∈ G.lieC) (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) :
    expMul (S.spacing 0 : ℂ) y W₀ b.1 b.2 ∈ G.complexified := by
  have hexp {M : Matrix (Fin N) (Fin N) ℂ} (hM : M ∈ G.lieC) :=
    expU_I_mul_smul_mem_complexified hG (S.spacing 0 : ℂ) hM
  rw [expMul, h.eq b hb]
  exact G.complexified.mul_mem (hexp (hy b hb)) (G.complexified.mul_mem
    (hexp (h.form_mem b hb)) (G.carrier_le_complexified ((V.extend 1).isGField_toConfig b.1 b.2)))

/-- **The pair of a move of a base is a regular argument** (Core `lem:first-frame-admissible`,
the hypotheses of `lem:argument-admissible` in the proof of (iii)): let `W₀ = e^{ia₀𝐒₀}U` be a base
with the constant `τ₀` over a reference field with the constant `t`, let `𝔶` have
`N(𝔶; x) ≤ ν` and `[𝔶]_β(x) ≤ ν` on a set `T` of sites whose units lie in `Y'`, and let the forms of
`J(W₀)` over `U` have five numbers of at most `γ₀` on `T`.  Then for every sequence `D₁` whose units
on `T` are at most those of the given one, the pair `(e^{ia₀𝔶}W₀, J(e^{ia₀𝔶}W₀))` on `T` is a
regular argument over `U`, with the form `A' = a₀⁻¹Ψ(a₀𝔶, a₀𝐒₀)` and the forms `K₀ + D_{W₀}𝔶`, `ψ₀`,
`p₀ + p`. -/
theorem IsBaseRep.isRegularArgument_ofMove {S : Scales} {e e' : ℕ} {he : e ≤ S.mT}
    {he' : e' ≤ S.mT} {R R' : ℕ} {𝔖 : LocalisedSetting he R he' R'} {G : GaugeGroup N}
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] {hG : G.LieInput} {V : SupportField G 𝔖.X}
    {W₀ : Config N S.size} {A y : Form1 N S.size} {β βd t τ₀ ν γ₀ : ℝ}
    {F₀ : SecondEntryForms N S.size}
    (h : IsBaseRep 𝔖 hG βd τ₀ (V.extend 1).toConfig A W₀) (hRM : S.L ≤ R * S.L ^ e) (ht : 0 ≤ t)
    (hV : V ∈ regularFields 𝔖.D 𝔖.X hG t) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hsmall : 512 * (S.L : ℝ) ^ 2 * Real.sqrt N * (t + τ₀ + ν) ≤ 1) {T Z : Finset (Site S.size)}
    (hT : ∀ x ∈ T, ∀ x', d1 x x' ≤ S.L ^ 𝔖.D.toDomSeq.sc x → x' ∈ 𝔖.Y)
    (hy : ∀ x ∈ T, unitNorm (V.extend 1).toConfig y (𝔖.D.spacingAt x) x ≤ ν)
    (hh : ∀ x ∈ T, 𝔖.unitHolder β (V.extend 1).toConfig y x ≤ ν)
    (hyc : ∀ b ∈ bondsIn 𝔖.X, y b.1 b.2 ∈ G.lieC)
    (hF₀ : F₀.IsFormOf G (S.spacing 0 : ℂ) (V.extend 1).toConfig T
      fun b ↦ current (S.spacing 0 : ℂ) hG W₀ b.1.1 b.1.2)
    (hs₀ : F₀.IsOfUnitSizeOn 𝔖.D (V.extend 1).toConfig T β γ₀)
    {e₁ R₁ : ℕ} {he₁ : e₁ ≤ S.mT} {D₁ : DomainSeq S e₁ he₁ R₁} (n : ℕ)
    (hsc : ∀ x ∈ T, D₁.toDomSeq.sc x ≤ 𝔖.D.toDomSeq.sc x)
    (hV₁ : SupportField.restrict T (V.extend 1) ∈ regularFields D₁ T hG t)
    (hZ : ∀ x ∈ Z, x ∈ T ∧ ∀ μ, x + unit S.size μ ∈ T) :
    D₁.IsRegularArgument hG n β t (5 * (ν + τ₀)) (γ₀ + 5125 * N * ν) Z
      (PairOn.ofCurrent (S.spacing 0 : ℂ) hG T (expMul (S.spacing 0 : ℂ) y W₀))
      (SupportField.restrict T (V.extend 1)) (movedForm (S.spacing 0) y A)
      (F₀ + .ofMove (S.spacing 0 : ℂ) hG (V.extend 1).toConfig W₀ y) := by
  have hTY : T ⊆ 𝔖.Y := fun x hx ↦ hT x hx x (by simp [d1_self])
  have hTX := hTY.trans 𝔖.Y_subset_X
  have hGc := G.carrier_le_complexified
  -- the numbers are small
  have hsum {x : Site S.size} (hx : x ∈ T) : ν + τ₀ ≤ 1 / 16 ∧ 0 ≤ ν ∧ 0 ≤ τ₀ := by
    have hν : 0 ≤ ν := (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le).trans (hy x hx)
    have hτ : 0 ≤ τ₀ := (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le).trans (h.unitNorm_le x (hTY hx))
    have h₁ : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 * Real.sqrt N := by
      refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast S.L_pos)) ?_
      exact Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
    have h₂ : t + τ₀ + ν ≤ (S.L : ℝ) ^ 2 * Real.sqrt N * (t + τ₀ + ν) :=
      le_mul_of_one_le_left (by positivity) h₁
    exact ⟨by linarith, hν, hτ⟩
  have key {x : Site S.size} (hx : x ∈ T) (μ : Fin 4) :=
    h.expMul_eq_expMul_movedForm (hTY hx) (by linarith [hsum hx])
      ((hy x hx).trans (by linarith [hsum hx])) μ
  have hU := eqOnBondsIn_toConfig_extend_restrict T (V.extend 1) 1
  have hN {x : Site S.size} (hx : x ∈ Z) : unitNorm (V.extend 1).toConfig
      (movedForm (S.spacing 0) y A) (D₁.spacingAt x) x ≤ 5 * (ν + τ₀) :=
    (unitNorm_mono_unit (D₁.spacingAt_pos x).le (S.spacing_monotone (hsc x (hZ x hx).1))).trans
      (h.unitNorm_movedForm_le_five_mul (hTY (hZ x hx).1) (hsum (hZ x hx).1).1
        (hy x (hZ x hx).1))
  have hycT (b) (hb : b ∈ bondsIn T) := hyc b (bondsIn_mono hTX hb)
  have hform := h.isFormOf_add_ofMove hGc hTX hycT hF₀
  have hsize := h.isOfUnitSizeOn_add_ofMove hGc hRM ht hV hβ₀ hβ₁ hsmall hT hy hh hycT hs₀
  refine
    { regular := hV₁
      eq := fun b ↦ ?_
      form_mem := fun b hb ↦ (key (mem_bondsIn.1 hb).1 b.1).2 (hycT b hb)
      form_le := fun x hx μ ↦ (mul_norm_le_unitNorm (D₁.spacingAt_pos x).le μ).trans (hN hx)
      grad_le := fun x hx μ ν ↦ ?_
      J_mem := fun b ↦ current_mem_of_mem_innerBondsIn _ hG (h.expMul_mem_complexified hyc)
        (innerBondsIn_mono (𝔖.unitCube_subset _ (hTY (mem_bondsIn.1 b.2).1))
          (𝔖.D.mem_innerBondsIn_unitCube b.1.1))
      forms := hform.congr hU.symm
      size := fun m hm ↦ ((hsize.of_sc_le hβ₀ hsc).congr hU.symm).isOfSizeOn_layerOf hβ₀ n m hm }
  · refine (key (mem_bondsIn.1 b.2).1 b.1.1).1.trans ?_
    rfl
  · obtain ⟨hxT, hxT'⟩ := hZ x hx
    rw [Dfw_congr _ hU μ _ hxT (hxT' μ)]
    exact (sq_mul_norm_gradU_le_unitNorm (D₁.spacingAt_pos x).le (μ, ν)).trans (hN hx)

/-! ### The forms of the current of a move of a base -/

/-- **The forms of the current of `W = e^{ia₀𝔶}W₀` with respect to `W`** (Core
`def:chain-entries`(i) and `lem:first-frame-admissible`): `K₀ + D_{W₀}𝔶` and `ψ₀` continued by `0`
off the set `Y`, and `p'' = J(W) - D^*_W K - D_W ψ` at its interior bonds, for the forms
`F₀ = (K₀, ψ₀, p₀)` of the current of the base over a gauge field `U`. -/
def FlowBase.movedForms {G : GaugeGroup N} {S : Scales} (B : FlowBase N S) (hG : G.LieInput)
    (U : Config N S.size) (y : Form1 N S.size) (F₀ : SecondEntryForms N S.size)
    (Y : Finset (Site S.size)) : SecondEntryForms N S.size :=
  ((F₀ + .ofMove (S.spacing 0 : ℂ) hG U B.config y).restrictCells Y).withConfig (S.spacing 0 : ℂ)
    (expMul (S.spacing 0 : ℂ) y B.config) Y
    fun b ↦ current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) y B.config) b.1.1 b.1.2

section movedForms

variable {G : GaugeGroup N} {S : Scales} {B : FlowBase N S} {hG : G.LieInput}
  {U : Config N S.size} {y : Form1 N S.size} {F₀ : SecondEntryForms N S.size}
  {Y : Finset (Site S.size)}

omit [NeZero N] in
theorem FlowBase.movedForms_K_of_subset {x : Site S.size} {μ ν : Fin 4}
    (hx : plaqCorners x μ ν ⊆ Y) : (B.movedForms hG U y F₀ Y).K μ ν x =
      (F₀ + .ofMove (S.spacing 0 : ℂ) hG U B.config y).K μ ν x :=
  SecondEntryForms.restrictCells_K_of_subset hx

omit [NeZero N] in
theorem FlowBase.movedForms_ψ_of_mem {x : Site S.size} (hx : x ∈ Y) :
    (B.movedForms hG U y F₀ Y).ψ x = (F₀ + .ofMove (S.spacing 0 : ℂ) hG U B.config y).ψ x :=
  SecondEntryForms.restrictCells_ψ_of_mem hx

omit [NeZero N] in
/-- The last form at an interior bond of the set. -/
theorem FlowBase.movedForms_p_of_mem {b : Fin 4 × Site S.size} (hb : b ∈ innerBondsIn Y) :
    (B.movedForms hG U y F₀ Y).p b.1 b.2 =
      current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) y B.config) b.1 b.2 -
        Ds2 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) y B.config)
          (F₀ + .ofMove (S.spacing 0 : ℂ) hG U B.config y).K b.1 b.2 -
        D0 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) y B.config)
          (F₀ + .ofMove (S.spacing 0 : ℂ) hG U B.config y).ψ b.1 b.2 := by
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 (innerBondsIn_subset_bondsIn Y hb)
  refine (SecondEntryForms.withConfig_p_of_mem hb).trans ?_
  rw [SecondEntryForms.Ds2_congr_K _ _
    (fun x μ ν hx ↦ SecondEntryForms.restrictCells_K_of_subset hx) hb]
  simp only [D0, Dfw, SecondEntryForms.restrictCells_ψ_of_mem h₁,
    SecondEntryForms.restrictCells_ψ_of_mem h₂]

/-- The forms have values in `𝔤^c` and `K` is antisymmetric, everywhere, if `W = e^{ia₀𝔶}W₀` has
values in `G^c` on the bonds of a set `X` which has the bonds of `Y` as interior bonds. -/
theorem FlowBase.movedForms_mem {X : Finset (Site S.size)}
    (hF : (F₀ + .ofMove (S.spacing 0 : ℂ) hG U B.config y).IsFormOf G (S.spacing 0 : ℂ) U Y
      fun b ↦ current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) y B.config) b.1.1 b.1.2)
    (hW : ∀ b ∈ bondsIn X, expMul (S.spacing 0 : ℂ) y B.config b.1 b.2 ∈ G.complexified)
    (hYX : bondsIn Y ⊆ innerBondsIn X) :
    (∀ μ ν x, (B.movedForms hG U y F₀ Y).K μ ν x ∈ G.lieC) ∧
      (∀ x, (B.movedForms hG U y F₀ Y).ψ x ∈ G.lieC) ∧
      (∀ μ x, (B.movedForms hG U y F₀ Y).p μ x ∈ G.lieC) ∧
      ∀ μ ν x, (B.movedForms hG U y F₀ Y).K μ ν x = -(B.movedForms hG U y F₀ Y).K ν μ x :=
  ⟨hF.restrictCells_K_mem hG, hF.restrictCells_ψ_mem hG, SecondEntryForms.withConfig_p_mem hG
    (fun b hb ↦ hW b (innerBondsIn_subset_bondsIn X (hYX hb))) (hF.restrictCells_K_mem hG)
    (hF.restrictCells_ψ_mem hG) fun b ↦ current_mem_of_mem_innerBondsIn _ hG hW (hYX b.2),
    hF.restrictCells_K_antisymm⟩

end movedForms

/-- **The function of a field is defined at the frame of a move of a base** (Core
`lem:first-frame-admissible`(iii), for a localised setting): let `W₀` be a base with the constant
`τ₀` over a reference field with the constant `t`, let the forms `F₀` of its current have five
numbers of at most `γ₀` on `Y'`, and let `N(𝔶; x), [𝔶]_β(x) ≤ ν` on the enlargement of the cubes of
`B₀` by two cubes of the side `L^{e₁+n}`, whose units lie in `Y'`.  Then for a sequence `D₁` with
the block size `L^{e₁}` whose domains lie there in those of the given sequence, and whose families
admit arguments with the constants `t`, `5(ν + τ₀)` and `γ₀ + 5125Nν`, the function `𝓗°(s; ·)` of
the cubes `B₀` is defined at the frame `(e^{ia₀𝔶}W₀, K, ψ, p'', k)`, for any transformation `k`. -/
theorem ArgumentNumbers.Supplies.isCubeFieldDefined_pairFrame {K : ArgumentNumbers}
    {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {hG : G.LieInput}
    (hK : K.Supplies hG C.L) {e e' R R' : ℕ} {he : e ≤ C.mT} {he' : e' ≤ C.mT}
    {𝔖 : LocalisedSetting (S := C.toScales) he R he' R'} {V : SupportField G 𝔖.X}
    {W₀ : FlowBase N C.toScales} {y : Form1 N C.size} {β βd t τ₀ ν γ₀ : ℝ}
    {F₀ : SecondEntryForms N C.size}
    (h : IsBaseRep 𝔖 hG βd τ₀ (V.extend 1).toConfig W₀.form W₀.config)
    (hRM : C.L ≤ R * C.L ^ e) (hV : V ∈ regularFields 𝔖.D 𝔖.X hG t)
    (hsmall : 512 * (C.L : ℝ) ^ 2 * Real.sqrt N * (t + τ₀ + ν) ≤ 1)
    (hyc : ∀ b ∈ bondsIn 𝔖.X, y b.1 b.2 ∈ G.lieC)
    (hF₀ : F₀.IsFormOf G (C.spacing 0 : ℂ) (V.extend 1).toConfig 𝔖.Y
      fun b ↦ current (C.spacing 0 : ℂ) hG W₀.config b.1.1 b.1.2)
    (hs₀ : F₀.IsOfUnitSizeOn 𝔖.D (V.extend 1).toConfig 𝔖.Y β γ₀)
    {e₁ R₁ n w : ℕ} {he₁ : e₁ ≤ C.mT} [NeZero R₁] {D₁ : DomainSeq C.toScales e₁ he₁ R₁}
    {hn : n ≤ C.k} (hen : e₁ + n ≤ C.mT + C.k) {κ : ℝ} {hw : w ≤ e₁}
    {E : ParameterFamilies (D₁.reblock w hw).toSeqDom hG C.eM n κ}
    (hE : K.AdmitsArguments D₁ E β t (5 * (ν + τ₀)) (γ₀ + 5125 * N * ν)) (heM : e₁ ≤ C.eM)
    {A₀ B₀ : Finset (C.pi n hn).Idx} {s : (C.pi n hn).Idx → ℂ}
    (hs : CubeSystem.IsCubeParameters κ A₀ B₀ s) (hA₀ : A₀ ⊆ B₀)
    (hΩ : ∀ j, D₁.Ω j ∩ (C.grid (e₁ + n) hen).enlargeSites 2 ((C.pi n hn).unionSites B₀) ⊆ 𝔖.D.Ω j)
    (hT : ∀ x ∈ (C.grid (e₁ + n) hen).enlargeSites 2 ((C.pi n hn).unionSites B₀),
      ∀ x', d1 x x' ≤ C.L ^ 𝔖.D.toDomSeq.sc x → x' ∈ 𝔖.Y)
    (hy : ∀ x ∈ (C.grid (e₁ + n) hen).enlargeSites 2 ((C.pi n hn).unionSites B₀),
      unitNorm (V.extend 1).toConfig y (𝔖.D.spacingAt x) x ≤ ν ∧
        𝔖.unitHolder β (V.extend 1).toConfig y x ≤ ν)
    (k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    (D₁.reblock w hw).IsCubeFieldDefined E A₀ s
      (W₀.pairFrame y k (W₀.movedForms hG (V.extend 1).toConfig y F₀ 𝔖.Y)) B₀ := by
  set g := C.grid (e₁ + n) hen
  have hZT := g.subset_enlargeSites 2 ((C.pi n hn).unionSites B₀)
  have hTY : g.enlargeSites 2 ((C.pi n hn).unionSites B₀) ⊆ 𝔖.Y := fun x hx ↦
    hT x hx x (by simp [d1_self])
  have hTX := hTY.trans 𝔖.Y_subset_X
  have hW := h.expMul_mem_complexified hyc
  have hF := h.isFormOf_add_ofMove G.carrier_le_complexified 𝔖.Y_subset_X
    (fun b hb ↦ hyc b (bondsIn_mono 𝔖.Y_subset_X hb)) hF₀
  -- the pair is a regular argument for the sequence `D₁`
  have harg := h.isRegularArgument_ofMove (Z := g.enlargeSites 1 ((C.pi n hn).unionSites B₀))
    hRM hE.t_nonneg hV (hE.β_pos.le.trans hE.β_le) hE.βd_lt_one.le hsmall hT
    (fun x hx ↦ (hy x hx).1) (fun x hx ↦ (hy x hx).2) hyc (hF₀.restrict hTY) (hs₀.mono hTY) n
    (D₁ := D₁) (fun x hx ↦ (𝔖.D.toDomSeq.mem_iff x _).1 (𝔖.D.mem_toDomSeq_Ω.2
      (hΩ _ (mem_inter.2 ⟨(mem_sdiff.1 (D₁.mem_sdiff_sc x)).1, hx⟩))))
    (restrict_mem_regularFields_of_inter_subset hTX hΩ (by rwa [SupportField.restrict_extend]))
    fun x hx ↦ by
      rw [show 2 = 1 + 1 from rfl, ← CubeGrid.enlargeSites_enlargeSites]
      exact ⟨g.subset_enlargeSites 1 _ hx, fun μ ↦ (mem_bondsIn.1 (innerBondsIn_subset_bondsIn _
        (g.mk_mem_innerBondsIn_enlargeSites le_rfl hx μ))).2⟩
  have hc := PairOn.eqOnBondsIn_toConfig_ofCurrent (C.spacing 0 : ℂ) hG
    (g.enlargeSites 2 ((C.pi n hn).unionSites B₀)) (expMul (C.spacing 0 : ℂ) y W₀.config)
  obtain ⟨m₁, m₂, m₃, m₄⟩ := W₀.movedForms_mem hF hW fun b hb ↦ innerBondsIn_mono
    (𝔖.unitCube_subset _ (mem_bondsIn.1 hb).1) (𝔖.D.mem_innerBondsIn_unitCube b.1)
  refine hK.isCubeFieldDefined_of_eqOn hen hE heM hs hA₀ subset_rfl harg
    (T := W₀.pairFrame y k (W₀.movedForms hG (V.extend 1).toConfig y F₀ 𝔖.Y)) m₁ m₂ m₃ m₄
    (hc.mono hZT) (fun x μ ν hx ↦ FlowBase.movedForms_K_of_subset (hx.trans (hZT.trans hTY)))
    (fun x hx ↦ FlowBase.movedForms_ψ_of_mem (hTY (hZT hx))) fun b hb ↦ ?_
  have hbT := g.mk_mem_innerBondsIn_enlargeSites one_le_two (mem_bondsIn.1 hb).1 b.1
  rw [FlowBase.pairFrame_p, FlowBase.movedForms_p_of_mem (innerBondsIn_mono hTY hbT),
    PairOn.toForm_of_mem _ (innerBondsIn_subset_bondsIn _ hbT), ← Ds2_congr _ hc _ hbT,
    ← D0_congr _ hc _ (innerBondsIn_subset_bondsIn _ hbT)]
  rfl

namespace Label.AreSmallOld

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y : Finset (C.pi n ℓ.ord_le).Idx} {Zr : MinimiserCentre G C.toScales}
  {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)} {Cfl Cl e t τ₀ : ℝ} {B : FlowBase N C.toScales}
  {𝔄 y₃ : Form1 N C.size} {A : ℓ.ChainArguments N}
  {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The setting of the new sequence and the domain `Y₃`, the union of the cubes of `Y`. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- The reference field on the bonds of `Y₃^∼`, continued by `1`. -/
local notation "U₃" => GField.toConfig (SupportField.extend 1
  (SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)))

omit [NeZero N] [CompactSpace G.carrier] in
/-- **Far from the complement of `Y₃` the localised sequence has the units of the new sequence**
(Core, `def:localised-sequence`, the proof of `lem:first-frame-admissible`): at the sites at a
distance of more than `(4M_c + 2)a_n` from the complement. -/
theorem sc_firstSetting_eq_of_forall_lt_dinf {𝔟 : BoundaryParams C G} {Y₃ : Finset (Site C.size)}
    {x : Site C.size} (hx : ∀ z ∉ Y₃, (4 * C.L ^ 𝔟.eMc + 2) * C.L ^ n < dinf z x) :
    (h𝒳.firstSetting 𝔟 hL Y₃).D'.toDomSeq.sc x = (h𝒳.firstSetting 𝔟 hL Y₃).D.toDomSeq.sc x :=
  DomainSeq.sc_eq_of_mem_Ω_iff ((h𝒳.chainNewSeq hL).mem_localisedSeq_Ω_iff_of_forall_lt_dinf hL
    𝔟.M₁_le 𝔟.eMc_add_two_le h𝒳.chainNewSeq_Ω_succ 𝔟.eMc_le_eM le_rfl hx)

/-- **The frame of the first configuration is admissible** (Core `lem:first-frame-admissible`(iii)),
for the outer part of the cut sequence, the sequence of the second field.  Let the reference field
have the constant `t` and the base over it the constant `τ₀`, let the forms `F₀` of the current of
the base have five numbers of at most `γ₀` on `Y₃` in the units of the new sequence, and let
`N(𝔶₃; x) ≤ ν₃` and `[𝔶₃]_β(x) ≤ ν₃` at the sites of `Y₃` at a distance of more than
`(4M_c + 2)a_n` from its complement, with `t + τ₀ + ν₃ ≤ c₂₆ = (512L²√N)⁻¹`.  If the families of the
field admit arguments with the constants `t`, `5(ν₃ + τ₀)` and `γ₀ + C₂₆ν₃`, `C₂₆ = 5125N`, then the
function of the second field is defined at the pair `(W₃, J(W₃))` in the frame of the first
configuration, for all parameters on the cubes of `Y₃⁻`.  The lemma which is left is
`lem:argument-admissible`(ii), as `ArgumentNumbers.Supplies`. -/
theorem IsFirstConfig.isCubeFieldDefined_second [ConnectedSpace G.carrier]
    (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hU : IsReferenceField 𝔖₃ 𝔫.cubeTest.hG t (SupportField.restrict (𝔖₃).X Z.base))
    (hB : (𝔖₃).IsFlowBase 𝔫.cubeTest.hG ν (SupportField.restrict _ Z.base) Zr τ₀ B)
    (hF : h𝒳.IsFirstConfig hL 𝔫 ν Y Z Wp Cfl Cl e B 𝔄 A y₃ k₃)
    {K : ArgumentNumbers} {hG : G.LieInput} (hK : K.Supplies hG C.L) {κ β γ₀ ν₃ : ℝ} {w : ℕ}
    {hw : w ≤ 𝔫.toBoundaryParams.eMc}
    {E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].toSeqDom hG C.eM n κ}
    (hE : K.AdmitsArguments outerSeq[h𝒳, hL, 𝔫.toBoundaryParams] E β t (5 * (ν₃ + τ₀))
      (γ₀ + 5125 * N * ν₃))
    (h26 : 512 * (C.L : ℝ) ^ 2 * Real.sqrt N * (t + τ₀ + ν₃) ≤ 1)
    {F₀ : SecondEntryForms N C.size}
    (hF₀ : F₀.IsFormOf G (C.spacing 0 : ℂ) U₃ ((C.pi n ℓ.ord_le).unionSites Y)
      fun b ↦ current (C.spacing 0 : ℂ) hG B.config b.1.1 b.1.2)
    (hs₀ : F₀.IsOfUnitSizeOn (h𝒳.chainNewSeq hL) U₃ ((C.pi n ℓ.ord_le).unionSites Y) β γ₀)
    (hy : ∀ x, (∀ z ∉ (C.pi n ℓ.ord_le).unionSites Y,
      (4 * C.L ^ 𝔫.toBoundaryParams.eMc + 2) * C.L ^ n < dinf z x) →
        unitNorm U₃ y₃ ((h𝒳.chainNewSeq hL).spacingAt x) x ≤ ν₃ ∧ (𝔖₃).unitHolder β U₃ y₃ x ≤ ν₃)
    {s₂ : (C.pi n ℓ.ord_le).Idx → ℂ}
    (hs : CubeSystem.IsCubeParameters κ (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y)
      (Cubes.shrink 1 Y) s₂) :
    outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₂
      (B.pairFrame y₃ k₃ (B.movedForms hG U₃ y₃ F₀ ((C.pi n ℓ.ord_le).unionSites Y)))
        (Cubes.shrink 1 Y) := by
  have hen : 𝔫.toBoundaryParams.eMc + n ≤ C.mT + C.k :=
    CubeSystem.le_of_le_k ℓ.ord_le 𝔫.toBoundaryParams.eMc_le_eM
  have hsub := CubeGrid.enlargeSites_unionSites_subset_iff.2 (subset_refl (Cubes.shrink 1 Y))
  have hfar {x : Site C.size} (hx : x ∈ (C.grid (𝔫.toBoundaryParams.eMc + n) hen).enlargeSites 2
      ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y))) (z : Site C.size)
      (hz : z ∉ (C.pi n ℓ.ord_le).unionSites Y) :=
    CubeSystem.lt_dinf_of_mem_enlargeSites_grid hL 𝔫.toBoundaryParams.eMc_add_two_le hsub hen hx hz
  have hRM : C.L ≤ 27 * C.L ^ C.eM := by
    have h := Nat.le_self_pow (n := C.eM)
      (by have := 𝔫.toBoundaryParams.eMc_add_two_le; omega) C.L
    omega
  refine hK.isCubeFieldDefined_pairFrame hB.isBaseRep hRM hU.mem_regularFields h26 hF.form_mem
    hF₀ hs₀ hen hE 𝔫.toBoundaryParams.eMc_le_eM hs
    (h𝒳.chainFieldCentre_subset.trans (labelFieldCentre_subset_shrink hY)) (fun j x hx ↦
      h𝒳.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL 𝔫.toBoundaryParams.M₁_le
        𝔫.toBoundaryParams.eMc_add_two_le _ (mem_inter.1 hx).1) (fun x hx x' hd ↦ ?_)
    (fun x hx ↦ hy x (hfar hx)) k₃
  by_contra hx'
  have h₁ := hfar hx x' hx'
  have h₂ := (dinf_comm x' x).trans_le ((dinf_le_d1 x x').trans hd)
  have h₃ : C.L ^ (h𝒳.chainNewSeq hL).toDomSeq.sc x ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos
    ((h𝒳.chainNewSeq hL).sc_le_of_notMem (by simp [chainNewSeq_Ω_succ]))
  have h₄ : C.L ^ n ≤ (4 * C.L ^ 𝔫.toBoundaryParams.eMc + 2) * C.L ^ n :=
    Nat.le_mul_of_pos_left _ (by omega)
  exact absurd (h₁.trans_le (h₂.trans (h₃.trans h₄))) (lt_irrefl _)

/-- **The frame of the first configuration is admissible** (Core `lem:first-frame-admissible`(iii)),
with the bounds of `𝔶₃` which the first configuration has: `N(𝔶₃; x)` and the modulus with the
exponent `(1 + β_d)/2` are at most `K₁ς₃`, so `ν₃ = K₁ς₃`. -/
theorem IsFirstOutput.isCubeFieldDefined_second [ConnectedSpace G.carrier]
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s K₁ ϑ ς : ℝ}
    {Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    (hF : h𝒳.IsFirstOutput hL 𝔫 R s ν Y Y₂ z Zr Z Wp Cfl Cl e K₁ ϑ τ₀ ς B 𝔄 A h₀ y₃ k₃)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hU : IsReferenceField 𝔖₃ 𝔫.cubeTest.hG t (SupportField.restrict (𝔖₃).X Z.base))
    {K : ArgumentNumbers} {hG : G.LieInput} (hK : K.Supplies hG C.L) {κ β γ₀ : ℝ} {w : ℕ}
    {hw : w ≤ 𝔫.toBoundaryParams.eMc}
    {E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].toSeqDom hG C.eM n κ}
    (hβ₀ : 0 ≤ β) (hβ : β ≤ (1 + ν.βd) / 2)
    (hE : K.AdmitsArguments outerSeq[h𝒳, hL, 𝔫.toBoundaryParams] E β t (5 * (K₁ * ς + τ₀))
      (γ₀ + 5125 * N * (K₁ * ς)))
    (h26 : 512 * (C.L : ℝ) ^ 2 * Real.sqrt N * (t + τ₀ + K₁ * ς) ≤ 1)
    {F₀ : SecondEntryForms N C.size}
    (hF₀ : F₀.IsFormOf G (C.spacing 0 : ℂ) U₃ ((C.pi n ℓ.ord_le).unionSites Y)
      fun b ↦ current (C.spacing 0 : ℂ) hG B.config b.1.1 b.1.2)
    (hs₀ : F₀.IsOfUnitSizeOn (h𝒳.chainNewSeq hL) U₃ ((C.pi n ℓ.ord_le).unionSites Y) β γ₀)
    {s₂ : (C.pi n ℓ.ord_le).Idx → ℂ}
    (hs : CubeSystem.IsCubeParameters κ (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y)
      (Cubes.shrink 1 Y) s₂) :
    outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₂
      (B.pairFrame y₃ k₃ (B.movedForms hG U₃ y₃ F₀ ((C.pi n ℓ.ord_le).unionSites Y)))
        (Cubes.shrink 1 Y) := by
  refine hF.isFirstConfig.isCubeFieldDefined_second hY hU hF.isFlowBase hK hE h26 hF₀ hs₀
    (fun x hx ↦ ?_) hs
  have hxY : x ∈ (C.pi n ℓ.ord_le).unionSites Y := by
    by_contra h
    have h := hx x h
    rw [dinf_self] at h
    exact Nat.not_lt_zero _ h
  have h := hF.isFirstFrame.isFormBoundAt x hxY
  exact ⟨h.1, h.unitHolder_le_of_sc_eq hβ₀ hβ (sc_firstSetting_eq_of_forall_lt_dinf hx)⟩

end Label.AreSmallOld

end CoreLean.WilsonLoop
