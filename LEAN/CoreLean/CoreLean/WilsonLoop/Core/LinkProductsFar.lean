module

public import CoreLean.WilsonLoop.Core.LinkProducts
public import CoreLean.WilsonLoop.GaugeGroup.SpecialUnitary

/-!
# The moves of a link at the bonds far from its domain

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:chain-link` and `lem:collar-flow`: the forms
are given on the bonds of `Y'^∼`, and the hypotheses `eq:link-smallness` and `eq:flow-sources` bound
them at the sites of `Y'^+`, those within `a₀` of `Y'`.  At a bond of `Y'^∼` farther from `Y'` they
are arbitrary elements of `𝔤^c`.  The identity `e^{ia₀𝒜} = e^{ia₀χ𝐇}e^{ia₀𝒜°}e^{ia₀𝔄}` "on every
bond" then asks that a product of two exponentials of `𝔤^c` be an exponential of `𝔤^c`, which fails
for `SU(2)`.  So the lemmata need the smallness of the forms on `Y'^∼`, as in
`LocalisedSetting.IsProductLinkMap`.

## Main statements

* `LocalisedSetting.IsChainLinkMap.exists_expU_eq_mul`: if there are maps with the conclusions of
  `lem:chain-link` at all admissible data, and `Y°^∼` has a bond far from `Y'`, then a product of
  two exponentials of `𝔤^c` is an exponential of `𝔤^c`.
* `LocalisedSetting.IsCollarFlow.exists_expU_eq_mul`: the same product for the field `𝒜` and the
  form `𝐒₀` of the base in `lem:collar-flow`, at a bond of `Y'^∼` which is not a bond of `Y'`.
* `LocalisedSetting.isFarBond_of_lt_dinf`: the bonds of `Y°^∼` at a distance greater than `2` from
  `Y°` are far.
* `GaugeGroup.exists_expU_mul_ne_specialUnitary_two`: this fails for `SU(2)`.
* `LocalisedSetting.not_hasChainLink_specialUnitary_two`: hence `LocalisedSetting.HasChainLink`
  fails for `SU(2)`.

## References

* Core `lem:chain-link`, `lem:collar-flow`, `eq:link-smallness`, `eq:flow-sources`,
  `eq:unit-norms`, `eq:base`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

/-! ### A product of two exponentials of `𝔰𝔩(2, ℂ)` -/

/-- **A product of two exponentials of `𝔤^c` need not be an exponential of `𝔤^c`**: for `SU(2)`, the
matrix `-(1 + E₁₂)` is one, and an `X` with `e^{iX} = -(1 + E₁₂)` commutes with `E₁₂`, so that it is
a multiple of `E₁₂` if its trace vanishes. -/
theorem GaugeGroup.exists_expU_mul_ne_specialUnitary_two :
    ∃ X₁ ∈ (GaugeGroup.specialUnitary 2).lieC, ∃ X₂ ∈ (GaugeGroup.specialUnitary 2).lieC,
      ∀ X ∈ (GaugeGroup.specialUnitary 2).lieC,
        expU (Complex.I • X) ≠ expU (Complex.I • X₁) * expU (Complex.I • X₂) := by
  have hexp (c : ℂ) : NormedSpace.exp !![0, c; 0, 0] = !![1, c; 0, 1] := by
    have h2 : !![0, c; 0, 0] ^ 2 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two]
    simp only [NormedSpace.exp_eq_tsum ℂ]
    rw [tsum_eq_sum (s := range 2) fun k hk ↦ by
      rw [pow_eq_zero_of_le (not_lt.1 (mem_range.not.1 hk)) h2, smul_zero]]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Finset.sum_range_succ]
  refine ⟨Matrix.diagonal ![(Real.pi : ℂ), -Real.pi], ?_, !![0, -Complex.I; 0, 0], ?_,
    fun X hX h ↦ ?_⟩
  · simp [GaugeGroup.mem_lieC_specialUnitary]
  · simp [GaugeGroup.mem_lieC_specialUnitary, Matrix.trace_fin_two]
  have h' : NormedSpace.exp (Complex.I • X) = !![-1, -1; 0, -1] := by
    have e₁ : Complex.I • Matrix.diagonal ![(Real.pi : ℂ), -Real.pi] =
        Matrix.diagonal ![Real.pi * Complex.I, -(Real.pi * Complex.I)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
    have e₂ : Complex.I • !![0, -Complex.I; 0, 0] = !![0, 1; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have := congrArg Units.val h
    rw [Units.val_mul, expU_val, expU_val, expU_val, e₁, e₂, hexp, Matrix.exp_diagonal] at this
    rw [this]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.exp_neg]
  have hc : X * !![-1, -1; 0, -1] = !![-1, -1; 0, -1] * X :=
    h' ▸ (((Commute.refl X).smul_right Complex.I).exp_right).eq
  have ht : X 0 0 + X 1 1 = 0 := by
    simpa [Matrix.trace_fin_two] using GaugeGroup.mem_lieC_specialUnitary.1 hX
  have h₁₀ : X 1 0 = 0 := by
    have := congrFun (congrFun hc 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h₀₀ : X 0 0 = X 1 1 := by
    have := congrFun (congrFun hc 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    linear_combination -this
  have hX' : Complex.I • X = !![0, Complex.I * X 0 1; 0, 0] := by
    have h₀ : X 0 0 = 0 := by linear_combination (ht + h₀₀) / 2
    have h₁ : X 1 1 = 0 := h₀₀ ▸ h₀
    ext i j; fin_cases i <;> fin_cases j <;> simp [h₀, h₁, h₁₀]
  have := congrFun (congrFun h' 0) 0
  rw [hX', hexp] at this
  norm_num at this

namespace WilsonLoop.LocalisedSetting

open LatticeKappa SmallFieldBlocks

variable {N : ℕ} [NeZero N] {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {n : ℕ} {Y₀ : Finset (Site S.size)}
  {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {ν : FlowNumbers} {ϑcol ϑf ϑ Cl τ₀ t : ℝ} {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S}
  {b : Fin 4 × Site S.size}

/-- **A bond of `Y'^∼` whose field no norm of `lem:chain-link` reads** (Core, `eq:unit-norms`): it
starts neither at a site of `Y'^+` nor at a forward neighbour of one, and has no end in `S_∂`. -/
structure IsFarBond (𝔖 : LocalisedSetting he R he' R') (n : ℕ) (Y₀ : Finset (Site S.size))
    (b : Fin 4 × Site S.size) : Prop where
  mem : b ∈ bondsIn 𝔖.X
  notMem : b.2 ∉ 𝔖.plusSites
  ne_add : ∀ y ∈ 𝔖.plusSites, ∀ κ, y + unit _ κ ≠ b.2
  notMem_boundary : b.2 ∉ 𝔖.boundarySites n Y₀
  add_notMem_boundary : b.2 + unit _ b.1 ∉ 𝔖.boundarySites n Y₀

omit [NeZero N] [NeZero R] [NeZero R'] in
/-- A bond of `Y°^∼` which starts at a distance greater than `2` from `Y° ⊇ Y'` is far.  In the
setting of `lem:chain-link` the cubes of `Y°^∼ ∖ Y°` have such bonds. -/
theorem isFarBond_of_lt_dinf (hY : 𝔖.Y ⊆ Y₀) (hb : b ∈ bondsIn 𝔖.X)
    (h : ∀ y ∈ Y₀, 2 < Blocks.dinf b.2 y) : 𝔖.IsFarBond n Y₀ b := by
  have hp {y} (hy : y ∈ 𝔖.plusSites) : ∃ x ∈ Y₀, Blocks.dinf y x ≤ 1 := by
    obtain ⟨x, hx, hxy⟩ := mem_siteNbhd.1 (mem_inter.1 hy).2
    exact ⟨x, hY hx, hxy⟩
  have hs {y} (hy : y ∈ 𝔖.boundarySites n Y₀) : ∃ x ∈ Y₀, Blocks.dinf y x ≤ 1 :=
    mem_siteNbhd.1 (mem_inter.1 (mem_inter.1 hy).1).2
  refine ⟨hb, fun hy ↦ ?_, fun y hy κ hyb ↦ ?_, fun hy ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨x, hx, hxy⟩ := hp hy
    exact absurd (h x hx) (by omega)
  · obtain ⟨x, hx, hxy⟩ := hp hy
    have h₁ := Blocks.dinf_triangle b.2 y x
    have h₂ := dinf_add_unit y κ
    rw [hyb] at h₂
    exact absurd (h x hx) (by omega)
  · obtain ⟨x, hx, hxy⟩ := hs hy
    exact absurd (h x hx) (by omega)
  · obtain ⟨x, hx, hxy⟩ := hs hy
    have h₁ := Blocks.dinf_triangle b.2 (b.2 + unit _ b.1) x
    have h₂ := dinf_add_unit b.2 b.1
    rw [Blocks.dinf_comm] at h₂
    exact absurd (h x hx) (by omega)

/-- The form with the value `M` at the bond `b` and zero at the others. -/
def bondForm (b : Fin 4 × Site S.size) (M : Matrix (Fin N) (Fin N) ℂ) : Form1 N S.size :=
  fun μ x ↦ if (μ, x) = b then M else 0

omit [NeZero N] [NeZero R] [CompactSpace G.carrier] in
/-- A form at a far bond does not enter the norms `n_c`. -/
theorem IsFarBond.weightedUnitNorm_bondForm (hb : 𝔖.IsFarBond n Y₀ b) {δ : ℝ}
    {V : Config N S.size} (M : Matrix (Fin N) (Fin N) ℂ) (x : Site S.size) :
    𝔖.weightedUnitNorm δ V (bondForm b M) x = 0 := by
  rw [weightedUnitNorm_congr_form (A' := 0), ← unitNormOn_plusSites, unitNormOn_zero]
  exact fun y hy μ ↦ ⟨ite_eq_right fun h : (μ, y) = b ↦ hb.notMem (h ▸ hy),
    fun κ ↦ ite_eq_right fun h : (μ, y + unit _ κ) = b ↦ hb.ne_add y hy κ (h ▸ rfl)⟩

/-- **The conclusions of `lem:chain-link` at all admissible data make the exponentials of `𝔤^c`
closed under products** (Core), if there is a bond of `Y°^∼` far from `Y'` and a base: at that bond
the forms `𝒜°` and `𝔄` are arbitrary. -/
theorem IsChainLinkMap.exists_expU_eq_mul {χ : Site S.size → ℝ}
    {A : LinkArgument N S → Form1 N S.size}
    {E : LinkArgument N S → LayerValues (Matrix (Fin N) (Fin N) ℂ) S}
    {υ : LinkArgument N S → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : 𝔖.IsChainLinkMap n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ A E υ) {B : FlowBase N S}
    (hB : 𝔖.IsFlowBase hG ν U Z τ₀ B) (hτ₀ : τ₀ ≤ ϑ) (hϑ : 0 ≤ ϑ) (hb : 𝔖.IsFarBond n Y₀ b)
    {X₁ X₂ : Matrix (Fin N) (Fin N) ℂ} (h₁ : X₁ ∈ G.lieC) (h₂ : X₂ ∈ G.lieC) :
    ∃ X ∈ G.lieC, expU (Complex.I • X) = expU (Complex.I • X₁) * expU (Complex.I • X₂) := by
  have h₀ : (S.spacing 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (S.spacing_pos 0).ne'
  have smul (c : ℂ) {M : Matrix (Fin N) (Fin N) ℂ} (hM : M ∈ G.lieC) : c • M ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem c hM
  have hform {M : Matrix (Fin N) (Fin N) ℂ} (hM : M ∈ G.lieC) (c : Fin 4 × Site S.size) :
      bondForm b M c.1 c.2 ∈ G.lieC := by
    unfold bondForm
    split_ifs
    exacts [hM, (G.lieCSubmodule hG).zero_mem]
  have hval (M : Matrix (Fin N) (Fin N) ℂ) : bondForm b M b.1 b.2 = M := ite_eq_left rfl
  have hJ : 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ 0 ⟨B, bondForm b ((S.spacing 0 : ℂ)⁻¹ • X₂),
      bondForm b ((S.spacing 0 : ℂ)⁻¹ • X₁), 0, fun _ _ _ ↦ 0⟩ :=
    { isFlowBase := hB
      fluctuation_mem := fun c _ ↦ hform (smul _ h₂) c
      inner_mem := fun c _ ↦ hform (smul _ h₁) c
      outer_mem := fun _ _ ↦ (G.lieCSubmodule hG).zero_mem
      exponent_mem := fun _ _ _ _ _ ↦ (G.lieCSubmodule hG).zero_mem
      inner_eq_zero := fun c _ hc ↦ ite_eq_right fun hcb ↦ by
        subst hcb
        exact hc.elim hb.notMem_boundary hb.add_notMem_boundary
      exponent_eq_zero := fun _ _ _ _ _ _ ↦ rfl
      exists_le := ⟨0, 0, by simp, fun x _ ↦ by
        rw [hb.weightedUnitNorm_bondForm, hb.weightedUnitNorm_bondForm, unitNormOn_zero]
        simp, le_rfl, fun _ _ _ _ _ ↦ by simp⟩ }
  have H := h.isChainLink τ₀ hτ₀ 0 hϑ _ hJ
  refine ⟨(S.spacing 0 : ℂ) • A _ b.1 b.2,
    smul _ (H.isFlowArgument.isFlowSource.move_mem b hb.mem), ?_⟩
  have he := H.expU_move b hb.mem
  simp only [hval, mul_smul, smul_inv_smul₀ h₀, Pi.zero_apply, smul_zero] at he
  rw [he]
  ext1
  simp

/-- **`LocalisedSetting.HasChainLink` fails for `SU(2)`** (Core, `lem:chain-link`), in every setting
with a bond of `Y°^∼` far from `Y'`, a reference field with a centre, a base and a cut-off.  So the
lemma holds there only if it has no admissible data, and it needs the smallness of the forms on
`Y°^∼`. -/
theorem not_hasChainLink_specialUnitary_two {r : ℝ}
    {hr : (GaugeGroup.specialUnitary 2).IsLogRadius r}
    {hG : (GaugeGroup.specialUnitary 2).LieInput}
    {U : SupportField (GaugeGroup.specialUnitary 2) 𝔖.X}
    {Z : MinimiserCentre (GaugeGroup.specialUnitary 2) S} {M₁ : ℕ}
    (hU : IsReferenceField 𝔖 hG t U) (ht : t ≤ ϑ)
    (hax : ∀ x ∈ 𝔖.X, ∀ m < 𝔖.D.toDomSeq.sc x,
      (TransportRule.mean S hr hG).chainStep hr (U.extend 1) m x = 1)
    (hZ : 𝔖.IsReferenceCentre hr hG ν U Z) {χ : Site S.size → ℝ}
    (hχ : 𝔖.IsBoundaryCutoff M₁ n Y₀ χ) {B : FlowBase 2 S} (hB : 𝔖.IsFlowBase hG ν U Z τ₀ B)
    (hτ₀ : τ₀ ≤ ϑ) (hϑ : 0 ≤ ϑ) (hb : 𝔖.IsFarBond n Y₀ b) :
    ¬ 𝔖.HasChainLink M₁ n Y₀ hr hG ν ϑcol ϑf ϑ Cl := fun h ↦ by
  obtain ⟨A, E, υ, H⟩ := h t ht U hU hax Z hZ χ hχ
  obtain ⟨X₁, h₁, X₂, h₂, hne⟩ := GaugeGroup.exists_expU_mul_ne_specialUnitary_two
  obtain ⟨X, hX, hXe⟩ := H.exists_expU_eq_mul hB hτ₀ hϑ hb h₁ h₂
  exact hne X hX hXe

omit [NeZero R] [CompactSpace G.carrier] in
/-- **The conclusions of `lem:collar-flow` at a bond of `Y'^∼` which is not a bond of `Y'`** (Core):
there `𝔶 = 𝒜`, and `e^{ia₀𝔶}W₀ = e^{ia₀𝐒}U` with `W₀ = e^{ia₀𝐒₀}U`, so that `e^{ia₀𝒜}e^{ia₀𝐒₀}` is
an exponential of `𝔤^c`.  The hypotheses of the lemma bound neither `𝒜` nor `𝐒₀` at the bonds far
from `Y'`. -/
theorem IsCollarFlow.exists_expU_eq_mul {Cfl cg : ℝ} {Cβ : ℝ → ℝ} {I : FlowArgument N S}
    {y : Form1 N S.size} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ I y g)
    (hB : 𝔖.IsFlowBase hG ν U Z τ₀ I.toFlowBase) (hb : b ∈ bondsIn 𝔖.X) (hbY : b ∉ bondsIn 𝔖.Y) :
    ∃ X ∈ G.lieC, expU ((Complex.I * (S.spacing 0 : ℂ)) • X) =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • I.move b.1 b.2) *
        expU ((Complex.I * (S.spacing 0 : ℂ)) • I.form b.1 b.2) := by
  obtain ⟨A, hA, he, -⟩ := h.exists_form
  refine ⟨A b.1 b.2, hA b hb, ?_⟩
  have h₁ := he b hb
  have h₂ := hB.isBaseRep.eq b hb
  simp only [expMul] at h₁ h₂
  rw [h₂, h.form_eq b hb (absurd · hbY), ← mul_assoc] at h₁
  exact (mul_right_cancel h₁).symm

end WilsonLoop.LocalisedSetting

end CoreLean
