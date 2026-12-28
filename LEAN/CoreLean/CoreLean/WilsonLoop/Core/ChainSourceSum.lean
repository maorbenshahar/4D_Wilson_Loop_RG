module

public import CoreLean.WilsonLoop.Core.ChainFieldDecay
public import CoreLean.WilsonLoop.Core.ChainSecondNorm
public import CoreLean.WilsonLoop.Core.LinkSource

/-!
# The sources of a chain

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `eq:chain-sources`: the sum `𝔑(x)` of the sources
of the three links of a chain.  It bounds the data of every link, and it grows at most like the
weights of the suprema of every link, by the facts (a) and (b) of the proof of `prop:chain-excess`.
For one link with such a majorant `F` the sources `n_𝒜 + e_E` of the bounds `eq:flow` are at most a
multiple of `F`.

## Main definitions

* `LocalisedSetting.fieldSource`: the supremum `n^β_c(x)` of `eq:flow-holder-sources`, formed with
  the distance of another sequence.
* `Label.AreSmallOld.chainSource`: the sum `𝔑(x)`, term by term.
* `LocalisedSetting.IsSourceMajorant`: a function which bounds the data of a link and grows at most
  like the weights of its suprema.

## Main statements

* `LocalisedSetting.IsChainLink.source_le`: the sources of a link with a majorant.
* `Label.AreSmallOld.isSourceMajorant_firstSetting`, `.isSourceMajorant_secondSetting`,
  `.isSourceMajorant_thirdSetting`: `𝔑` is a majorant for each of the three links.

## Implementation notes

**The suprema of `𝔑`.**  The suprema over `y` and over `c` in the last two terms of
`eq:chain-sources` run over the sites and the bonds of all three links, "each with its own field":
the summands are functions on all sites and bonds, continued by zero.

## References

* Core `eq:chain-sources`, `prop:chain-excess` (the proof, the facts (a) and (b) and "The sources of
  the links"), `eq:link-bounds`, `eq:flow`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid

variable {N : ℕ}

/-- The constant of the sources of one link: `2a + 4 + 2C_l`, for the constant `C_l` of
`lem:chain-link` and a bound `a` of the field `𝔄` before the link. -/
def linkSourceConst (Cl a : ℝ) : ℝ := 2 * a + 4 + 2 * Cl

theorem linkSourceConst_mono {Cl a b : ℝ} (h : a ≤ b) :
    linkSourceConst Cl a ≤ linkSourceConst Cl b := by unfold linkSourceConst; linarith

theorem le_linkSourceConst {Cl a : ℝ} (hCl : 0 ≤ Cl) (ha : 0 ≤ a) :
    a + 4 ≤ linkSourceConst Cl a := by
  unfold linkSourceConst; linarith

/-! ### The sources of one link -/

namespace LocalisedSetting

variable {S : Scales} {e e' e₁ : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {he₁ : e₁ ≤ S.mT}
  {R R' R₁ : ℕ} [NeZero R'] [NeZero R₁] (𝔖 : LocalisedSetting he R he' R')

/-- **`n^β_c(x) = sup_y e^{-½δ d(x, y)} (N(c; y) + [c]_β(y))`** (Core, `eq:flow-holder-sources` as
used in `eq:chain-sources`): the supremum over `Y'^+` with the units of the setting, formed with the
weighted distance `d` of a sequence `D₁`, that of the first link in a chain. -/
def fieldSource (D₁ : DomainSeq S e₁ he₁ R₁) (δ β : ℝ) (U : Config N S.size) (c : Form1 N S.size)
    (x : Site S.size) : ℝ :=
  D₁.decaySup (δ / 2) (· ∈ 𝔖.plusSites) id
    (fun y ↦ unitNorm U c (𝔖.D.spacingAt y) y + 𝔖.unitHolder β U c y) x

omit [NeZero R₁] in
theorem fieldSource_self (δ β : ℝ) (U : Config N S.size) (c : Form1 N S.size) (x : Site S.size) :
    𝔖.fieldSource 𝔖.D' δ β U c x = 𝔖.holderUnitNorm δ β U c x := rfl

/-- The numbers `N(𝐇; y)` at the sites of `S_∂`, continued by zero (Core, `eq:chain-sources`). -/
def boundarySource (n : ℕ) (Y₀ : Finset (Site S.size)) (U : Config N S.size) (c : Form1 N S.size)
    (y : Site S.size) : ℝ :=
  if y ∈ 𝔖.boundarySites n Y₀ then unitNorm U c (𝔖.D.spacingAt y) y else 0

/-- The numbers `‖E°(c)‖` at the bonds of the layers of the localised sequence in the domain,
continued by zero (Core, `eq:chain-sources`). -/
def exponentSource (E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S)
    (c : (i : Fin (S.k + 1)) × (Fin 4 × Site (S.cellNum i))) : ℝ :=
  if c.2 ∈ 𝔖.D'.layerBonds c.1 (Fin.is_le c.1) ∧ c.2 ∈ S.bondsWithin c.1 (Fin.is_le c.1) 𝔖.Y then
    ‖E c.1 c.2.1 c.2.2‖ else 0

variable {𝔖} {D₁ : DomainSeq S e₁ he₁ R₁} {n : ℕ} {Y₀ : Finset (Site S.size)}
  {U : Config N S.size} {c : Form1 N S.size} {δ β : ℝ} {x y : Site S.size}

omit [NeZero R'] in
theorem unitNorm_add_unitHolder_nonneg (y : Site S.size) :
    0 ≤ unitNorm U c (𝔖.D.spacingAt y) y + 𝔖.unitHolder β U c y :=
  add_nonneg (unitNorm_nonneg (𝔖.D.spacingAt_pos y).le) unitHolder_nonneg

omit [NeZero R'] in
theorem fieldSource_nonneg : 0 ≤ 𝔖.fieldSource D₁ δ β U c x :=
  DomainSeq.decaySup_nonneg unitNorm_add_unitHolder_nonneg

omit [NeZero R'] in
theorem add_unitHolder_le_fieldSource (hy : y ∈ 𝔖.plusSites) :
    unitNorm U c (𝔖.D.spacingAt y) y + 𝔖.unitHolder β U c y ≤ 𝔖.fieldSource D₁ δ β U c y :=
  DomainSeq.le_decaySup_self (P := (· ∈ _)) (p := id)
    (f := fun y ↦ unitNorm U c (𝔖.D.spacingAt y) y + 𝔖.unitHolder β U c y) hy

omit [NeZero R'] in
theorem unitNorm_le_fieldSource (hy : y ∈ 𝔖.plusSites) :
    unitNorm U c (𝔖.D.spacingAt y) y ≤ 𝔖.fieldSource D₁ δ β U c y :=
  (le_add_of_nonneg_right unitHolder_nonneg).trans (𝔖.add_unitHolder_le_fieldSource hy)

omit [NeZero R'] in
theorem boundarySource_nonneg (y : Site S.size) : 0 ≤ 𝔖.boundarySource n Y₀ U c y := by
  unfold boundarySource
  split_ifs
  exacts [unitNorm_nonneg (𝔖.D.spacingAt_pos y).le, le_rfl]

omit [NeZero R'] in
theorem unitNorm_eq_boundarySource (hy : y ∈ 𝔖.boundarySites n Y₀) :
    unitNorm U c (𝔖.D.spacingAt y) y = 𝔖.boundarySource n Y₀ U c y :=
  (ite_eq_left hy).symm

omit [NeZero R'] in
theorem norm_eq_exponentSource {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S} {i : ℕ}
    {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ 𝔖.D'.layerBonds i hi)
    (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) :
    ‖E i b.1 b.2‖ = 𝔖.exponentSource E ⟨⟨i, Nat.lt_succ_of_le hi⟩, b⟩ :=
  (ite_eq_left ⟨hb, hbY⟩).symm

omit [NeZero R'] in
theorem exponentSource_nonneg {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S}
    (c : (i : Fin (S.k + 1)) × (Fin 4 × Site (S.cellNum i))) : 0 ≤ 𝔖.exponentSource E c := by
  unfold exponentSource
  split_ifs
  exacts [norm_nonneg _, le_rfl]

variable (𝔖) in
/-- **A majorant of the data of a link**: a function `F ≥ 0` on the sites which grows at most like
the weights of the suprema of the link, `e^{-δ d'(x, y)}F(y) ≤ F(x)`, with `N(𝔄; y) ≤ aF(y)` and
`N(𝒜°; y) ≤ F(y)` at the sites of `Y'^+`, `N(𝐇; y) ≤ F(y)` at those of `S_∂`, and
`‖E°(c)‖ ≤ F(c_-)`.  The sum `𝔑` of `eq:chain-sources` is one for each of the three links, by the
facts (a) and (b) of the proof of `prop:chain-excess`. -/
structure IsSourceMajorant (n : ℕ) (Y₀ : Finset (Site S.size)) (δ : ℝ) (U : Config N S.size)
    (J : LinkArgument N S) (a : ℝ) (F : Site S.size → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ F x
  exp_mul_le : ∀ x y, Real.exp (-δ * 𝔖.D'.siteDist x y) * F y ≤ F x
  fluctuation_le : ∀ y ∈ 𝔖.plusSites, unitNorm U J.fluctuation (𝔖.D.spacingAt y) y ≤ a * F y
  inner_le : ∀ y ∈ 𝔖.plusSites, unitNorm U J.inner (𝔖.D.spacingAt y) y ≤ F y
  outer_le : ∀ y ∈ 𝔖.boundarySites n Y₀, unitNorm U J.outer (𝔖.D.spacingAt y) y ≤ F y
  exponent_le : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
    ‖J.exponent i b.1 b.2‖ ≤ F ((S.cells i hi).centre b.2)

variable [NeZero N] [NeZero R] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers}

/-- **The sources of a link** (Core, the proof of `prop:chain-excess`, "The sources of the links"):
`n_𝒜(x) + e_E(x) ≤ (2a + 4 + 2C_l) F(x)` for a majorant `F` of the data of the link, from
`eq:link-bounds`. -/
theorem IsChainLink.source_le {ϑcol ϑf ϑ Cl τ₀ s a : ℝ} {U : SupportField G 𝔖.X}
    {Z : MinimiserCentre G S} {χ : Site S.size → ℝ} {J : LinkArgument N S} {A : Form1 N S.size}
    {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S} {υ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {F : Site S.size → ℝ}
    (h : 𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ τ₀ s J A E υ) (hCl : 0 ≤ Cl) (ha : 0 ≤ a)
    (hF : 𝔖.IsSourceMajorant n Y₀ ν.rate (U.extend 1).toConfig J a F) (hx : x ∈ 𝔖.Y) :
    𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig A x + 𝔖.dataNorm ν.rate E x ≤
      linkSourceConst Cl a * F x := by
  -- a term of a supremum, with a bound of its value by the majorant
  have key {t b : ℝ} (hb : 0 ≤ b) {y : Site S.size} (ht : t ≤ b * F y) :
      Real.exp (-ν.rate * 𝔖.D'.siteDist x y) * t ≤ b * F x := by
    refine (mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hF.exp_mul_le x y) hb
  have hF₀ := hF.nonneg x
  have h₁ : 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.fluctuation x ≤ a * F x :=
    (weightedUnitNorm_le_iff (by positivity)).2 fun y hy ↦ key ha (hF.fluctuation_le y hy)
  have h₂ : 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.inner x ≤ 1 * F x :=
    (weightedUnitNorm_le_iff (by positivity)).2 fun y hy ↦
      key zero_le_one (by simpa using hF.inner_le y hy)
  have h₃ : 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer x ≤ 1 * F x :=
    (unitNormOn_le_iff (by positivity)).2 fun y hy ↦
      key zero_le_one (by simpa using hF.outer_le y hy)
  have h₄ : 𝔖.dataNorm ν.rate J.exponent x ≤ 1 * F x :=
    (dataNorm_le_iff (by positivity)).2 fun i hi b hb hbY ↦
      key zero_le_one (by simpa using hF.exponent_le i hi b hb hbY)
  have h₅ := mul_le_mul_of_nonneg_left h₃ hCl
  have h₆ := h.weightedUnitNorm_le x hx
  have h₇ := h.dataNorm_le x hx
  unfold linkSourceConst
  linarith

end LocalisedSetting

/-! ### The sum of the sources of a chain -/

namespace Label.AreSmallOld

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (ν : FlowNumbers) (Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx) (Z : ℓ.ChainCentre G)

/-- The setting of the first link. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃)

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- The setting of the third link. -/
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁)

/-- The restriction of the reference field to `Y₃^∼`. -/
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)

/-- The restriction of the reference field to `Y₂^∼`. -/
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)

/-- The restriction of the reference field to `Y₁^∼`. -/
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)

omit [CompactSpace G.carrier] in
/-- **The sum `𝔑(x)` of the sources of a chain** (Core, `eq:chain-sources`), for the data `J₃`,
`J₂`, `J₁` of `lem:chain-link` of the three links and the cut-offs `χ₃`, `χ₂`, `χ₁` at the
boundaries of their domains.  With the names of the Core `𝔄`, `𝐇₃`, `E°₃` are the fields
`fluctuation`, `outer`, `exponent` of `J₃`; `𝒜°`, `𝐇'₂`, `E°₂` are `inner`, `outer`, `exponent` of
`J₂`; and `𝒜°₁`, `𝐇'₁`, `E°₁` those of `J₁`.  The form `𝒜°` of the first link is zero, and `𝔶₃` and
`𝔶₂`, the fields `fluctuation` of `J₂` and `J₁`, do not enter.  Every supremum has the weighted
distance of the first link and the rate `½δ_⋆`, and the units of the link of its field. -/
def chainSource (χ₁ χ₂ χ₃ : Site C.size → ℝ) (J₁ J₂ J₃ : LinkArgument N C.toScales)
    (x : Site C.size) : ℝ :=
  (𝔖₃).D'.decaySup (ν.rate / 2) (· ∈ (𝔖₃).plusSites) id
      (fun y ↦ unitNorm ((U₃).extend 1).toConfig J₃.fluctuation ((𝔖₃).D.spacingAt y) y) x +
    (𝔖₃).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₃).extend 1).toConfig
      (scaleForm (fun z ↦ (χ₃ z : ℂ)) J₃.outer) x +
    (𝔖₂).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₂).extend 1).toConfig
      (scaleForm (fun z ↦ (χ₂ z : ℂ)) J₂.outer) x +
    (𝔖₁).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₁).extend 1).toConfig
      (scaleForm (fun z ↦ (χ₁ z : ℂ)) J₁.outer) x +
    (𝔖₂).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₂).extend 1).toConfig J₂.inner x +
    (𝔖₁).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₁).extend 1).toConfig J₁.inner x +
    (𝔖₃).D'.decaySup (ν.rate / 2) (fun _ ↦ True) id
      (fun y ↦ (𝔖₃).boundarySource n ((C.pi n ℓ.ord_le).unionSites Y₃)
          ((U₃).extend 1).toConfig J₃.outer y +
        (𝔖₂).boundarySource n ((C.pi n ℓ.ord_le).unionSites Y₂)
          ((U₂).extend 1).toConfig J₂.outer y +
        (𝔖₁).boundarySource n ((C.pi n ℓ.ord_le).unionSites Y₁)
          ((U₁).extend 1).toConfig J₁.outer y) x +
    (𝔖₃).D'.decaySup (ν.rate / 2) (fun _ ↦ True)
      (fun c : (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i)) ↦
        (C.cells c.1 (Fin.is_le c.1)).centre c.2.2)
      (fun c ↦ (𝔖₃).exponentSource J₃.exponent c + (𝔖₂).exponentSource J₂.exponent c +
        (𝔖₁).exponentSource J₁.exponent c) x

variable {h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z} {χ₁ χ₂ χ₃ : Site C.size → ℝ}
  {J₁ J₂ J₃ : LinkArgument N C.toScales}

local notation "𝔑" => chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃

omit [CompactSpace G.carrier] [NeZero N] in
/-- Every summand of `𝔑(x)` is nonnegative and grows at most like its weights (Core, the fact (b) of
the proof of `prop:chain-excess`), so that `𝔑` is, and it bounds each summand. -/
theorem exp_mul_chainSource_le (hδ : 0 ≤ ν.rate) (x y : Site C.size) :
    Real.exp (-(ν.rate / 2) * (𝔖₃).D'.siteDist x y) * 𝔑 y ≤ 𝔑 x := by
  have hδ' : 0 ≤ ν.rate / 2 := by linarith
  have h₁ {ι : Type} [Finite ι] {P : ι → Prop} {p : ι → Site C.size} {f : ι → ℝ}
      (hf : ∀ i, 0 ≤ f i) :=
    DomainSeq.exp_mul_decaySup_le (D := (𝔖₃).D') (P := P) (p := p) hδ' hf x y
  unfold chainSource LocalisedSetting.fieldSource
  simp only [mul_add]
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_)
    ?_) ?_) ?_) ?_) ?_) ?_ <;> apply h₁
  · exact fun y ↦ unitNorm_nonneg (DomainSeq.spacingAt_pos _ y).le
  iterate 5 exact LocalisedSetting.unitNorm_add_unitHolder_nonneg
  · exact fun y ↦ add_nonneg (add_nonneg (LocalisedSetting.boundarySource_nonneg y)
      (LocalisedSetting.boundarySource_nonneg y)) (LocalisedSetting.boundarySource_nonneg y)
  · exact fun c ↦ add_nonneg (add_nonneg (LocalisedSetting.exponentSource_nonneg c)
      (LocalisedSetting.exponentSource_nonneg c)) (LocalisedSetting.exponentSource_nonneg c)

omit [CompactSpace G.carrier] [NeZero N] in
/-- The eight summands of `𝔑(y)` are nonnegative. -/
private theorem summands_nonneg (y : Site C.size) :
    0 ≤ (𝔖₃).D'.decaySup (ν.rate / 2) (· ∈ (𝔖₃).plusSites) id
      (fun z ↦ unitNorm ((U₃).extend 1).toConfig J₃.fluctuation ((𝔖₃).D.spacingAt z) z) y ∧
    0 ≤ (𝔖₃).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₃).extend 1).toConfig
      (scaleForm (fun z ↦ (χ₃ z : ℂ)) J₃.outer) y ∧
    0 ≤ (𝔖₂).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₂).extend 1).toConfig
      (scaleForm (fun z ↦ (χ₂ z : ℂ)) J₂.outer) y ∧
    0 ≤ (𝔖₁).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₁).extend 1).toConfig
      (scaleForm (fun z ↦ (χ₁ z : ℂ)) J₁.outer) y ∧
    0 ≤ (𝔖₂).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₂).extend 1).toConfig J₂.inner y ∧
    0 ≤ (𝔖₁).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₁).extend 1).toConfig J₁.inner y ∧
    0 ≤ (𝔖₃).D'.decaySup (ν.rate / 2) (fun _ ↦ True) id
      (fun z ↦ (𝔖₃).boundarySource n ((C.pi n ℓ.ord_le).unionSites Y₃)
          ((U₃).extend 1).toConfig J₃.outer z +
        (𝔖₂).boundarySource n ((C.pi n ℓ.ord_le).unionSites Y₂)
          ((U₂).extend 1).toConfig J₂.outer z +
        (𝔖₁).boundarySource n ((C.pi n ℓ.ord_le).unionSites Y₁)
          ((U₁).extend 1).toConfig J₁.outer z) y ∧
    0 ≤ (𝔖₃).D'.decaySup (ν.rate / 2) (fun _ ↦ True)
      (fun c : (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i)) ↦
        (C.cells c.1 (Fin.is_le c.1)).centre c.2.2)
      (fun c ↦ (𝔖₃).exponentSource J₃.exponent c + (𝔖₂).exponentSource J₂.exponent c +
        (𝔖₁).exponentSource J₁.exponent c) y := by
  have h₁ : ∀ z, 0 ≤ unitNorm ((U₃).extend 1).toConfig J₃.fluctuation ((𝔖₃).D.spacingAt z) z :=
    fun z ↦ unitNorm_nonneg (DomainSeq.spacingAt_pos _ z).le
  have h₂ (z : Site C.size) := add_nonneg (add_nonneg
    ((𝔖₃).boundarySource_nonneg (n := n) (Y₀ := (C.pi n ℓ.ord_le).unionSites Y₃)
      (U := ((U₃).extend 1).toConfig) (c := J₃.outer) z)
    ((𝔖₂).boundarySource_nonneg (n := n) (Y₀ := (C.pi n ℓ.ord_le).unionSites Y₂)
      (U := ((U₂).extend 1).toConfig) (c := J₂.outer) z))
    ((𝔖₁).boundarySource_nonneg (n := n) (Y₀ := (C.pi n ℓ.ord_le).unionSites Y₁)
      (U := ((U₁).extend 1).toConfig) (c := J₁.outer) z)
  have h₃ (c : (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i))) := add_nonneg (add_nonneg
    ((𝔖₃).exponentSource_nonneg (E := J₃.exponent) c)
    ((𝔖₂).exponentSource_nonneg (E := J₂.exponent) c))
    ((𝔖₁).exponentSource_nonneg (E := J₁.exponent) c)
  have a₁ := DomainSeq.decaySup_nonneg (D := (𝔖₃).D') (δ := ν.rate / 2)
    (P := (· ∈ (𝔖₃).plusSites)) (p := id) (x := y) h₁
  have a₂ := (𝔖₃).fieldSource_nonneg (D₁ := (𝔖₃).D') (δ := ν.rate) (β := ν.βd)
    (U := ((U₃).extend 1).toConfig) (c := scaleForm (fun z ↦ (χ₃ z : ℂ)) J₃.outer) (x := y)
  have a₃ := (𝔖₂).fieldSource_nonneg (D₁ := (𝔖₃).D') (δ := ν.rate) (β := ν.βd)
    (U := ((U₂).extend 1).toConfig) (c := scaleForm (fun z ↦ (χ₂ z : ℂ)) J₂.outer) (x := y)
  have a₄ := (𝔖₁).fieldSource_nonneg (D₁ := (𝔖₃).D') (δ := ν.rate) (β := ν.βd)
    (U := ((U₁).extend 1).toConfig) (c := scaleForm (fun z ↦ (χ₁ z : ℂ)) J₁.outer) (x := y)
  have a₅ := (𝔖₂).fieldSource_nonneg (D₁ := (𝔖₃).D') (δ := ν.rate) (β := ν.βd)
    (U := ((U₂).extend 1).toConfig) (c := J₂.inner) (x := y)
  have a₆ := (𝔖₁).fieldSource_nonneg (D₁ := (𝔖₃).D') (δ := ν.rate) (β := ν.βd)
    (U := ((U₁).extend 1).toConfig) (c := J₁.inner) (x := y)
  have a₇ := DomainSeq.decaySup_nonneg (D := (𝔖₃).D') (δ := ν.rate / 2) (P := fun _ ↦ True)
    (p := id) (x := y) h₂
  have a₈ := DomainSeq.decaySup_nonneg (D := (𝔖₃).D') (δ := ν.rate / 2) (P := fun _ ↦ True)
    (p := fun c : (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i)) ↦
      (C.cells c.1 (Fin.is_le c.1)).centre c.2.2) (x := y) h₃
  exact ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The sum `𝔑(x)` is nonnegative and at least each of its suprema** which are not formed with a
cut-off (Core, `eq:chain-sources`): `n'_𝔄(x)`, `n^β_{𝒜°}(x)`, `n^β_{𝒜°₁}(x)`, and the suprema of
the fields and of the functions `E°_i`. -/
theorem suprema_le_chainSource (y : Site C.size) :
    0 ≤ 𝔑 y ∧
    (𝔖₃).D'.decaySup (ν.rate / 2) (· ∈ (𝔖₃).plusSites) id
      (fun z ↦ unitNorm ((U₃).extend 1).toConfig J₃.fluctuation ((𝔖₃).D.spacingAt z) z) y ≤ 𝔑 y ∧
    (𝔖₂).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₂).extend 1).toConfig J₂.inner y ≤ 𝔑 y ∧
    (𝔖₁).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₁).extend 1).toConfig J₁.inner y ≤ 𝔑 y ∧
    (𝔖₃).D'.decaySup (ν.rate / 2) (fun _ ↦ True) id
      (fun z ↦ (𝔖₃).boundarySource n ((C.pi n ℓ.ord_le).unionSites Y₃)
          ((U₃).extend 1).toConfig J₃.outer z +
        (𝔖₂).boundarySource n ((C.pi n ℓ.ord_le).unionSites Y₂)
          ((U₂).extend 1).toConfig J₂.outer z +
        (𝔖₁).boundarySource n ((C.pi n ℓ.ord_le).unionSites Y₁)
          ((U₁).extend 1).toConfig J₁.outer z) y ≤ 𝔑 y ∧
    (𝔖₃).D'.decaySup (ν.rate / 2) (fun _ ↦ True)
      (fun c : (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i)) ↦
        (C.cells c.1 (Fin.is_le c.1)).centre c.2.2)
      (fun c ↦ (𝔖₃).exponentSource J₃.exponent c + (𝔖₂).exponentSource J₂.exponent c +
        (𝔖₁).exponentSource J₁.exponent c) y ≤ 𝔑 y := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := summands_nonneg (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫)
    (ν := ν) (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) (Z := Z) (χ₁ := χ₁) (χ₂ := χ₂) (χ₃ := χ₃) (J₁ := J₁)
    (J₂ := J₂) (J₃ := J₃) y
  unfold chainSource
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The terms of `𝔑` with a cut-off function** (Core, `eq:chain-sources`): the suprema
`n^β_{χ_i𝐇_i}(y)` of the three links are at most `𝔑(y)`. -/
theorem fieldSource_scaleForm_le_chainSource (y : Site C.size) :
    (𝔖₃).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₃).extend 1).toConfig
      (scaleForm (fun z ↦ (χ₃ z : ℂ)) J₃.outer) y ≤ 𝔑 y ∧
    (𝔖₂).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₂).extend 1).toConfig
      (scaleForm (fun z ↦ (χ₂ z : ℂ)) J₂.outer) y ≤ 𝔑 y ∧
    (𝔖₁).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₁).extend 1).toConfig
      (scaleForm (fun z ↦ (χ₁ z : ℂ)) J₁.outer) y ≤ 𝔑 y := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := summands_nonneg (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫)
    (ν := ν) (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) (Z := Z) (χ₁ := χ₁) (χ₂ := χ₂) (χ₃ := χ₃) (J₁ := J₁)
    (J₂ := J₂) (J₃ := J₃) y
  unfold chainSource
  refine ⟨?_, ?_, ?_⟩ <;> linarith

omit [CompactSpace G.carrier] [NeZero N] in
/-- Every summand of `𝔑(y)` is at least its term at `y`, with the weight `1`, and the other ones are
nonnegative. -/
private theorem terms_le_chainSource (y : Site C.size) :
    0 ≤ 𝔑 y ∧
    (y ∈ (𝔖₃).plusSites →
      unitNorm ((U₃).extend 1).toConfig J₃.fluctuation ((𝔖₃).D.spacingAt y) y ≤ 𝔑 y) ∧
    (y ∈ (𝔖₂).plusSites →
      unitNorm ((U₂).extend 1).toConfig J₂.inner ((𝔖₂).D.spacingAt y) y ≤ 𝔑 y) ∧
    (y ∈ (𝔖₁).plusSites →
      unitNorm ((U₁).extend 1).toConfig J₁.inner ((𝔖₁).D.spacingAt y) y ≤ 𝔑 y) ∧
    (𝔖₃).boundarySource n ((C.pi n ℓ.ord_le).unionSites Y₃) ((U₃).extend 1).toConfig J₃.outer y +
      (𝔖₂).boundarySource n ((C.pi n ℓ.ord_le).unionSites Y₂) ((U₂).extend 1).toConfig J₂.outer y +
      (𝔖₁).boundarySource n ((C.pi n ℓ.ord_le).unionSites Y₁) ((U₁).extend 1).toConfig J₁.outer y ≤
        𝔑 y ∧
    ∀ c : (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i)),
      (C.cells c.1 (Fin.is_le c.1)).centre c.2.2 = y →
      (𝔖₃).exponentSource J₃.exponent c + (𝔖₂).exponentSource J₂.exponent c +
        (𝔖₁).exponentSource J₁.exponent c ≤ 𝔑 y := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := suprema_le_chainSource (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫)
    (ν := ν) (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) (Z := Z) (χ₁ := χ₁) (χ₂ := χ₂) (χ₃ := χ₃) (J₁ := J₁)
    (J₂ := J₂) (J₃ := J₃) y
  refine ⟨h₀, fun hy ↦ (DomainSeq.le_decaySup_self (P := (· ∈ (𝔖₃).plusSites)) (p := id)
      (f := fun z ↦ unitNorm ((U₃).extend 1).toConfig J₃.fluctuation ((𝔖₃).D.spacingAt z) z)
      hy).trans h₁,
    fun hy ↦ ((𝔖₂).unitNorm_le_fieldSource hy).trans h₂,
    fun hy ↦ ((𝔖₁).unitNorm_le_fieldSource hy).trans h₃,
    (DomainSeq.le_decaySup_self (P := fun _ ↦ True) (p := id) trivial).trans h₄, ?_⟩
  rintro c rfl
  exact (DomainSeq.le_decaySup_self (P := fun _ ↦ True) (i := c)
    (p := fun c : (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i)) ↦
      (C.cells c.1 (Fin.is_le c.1)).centre c.2.2) trivial).trans h₅

omit [CompactSpace G.carrier] [NeZero N] in
theorem chainSource_nonneg (x : Site C.size) : 0 ≤ 𝔑 x := (terms_le_chainSource x).1

omit [CompactSpace G.carrier] [NeZero N] in
/-- **`𝔑` grows at most like the weights of the suprema of every link** (Core, the facts (a) and (b)
of the proof of `prop:chain-excess`): the weighted distance of a sequence with smaller domains is
not smaller, and the rate `δ_⋆` is at least `½δ_⋆`. -/
theorem exp_mul_chainSource_le_of_Ω_subset (hδ : 0 ≤ ν.rate) {e R : ℕ} {he : e ≤ C.mT} [NeZero R]
    {D : DomainSeq C.toScales e he R} (hD : ∀ i, D.Ω i ⊆ (𝔖₃).D'.Ω i) (x y : Site C.size) :
    Real.exp (-ν.rate * D.siteDist x y) * 𝔑 y ≤ 𝔑 x := by
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (chainSource_nonneg y)).trans
    (exp_mul_chainSource_le hδ x y)
  have h₁ := mul_le_mul_of_nonneg_left (DomainSeq.siteDist_le_of_Ω_subset hD x y) hδ
  have h₂ := mul_nonneg hδ (DomainSeq.siteDist_nonneg D x y)
  linarith

omit [CompactSpace G.carrier] [NeZero N] in
/-- `𝔑` is a majorant of the data of the first link, whose form `𝒜°` is zero. -/
theorem isSourceMajorant_firstSetting (hδ : 0 ≤ ν.rate) (hJ : J₃.inner = 0) :
    (𝔖₃).IsSourceMajorant n ((C.pi n ℓ.ord_le).unionSites Y₃) ν.rate ((U₃).extend 1).toConfig J₃ 1
      𝔑 where
  nonneg := chainSource_nonneg
  exp_mul_le := exp_mul_chainSource_le_of_Ω_subset hδ fun _ ↦ subset_rfl
  fluctuation_le y hy := by simpa using (terms_le_chainSource y).2.1 hy
  inner_le y _ := by rw [hJ, unitNorm_zero]; exact chainSource_nonneg y
  outer_le y hy := by
    have h := (terms_le_chainSource (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (ν := ν) (Y₁ := Y₁) (Y₂ := Y₂)
      (Y₃ := Y₃) (Z := Z) (χ₁ := χ₁) (χ₂ := χ₂) (χ₃ := χ₃) (J₁ := J₁) (J₂ := J₂)
      (J₃ := J₃) y).2.2.2.2.1
    refine le_trans ?_ h
    rw [LocalisedSetting.unitNorm_eq_boundarySource hy, add_assoc]
    exact le_add_of_nonneg_right (add_nonneg (LocalisedSetting.boundarySource_nonneg y)
      (LocalisedSetting.boundarySource_nonneg y))
  exponent_le i hi b hb hbY := by
    refine le_trans ?_ ((terms_le_chainSource _).2.2.2.2.2 ⟨⟨i, Nat.lt_succ_of_le hi⟩, b⟩ rfl)
    rw [LocalisedSetting.norm_eq_exponentSource hb hbY, add_assoc]
    exact le_add_of_nonneg_right (add_nonneg (LocalisedSetting.exponentSource_nonneg _)
      (LocalisedSetting.exponentSource_nonneg _))

omit [CompactSpace G.carrier] [NeZero N] in
/-- `𝔑` is a majorant of the data of the second link, with a bound of the field before the link. -/
theorem isSourceMajorant_secondSetting (hδ : 0 ≤ ν.rate)
    (hY : (C.pi n ℓ.ord_le).unionSites Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites Y₃) {a : ℝ}
    (ha : ∀ y ∈ (𝔖₂).plusSites,
      unitNorm ((U₂).extend 1).toConfig J₂.fluctuation ((𝔖₂).D.spacingAt y) y ≤ a * 𝔑 y) :
    (𝔖₂).IsSourceMajorant n ((C.pi n ℓ.ord_le).unionSites Y₂) ν.rate ((U₂).extend 1).toConfig J₂ a
      𝔑 where
  nonneg := chainSource_nonneg
  exp_mul_le := exp_mul_chainSource_le_of_Ω_subset hδ (outerSeqOn_Ω_subset_newSeqOn_Ω hY)
  fluctuation_le := ha
  inner_le y hy := (terms_le_chainSource y).2.2.1 hy
  outer_le y hy := by
    refine le_trans ?_ (terms_le_chainSource y).2.2.2.2.1
    rw [LocalisedSetting.unitNorm_eq_boundarySource hy, add_right_comm]
    exact le_add_of_nonneg_left (add_nonneg (LocalisedSetting.boundarySource_nonneg y)
      (LocalisedSetting.boundarySource_nonneg y))
  exponent_le i hi b hb hbY := by
    refine le_trans ?_ ((terms_le_chainSource _).2.2.2.2.2 ⟨⟨i, Nat.lt_succ_of_le hi⟩, b⟩ rfl)
    rw [LocalisedSetting.norm_eq_exponentSource hb hbY, add_right_comm]
    exact le_add_of_nonneg_left (add_nonneg (LocalisedSetting.exponentSource_nonneg _)
      (LocalisedSetting.exponentSource_nonneg _))

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The domains of the refinement of the third link lie in those of the first link** (Core, the
fact (a) of the proof of `prop:chain-excess`). -/
theorem thirdSetting_Ω_subset
    (hY : (C.pi n ℓ.ord_le).unionSites Y₁ ⊆ (C.pi n ℓ.ord_le).unionSites Y₃) (i : ℕ) :
    (𝔖₁).D'.Ω i ⊆ (𝔖₃).D'.Ω i :=
  DomainSeq.localisedSeq_Ω_mono (hle := by exact le_rfl)
    (hle' := by exact 𝔫.toBoundaryParams.eMc_le_eM) (hR := by exact le_rfl)
    (hR' := by exact le_rfl) (fun j ↦ (cutΩ_subset j).trans
      ((h𝒳.Ω_subset_chainOldΩ j).trans (chainOldΩ_subset_chainNewΩ j))) hY i

omit [CompactSpace G.carrier] [NeZero N] in
/-- `𝔑` is a majorant of the data of the third link, with a bound of the field before the link. -/
theorem isSourceMajorant_thirdSetting (hδ : 0 ≤ ν.rate)
    (hY : (C.pi n ℓ.ord_le).unionSites Y₁ ⊆ (C.pi n ℓ.ord_le).unionSites Y₃) {a : ℝ}
    (ha : ∀ y ∈ (𝔖₁).plusSites,
      unitNorm ((U₁).extend 1).toConfig J₁.fluctuation ((𝔖₁).D.spacingAt y) y ≤ a * 𝔑 y) :
    (𝔖₁).IsSourceMajorant n ((C.pi n ℓ.ord_le).unionSites Y₁) ν.rate ((U₁).extend 1).toConfig J₁ a
      𝔑 where
  nonneg := chainSource_nonneg
  exp_mul_le := exp_mul_chainSource_le_of_Ω_subset hδ (thirdSetting_Ω_subset hY)
  fluctuation_le := ha
  inner_le y hy := (terms_le_chainSource y).2.2.2.1 hy
  outer_le y hy := by
    refine le_trans ?_ (terms_le_chainSource y).2.2.2.2.1
    rw [LocalisedSetting.unitNorm_eq_boundarySource hy]
    exact le_add_of_nonneg_left (add_nonneg (LocalisedSetting.boundarySource_nonneg y)
      (LocalisedSetting.boundarySource_nonneg y))
  exponent_le i hi b hb hbY := by
    refine le_trans ?_ ((terms_le_chainSource _).2.2.2.2.2 ⟨⟨i, Nat.lt_succ_of_le hi⟩, b⟩ rfl)
    rw [LocalisedSetting.norm_eq_exponentSource hb hbY]
    exact le_add_of_nonneg_left (add_nonneg (LocalisedSetting.exponentSource_nonneg _)
      (LocalisedSetting.exponentSource_nonneg _))

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
