module

public import CoreLean.WilsonLoop.Core.ChainBase
public import CoreLean.WilsonLoop.Core.MembershipThroughSum
public import CoreLean.WilsonLoop.Core.ThirdPairBaseReference

/-!
# Regularity through the levels of a formation

## Main definitions

* `Geometry.ThroughLayers` collects parts (i)–(iii) of Core `cor:through-layers`.
* `RegularMeeting` includes the plaquettes and bonds crossing the surface of `𝒲₂`.

## Main statements

* `Geometry.ThroughLayers.condition_a` restricts the two regularity estimates to the
  sets used by the Lean `prop:third-pair-base`.
* `Geometry.third_regular` propagates regularity in every later unit by taking the
  maximum in `eq:through-constants` at a level of the second kind.

## Implementation notes

The chain base in the library takes domains on the order grid. `Level.Grids` records
the corresponding cube indices separately from the comparisons of sites. The numbers
in `third_regular` display the coefficients of the existing matrix estimates explicitly.

## References

Core `prop:membership-through`, `cor:through-layers`, `eq:unit-regular`,
`lem:third-gauge-regular`, `prop:third-pair-base`(a).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean.WilsonLoop.ThroughFormation

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports SupportField

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {𝔟 : BoundaryParams C G}
  {n R : ℕ} {T : ThroughFormation}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- Core `cor:through-layers`(iii), with a corner or end in `W`, including crossings. -/
structure RegularMeeting (hG : G.LieInput) (Y W : Finset (Site C.size))
    (a : Site C.size → ℝ) (α : ℝ) (V : Config N C.size) : Prop where
  plaq_le : ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ Y → (plaqCorners x μ ν ∩ W).Nonempty →
    hs (((plaq V μ ν x : GLN) : Mat) - 1) ≤ α * (C.spacing 0 / cornerUnit a x μ ν) ^ 2
  current_le : ∀ b ∈ bondsIn Y, b.2 ∈ W ∨ b.2 + unit _ b.1 ∈ W →
    endUnit a b ^ 3 * ‖current (C.spacing 0 : ℂ) hG V b.1 b.2‖ ≤ α

/-- Increase the constant in Core `cor:through-layers`(iii) including the crossing bonds. -/
theorem RegularMeeting.mono {hG : G.LieInput} {Y W : Finset (Site C.size)}
    {a : Site C.size → ℝ} {α α' : ℝ} {V : Config N C.size}
    (h : RegularMeeting (C := C) hG Y W a α V) (hα : α ≤ α') :
    RegularMeeting (C := C) hG Y W a α' V where
  plaq_le x μ ν hμν hp hw := (h.plaq_le x μ ν hμν hp hw).trans
    (mul_le_mul_of_nonneg_right hα (sq_nonneg _))
  current_le b hb hw := (h.current_le b hb hw).trans hα

/-- The inside part of Core `cor:through-layers`(iii). -/
theorem RegularMeeting.inter {hG : G.LieInput} {Y W : Finset (Site C.size)}
    {a : Site C.size → ℝ} {α : ℝ} {V : Config N C.size}
    (h : RegularMeeting (C := C) hG Y W a α V) :
    IsUnitRegularOn C.toScales hG (Y ∩ W) a α V where
  plaq_le x μ ν hμν hp := h.plaq_le x μ ν hμν (hp.trans inter_subset_left)
    ⟨x, mem_inter.2 ⟨mem_plaqCorners_self x μ ν, (mem_inter.1 (hp (mem_plaqCorners_self x μ ν))).2⟩⟩
  current_le b hb := h.current_le b (bondsIn_mono inter_subset_left hb)
    (.inl (mem_inter.1 (mem_bondsIn.1 hb).1).2)

namespace Level

variable {P : OperationParams} (d : Level 𝔟 n P)

/-- Cube indices for the three domains of `def:chain-pair` on the order grid. -/
structure Grids where
  first : Finset (C.pi n d.term.ord_le).Idx
  second : Finset (C.pi n d.term.ord_le).Idx
  third : Finset (C.pi n d.term.ord_le).Idx
  first_eq : (C.pi n d.term.ord_le).unionSites first = d.Y₁
  second_eq : (C.pi n d.term.ord_le).unionSites second = d.Y₂
  third_eq : (C.pi n d.term.ord_le).unionSites third = d.Y₃

/-- The three choices of setting in Core `def:chain-base`. -/
def IsSetting (hL : 28 ≤ C.L) (F : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27) : Prop :=
  F = d.smallOld.firstSetting 𝔟 hL d.Y₃ ∨ F = d.smallOld.secondSetting 𝔟 hL d.Y₂ ∨
    F = d.smallOld.thirdSetting 𝔟 hL d.Y₁

/-- The sites of `𝒲₂` at this level. -/
def inside : Finset (Site C.size) := d.term.chainNbhd P d.components 2

end Level

namespace Geometry

variable (D : T.Geometry 𝔟 R)

/-- The units in which the regularity at level `r` is tested. -/
def units (r : Fin (R + 1)) := ((D.level r).smallOld.chainNewSeq D.large).spacingAt

variable [NeZero N] [CompactSpace G.carrier]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A chain base at level `r`, with its domains identified by the grid indices. -/
abbrev BaseAt (r : Fin (R + 1)) (g : (D.level r).Grids) (ν : FlowNumbers)
    (A Aℝ : Set E) (U : GField G C.size) (F : E → Form1 N C.size) (KΛ t τ : ℝ) :=
  (D.level r).smallOld.IsChainBase 𝔟 D.large ν g.first g.second g.third (D.level r).Y A Aℝ U F
    KΛ t τ

/-- Condition (E2) of Core `def:evaluation-pairs` on the reading domain at `r`, with
the number `θ` of the smaller radii. -/
def LayerGaugesAt (P : PairSpaceParams N C G) (ρ : EvaluationRadii)
    (r : Fin (R + 1)) (U : GField G C.size) : Prop :=
  HasLayerGauges C G P.Br (D.level r).label.Ω (D.level r).j (D.level r).X
    (ρ.scaledBounds P.β (D.level r).j).box ((restrict (D.level r).X U).extend 1).toConfig

/-- **Core `cor:through-layers`(i)–(iii)** for the root and the backgrounds of the
operations of the second kind. The numerical expressions for the constants are supplied
by the formation. Only the third condition is asked on the settings in part (i). -/
structure ThroughLayers (g : (D.level 0).Grids) (ν : FlowNumbers)
    (A Aℝ : Set E) (U : GField G C.size) (F : E → Form1 N C.size) (KΛ : ℝ)
    (P : PairSpaceParams N C G) (ρ : EvaluationRadii) (V : Fin (R + 1) → Config N C.size) :
    Prop where
  root : D.BaseAt 0 g ν A Aℝ U F KΛ T.t₁ (T.τ₀ 0)
  regular : ∀ r, IsUnitRegularOn C.toScales 𝔟.hG (D.level r).Y (D.units r) (T.α₀ r) U.toConfig
  field : ∀ r, ∀ p ∈ A, ∀ x ∈ (D.level r).Y, unitNorm U.toConfig (F p) (D.units r x) x ≤ T.τ₀ r
  holder : ∀ r, ∀ p ∈ A, ∀ 𝔖, (D.level r).IsSetting D.large 𝔖 → ∀ x ∈ 𝔖.Y,
    ∀ z γ, IsShortest x z γ → C.spacing 0 * d1 x z ≤ 𝔖.D'.spacingAt x →
      𝔖.D.spacingAt x * 𝔖.D'.spacingAt x * gradIncrement U.toConfig (F p) x z γ ≤
        T.τ₀ r * (C.spacing 0 * d1 x z / 𝔖.D'.spacingAt x) ^ ((1 + ν.βd) / 2)
  gauges : ∀ r, D.LayerGaugesAt P ρ r U
  background : ∀ s r : Fin (R + 1), s < r → T.second s →
    RegularMeeting (C := C) 𝔟.hG (D.level r).Y (D.level s).inside (D.units r) (T.α' s r) (V s)

variable {D} {s r : Fin (R + 1)} {Q : ThroughNumbers}
  {P : PairSpaceParams N C G} {ρ : EvaluationRadii}
  {g : (D.level 0).Grids} {ν : FlowNumbers} {A Aℝ : Set E} {U : GField G C.size}
  {F : E → Form1 N C.size} {KΛ : ℝ} {V : Fin (R + 1) → Config N C.size}

/-- **Condition (a)** at any later level (Core `prop:third-pair-base`).
The first estimate holds on all of the later domain outside `𝒲₂`. In particular it
holds after removing the larger neighbourhood used by `exists_isChainBase`. -/
theorem ThroughLayers.condition_a (h : D.ThroughLayers g ν A Aℝ U F KΛ P ρ V)
    (hs : s < r) (hs' : T.second s) {W : Config N C.size}
    (hW : IsUnitRegularOn C.toScales 𝔟.hG (D.level r).Y (D.units r)
      (T.regularity Q C.L r) W) (hb : 0 ≤ T.eb s) (hw : 0 ≤ T.w s r) :
    IsUnitRegularOn C.toScales 𝔟.hG ((D.level r).Y \ (D.level s).inside) (D.units r)
      (T.regularity Q C.L r) W ∧
    RegularMeeting (C := C) 𝔟.hG (D.level r).Y (D.level s).inside (D.units r)
      (T.regularity Q C.L r) (V s) := by
  refine ⟨hW.mono sdiff_subset le_rfl, (h.background s r hs hs').mono ?_⟩
  refine le_max_of_le_right (le_max_of_le_left ?_)
  exact (le_add_of_nonneg_right (by positivity)).trans
    (le_maxBelow (u := fun t ↦ T.α' t r + 11 * (C.L : ℝ) ^ 36 * (1 + Q.C₈) *
      T.eb t * T.w t r) hs hs')

omit [CompactSpace G.carrier] in
/-- **Regularity of the transformed third gauge field** (Core `prop:membership-through`,
“The gauge field”). The bound for the old field already has the target constant.
The two new terms are bounded separately by the maxima in `eq:through-constants`.
Here `M` is the bound from `IsThirdPairInput.exists_isThirdPairBounded`, and `e`
allows the multiplier of `𝔢_s` in the hypotheses of `IsThirdPairOperation`. -/
theorem third_regular (D : T.Geometry 𝔟 R) (hs : s < r) (hs' : T.second s)
    {B : ROperationParams} (hB : B.toOperationParams = T.P s)
    {Y : Finset (C.pi (T.n s) (D.level s).term.ord_le).Idx}
    (hY : (D.level s).Y₁ ⊆ (C.pi (T.n s) (D.level s).term.ord_le).unionSites Y)
    {β β' t e α₀ M : ℝ} {cr W₁ V₀ : Config N C.size}
    {H₁ H₂ y₁ S₀ T₁ A₁ H : Form1 N C.size} {v : Site C.size → GLN}
    {w : Site C.size → G.carrier}
    {h₀ : Finset (C.pi (T.n s) (D.level s).term.ord_le).Idx →
      GaugeTransform G.carrier (C.cellNum (T.n s))}
    {Z : ThirdPairData N C.toScales}
    (h : (D.level s).term.IsThirdPairOperation B (D.level s).components Y 𝔟.hG 𝔟.eMc
      β β' t e (T.eb s) α₀ cr W₁ V₀ H₁ H₂ y₁ S₀ T₁ A₁ H v w h₀ Z)
    (hz : (D.level s).term.IsThirdPairBounded B (D.level s).components Y 𝔟.eMc β M T₁ Z)
    (he : e ≤ 1 / (10240 * Real.sqrt N))
    (ha : (C.L : ℝ) ^ 2 * α₀ ≤ 1 / (1024 * Real.sqrt N))
    (hb : (C.L : ℝ) ^ 16 * T.eb s ≤ 1 / (48 * Real.sqrt N))
    (h₈ : 10 * (C.L : ℝ) ^ 16 * (1 + 512 * N) ≤ 11 * (C.L : ℝ) ^ 36 * (1 + Q.C₈))
    (h₃₂ : max M ((38 + 4608 * N) * e) ≤ Q.C₃₂ * T.e s)
    (hw : T.w s r = (D.level s).term.unitGainOn B (D.level s).components Y
      (D.level r).Y (D.units r))
    (hU : IsUnitRegularOn C.toScales 𝔟.hG (D.level r).Y (D.units r)
      (T.regularity Q C.L r) Z.base)
    (hV : RegularMeeting (C := C) 𝔟.hG (D.level r).Y (D.level s).inside
      (D.units r) (T.α' s r) V₀) (u : Site C.size → G.carrier) :
    IsUnitRegularOn C.toScales 𝔟.hG (D.level r).Y (D.units r) (T.regularity Q C.L r)
      (Z.gaugeField.gauge fun x ↦ (u x : GLN)) := by
  have hunit (x) (hx : x ∈ (D.level r).Y) :
      D.units r x ≤ (h.areSmallOld.chainOldSeq D.large).spacingAt x := by
    refine C.spacing_monotone ((D.m_le_o hs hx).trans ?_)
    exact (Blocks.DomSeq.mem_iff _ _ _).1 ((DomainSeq.mem_toDomSeq_Ω _).2
      (h.areSmallOld.Ω_subset_chainOldΩ _ ((D.level s).term.le_sc_iff.1 le_rfl)))
  have hV' := hV.inter
  have heq : (D.level s).term.chainNbhd B.toOperationParams (D.level s).components 2 =
      (D.level s).inside :=
    congrArg (fun p ↦ (D.level s).term.chainNbhd p (D.level s).components 2) hB
  rw [← heq] at hV'
  have hreg := h.isThirdPairInside.isUnitRegularOn_gaugeField_of_le_old h.isThirdPairData
    𝔟.hG h.areSmallOld h.isUnionOfComponents D.large h.fourteen_le h.eMc_add_two_le hz
    h.isSecondBoxes h.carrier_le_complexified h.exponent_nonneg h.exponent_le h.exponent_le_one
    h.bound_nonneg he h.base_nonneg h.spacing_div_mul_le h.current_le h.isGField_half
    h.plaquettes_nonneg ha h.hasThirdPlaquettes h.background_nonneg hb h.isLastTestBackground
    ((D.Y_subset_Y₁ hs).trans hY) (fun _ _ ↦ C.spacing_monotone (Nat.zero_le _)) hunit
    (hU.mono sdiff_subset le_rfl) hV'
  have hw₀ : 0 ≤ T.w s r := by
    rw [hw]
    exact Label.unitGainOn_nonneg fun _ _ ↦ (C.spacing_pos _).le
  erw [← hw] at hreg
  refine (isUnitRegularOn_gauge_iff (G := G) (fun x ↦ (u x).2)).2
    (hreg.mono Subset.rfl (max_le le_rfl (max_le ?_ ?_)))
  · refine le_max_of_le_right (le_max_of_le_left ?_)
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₈ h.background_nonneg) hw₀)).trans
        (le_maxBelow (u := fun j ↦ T.α' j r + 11 * (C.L : ℝ) ^ 36 * (1 + Q.C₈) *
          T.eb j * T.w j r) hs hs')
  · refine le_max_of_le_right (le_max_of_le_right ?_)
    exact (mul_le_mul_of_nonneg_right h₃₂ hw₀).trans
      (le_maxBelow (u := fun j ↦ Q.C₃₂ * T.e j * T.w j r) hs hs')

end Geometry

end CoreLean.WilsonLoop.ThroughFormation
