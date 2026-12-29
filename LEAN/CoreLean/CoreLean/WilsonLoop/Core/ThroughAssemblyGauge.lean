module

public import CoreLean.WilsonLoop.Core.ThroughAssemblyFrame
public import CoreLean.WilsonLoop.Core.MembershipThroughFieldsGauge
public import CoreLean.WilsonLoop.Core.MembershipThroughSmall

/-!
# The gauge of the third pair through a formation

## Main statements

* `GaugeInput.family` computes a bound relative to the source of the operation.
* `ThirdInput.step` uses this bound and the products of the incoming frame
  to supply the second passage.

## References

Core `prop:membership-through`, `eq:third-smallness`, `eq:third-base-centre-bound`,
`prop:third-pair-base`, `eq:through-field`.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop.ThroughFormation.Geometry

open Blocks LatticeKappa SmallFieldBlocks SupportField Transports

variable {N R : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {𝔫 : StageNumbers C G} {T : ThroughFormation}
  {D : T.Geometry 𝔫.toBoundaryParams R} {s r : Fin (R + 1)} {ν : FlowNumbers}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {A Aℝ : Set E}
  {O : ∀ i, D.Operation E i} {g : ∀ i, (D.level i).Grids}
  {H : Constants 𝔫.toBoundaryParams ν} {Q : ThroughNumbers} {ρ : EvaluationRadii}

local notation "𝔟" => StageNumbers.toBoundaryParams 𝔫
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {gs : (D.level s).Grids} {l : ChainLevel} {B₀ B δ Kt d b v σ : ℝ}

local notation "Y₁" => CubeGrid.unionSites
  (C.pi (T.n s) (Label.ord_le (Level.term (D.level s))))
  (Level.Grids.first gs)

/-- Operation data for Core `eq:third-base-centre-bound`. The estimate on
the centre error precedes the two changes of frame. The weighted radius
comparison is needed only up to the order of the operation. -/
structure GaugeInput (Z : ThirdPassage gs ν A Aℝ O r) (l : ChainLevel) (B₀ : ℝ) where
  old : (D.level s).term.AreSmallOld Z.op.toOperationParams (D.level s).components
  centre : (D.level s).term.ChainCentre G
  M : LinkMaps N C.toScales G
  I : E → LinkArgument N C.toScales
  h : E → Site C.size → GLN
  h₀ : Site C.size → G.carrier
  K : ℝ
  Cl : ℝ
  Cfl : ℝ
  cg : ℝ
  Cβ : ℝ → ℝ
  ϑcol : ℝ
  ϑf : ℝ
  ϑ : ℝ
  ς : ℝ
  m₂ : ℝ
  tail : ℝ
  u : ℝ
  B : ℝ
  b : ℝ
  β : ℝ
  radii : ℕ → ℝ
  maps : (old.thirdSetting 𝔟 D.large Y₁).AreLinkMaps (T.n s) Y₁ (𝔟).hr (𝔟).hG ν ϑcol ϑf ϑ
    Cl Cfl cg Cβ (restrict _ centre.base) M
  link : (old.thirdSetting 𝔟 D.large Y₁).IsChainLinkFamily (T.n s) Y₁ (𝔟).hG ν
    (restrict _ centre.base) M.centre l.τ l.τ u A Aℝ I
  base_le : l.τ ≤ ϑ
  source_le : u ≤ ϑ
  source_nonneg : 0 ≤ u
  rate : 0 ≤ ν.rate
  base_small : l.τ ≤ 1
  regular : l.IsRegular C.L
  comparison : 0 ≤ K
  link_nonneg : 0 ≤ Cl
  outer_nonneg : 0 ≤ b
  stage_nonneg : 0 ≤ ς
  tail_nonneg : 0 ≤ tail
  source : C.M * ς + m₂ + tail ≤ B * l.source C.M
  radius : ∀ i ≤ T.n s, (1 / 2) ^ (T.n s - i) * radii i ≤ l.ρ₀
  size : u ≤ (1 + 3 * (68 * K)) * (C.M * ς + m₂ + b * l.ρ₀ + tail + l.q)
  error : ∀ p ∈ A, ∀ z ∈ (old.thirdSetting 𝔟 D.large Y₁).Y,
    ‖((h p * (fun y ↦ (h₀ y : GLN))⁻¹) (bc (old.thirdSetting 𝔟 D.large Y₁).D'.toDomSeq z) :
      Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 68 * K * (ς + m₂ + tail) + l.q
  base : ∀ p ∈ A, ∀ z ∈ (old.thirdSetting 𝔟 D.large Y₁).X,
    unitNorm centre.base.toConfig (I p).form ((D.level s).term.toDomainSeq.spacingAt z) z ≤ l.τ
  second : ∀ p ∈ A, ∀ z ∈ (old.thirdSetting 𝔟 D.large Y₁).X,
    z ∉ (D.level s).term.chainNbhd Z.op.toOperationParams (D.level s).components 2 →
    unitNorm centre.base.toConfig (I p).fluctuation
      ((D.level s).term.toDomainSeq.spacingAt z) z ≤ m₂
  outer : ∀ p ∈ A, (old.thirdSetting 𝔟 D.large Y₁).IsBoundarySmall β centre.base.toConfig
    (I p).outer Y₁ (7 * C.L ^ (𝔟).eMc * C.L ^ T.n s) (T.n s) b radii
  frame : ∀ p ∈ A, ∀ x ∈ Y₁, Z.k p x =
    old.thirdGauge D.large 𝔫 gs.first M.move M.exponent M.factor M.gauge (I p) (h p) x
  centres : ∀ x ∈ Y₁, Z.h₀ x = h₀ (bc (old.thirdSetting 𝔟 D.large Y₁).D'.toDomSeq x)
  coeff : thirdGaugeConst K Cl cg B b ≤ B₀

/-- Replace the uncalibrated gauge radius of the family by a uniform multiple
of the operation source (`eq:third-base-centre-bound`). -/
theorem GaugeInput.family {Z : ThirdPassage gs ν A Aℝ O r} (W : GaugeInput Z l B₀)
    (hA : A.Nonempty) :
    ∃ q ≥ 0, q ≤ B₀ * l.source C.M ∧
      (D.level s).term.IsThirdPairFamily Z.op (D.level s).components gs.first 𝔟 Z.W
        ((1 + ν.βd) / 2) Z.β' Z.t Z.e (T.eb s) Z.α₀ q ν.a₀v Z.ε (O s).background Z.Z
        Z.h₀ Z.Z₃ A Aℝ Z.c Z.k Z.w (O s).frame := by
  obtain ⟨p, hp⟩ := hA
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hO, -⟩ := Z.family.exists_isThirdPairOperation p hp
  obtain ⟨q, hq, hq', h⟩ := Label.AreSmallOld.exists_thirdGaugeBound (h𝒳 := W.old)
    (hL := D.large) (𝔫 := 𝔫) (Z := W.centre) hO.isUnionOfComponents
    ((show 3 ≤ 14 by decide).trans hO.fourteen_le) W.maps W.link W.base_le W.source_le
    W.source_nonneg W.rate W.base_small W.regular W.comparison W.link_nonneg W.outer_nonneg
    W.stage_nonneg W.tail_nonneg W.source W.radius W.size W.error W.base W.second W.outer
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (show 1 ≤ C.M from pow_pos C.L_pos _)
  refine ⟨q, hq, hq'.trans (mul_le_mul_of_nonneg_right W.coeff
    (W.regular.source_nonneg hM)), { Z.family with frameGauge_eq := ?_ }⟩
  intro p hp x hx hx'
  rw [W.frame p hp x hx, W.centres x hx]
  exact h p hp x hx hx'

/-- The second-kind inputs of Core `prop:membership-through` before applying
the numerical smallness lemma, the gauge estimate and the product estimate. -/
structure ThirdInput (H : Constants 𝔫.toBoundaryParams ν) (Q : ThroughNumbers)
    (gs : (D.level s).Grids) (A Aℝ : Set E) (O : ∀ i, D.Operation E i)
    (r : Fin (R + 1)) (l : ChainLevel) (B₀ Kt B dStar b σ : ℝ) where
  Z : ThirdPassage gs ν A Aℝ O r
  gauge : GaugeInput Z l B₀
  subset : (D.level r).Y ⊆ Z.W
  support : ∃ h, ((D.level s).term.labelSetting 𝔟 D.large (D.level s).Y₁ Z.W).IsSupport
    H.J.eM₁ h H.J.R₂
  centre : ((D.level s).term.labelSeqOn 𝔟 (D.level s).Y₁).IsRegularCentre (𝔟).hr (𝔟).hG
    ((D.level s).Y₁ ∩ Z.W) ν.a₀v ν.a₁v Z.Z
  nonneg : 0 ≤ Z.Z.bound
  z : Site C.size → G.carrier
  centres : ∀ y, (z y : GLN) = Z.Z₃.centreGauge
    (5 * C.L ^ (𝔟).eMc * C.L ^ Z.op.oldOrder (T.n s)) (fun x ↦ (Z.h₀ x : GLN)) y
  axial : Z.u = ((D.level r).smallOld.chainNewSeq D.large).axialGaugeAt
    (TransportRule.mean C.toScales (𝔟).hr (𝔟).hG) (𝔟).hr z (O s).third
  aStar : ℝ
  small : aStar ≤ dStar
  plaq : (C.L : ℝ) ^ 2 * Z.α₀ ≤ 1 / (1024 * Real.sqrt N)
  half : Z.α₀ ≤ H.J.B₃ * aStar
  data_le : Z.ε ≤ 2 * aStar
  data_nonneg : 0 ≤ Z.ε
  coefficient : max (B * Z.e) ((38 + 4608 * N) * Z.e) ≤ Q.C₃₂ * T.e s
  scale : ℝ
  one : 1 ≤ scale
  sum_nonneg : 0 ≤ b
  sum_le : σ ≤ scale * b
  reference_coeff : H.CR * (1 + 2 * Kt) ≤ Q.Kth
  form_coeff : Kt * (1 + H.J.B₃ + ν.bound) * scale ≤ Q.Kth

variable {dStar : ℝ}

/-- The incoming field need only be tested outside the `9M_c - 2` region
of `prop:third-pair-base`. There the current step is not a reset. -/
theorem ThirdInput.step (W : ThirdInput H Q gs A Aℝ O r l B₀ Kt B dStar b σ)
    (hA : A.Nonempty) (hcent : W.Z.Z.bound * W.Z.Z.radius ≤ d)
    (hδ : W.Z.e ≤ δ) (hfield : W.Z.e ≤ 1 / (10240 * Real.sqrt N))
    (hbg : (C.L : ℝ) ^ 16 * T.eb s ≤ 1 / (48 * Real.sqrt N))
    (hσ : 0 ≤ σ)
    (small : ∀ q ≤ B₀ * l.source C.M, W.Z.e ≤ d ∧ T.eb s ≤ d ∧ W.Z.α₀ ≤ d ∧ q ≤ d ∧
      H.J.IsThirdBaseSmall H.Kd ν H.cR H.CR C.M d Kt
        (T.regularity Q C.L r + Kt * (T.eb s + W.Z.e) * T.w s r) σ W.Z.ε)
    (prod : ∀ p ∈ A, ∀ x a b, D.Test r x a b → ¬ D.ResetsAt s x →
      Nonempty (ProductAt O ρ v r (O s).U.toConfig ((O s).frame p) a b ((1 + ν.βd) / 2) x σ)) :
    Nonempty (D.ThirdStep H Q s r gs A Aℝ (O s).U (O s).third (O r).U (O r).F
      (O s).background d Kt B δ b O ρ v) := by
  obtain ⟨q, hq, hb, hf⟩ := W.gauge.family hA
  obtain ⟨he, heb, hα, hqd, hsm⟩ := small q hb
  have outside (x) (hx : x ∉ siteNbhd (D.level s).inside
      ((9 * C.L ^ (𝔟).eMc - 2) * C.L ^ W.Z.op.oldOrder (T.n s))) :
      ¬ D.ResetsAt s x := by
    rw [W.Z.operation] at hx
    exact fun h ↦ hx (siteNbhd_mono Subset.rfl
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (by decide) _)) h.2)
  refine ⟨{ W.Z with
    q := q
    family := hf
    A₁ := (O s).frame
    σ := σ
    subset := W.subset
    support := W.support
    centre := W.centre
    nonneg := W.nonneg
    centre_le := hcent
    z := W.z
    centres := W.centres
    axial := W.axial
    first := ?_
    holder := ?_
    e_le := he
    eb_le := heb
    half_le := hα
    q_le := hqd
    q_nonneg := hq
    data_nonneg := W.data_nonneg
    field_nonneg := hσ
    small := hsm
    bounded := hδ
    field_le := hfield
    plaq_le := W.plaq
    background_le := hbg
    coefficient := W.coefficient
    scale := W.scale
    one_le_scale := W.one
    sum_nonneg := W.sum_nonneg
    sum_le := W.sum_le
    reference_coeff := W.reference_coeff
    form_coeff := W.form_coeff }⟩
  · intro p hp x hx hx'
    rw [W.Z.base]
    exact prod p hp x _ _ (.inl ⟨(D.level r).collars.third hx, rfl, rfl⟩) (outside x hx')
  · intro p hp S hS x hx hx'
    rw [W.Z.base]
    exact prod p hp x _ _ (.inr ⟨S, hS, hx, rfl, rfl⟩) (outside x hx')

end CoreLean.WilsonLoop.ThroughFormation.Geometry
