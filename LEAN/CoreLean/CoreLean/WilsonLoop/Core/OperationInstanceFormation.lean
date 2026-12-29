module

public import CoreLean.WilsonLoop.Core.OperationInstanceThird
public import CoreLean.WilsonLoop.Core.OperationInstanceMoves
public import CoreLean.WilsonLoop.Core.ConstructionMembershipOrders

/-!
# The operation as a formation of the evaluation pairs

Core `prop:membership-moves`(i), `def:evaluation-pairs`(ii). The formation
works on either grid given the three flows and the explicit conditions.
On cube domains the based chain and the sources give these inputs.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

open Label.AreSmallOld

namespace ConstructionChain

variable {C : CubeSystem} {A : ConstructionNumbers C G} {n : ℕ} {ℓ : Label C n}
  {d : ConstructionChain A ℓ} {f : d.Fields} {Y : Finset (Site C.size)}
  {q : PairOn N Y} {B : Form1 N C.size} {ν : FlowNumbers} {ϑf ϑ : ℝ}
  {L₁ L₂ L₃ : LinkObjects N C.toScales G}

local notation "Y₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) d.regions.third
local notation "Y₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) d.regions.second
local notation "Y₁" => d.regions.first
local notation "𝔟" => d.stages.toBoundaryParams
local notation "𝔖₃" => d.small.firstSetting 𝔟 d.hL Y₃
local notation "𝔖₂" => d.small.secondSetting 𝔟 d.hL Y₂
local notation "𝔖₁" => d.small.thirdSetting 𝔟 d.hL Y₁
local notation "U₃" => restrict (LocalisedSetting.X 𝔖₃) f.centre.chain.base
local notation "U₂" => restrict (LocalisedSetting.X 𝔖₂) f.centre.chain.base
local notation "U₁" => restrict (LocalisedSetting.X 𝔖₁) f.centre.chain.base

namespace Fields

variable {ϑcol Cl Cfl cg t : ℝ} {Cβ : ℝ → ℝ} {k₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {K : MinimiserConstants G d.stages.cubeTest.r C.L} {ε η : ℝ}
  {Q : PairSpaceParams N C G} {𝒟 : ℕ → Set (Finset (Site C.size))}
  {ρ : EvaluationRadii} {o : ℕ∞} {κ : ConstructionKind}
  {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {X : Finset (Site C.size)} {g : d.Gluing}

local notation "Ωₙ" => DomainSeq.Ω (d.small.chainNewSeq d.hL)
local notation "Dᵣ" => Gluing.data g f k₁
local notation "Uᵧ" => restrict Y f.centre.chain.base

variable (f) in
/-- The link and flow conclusions of `lem:chain-link` on the three actual
domains. The last one may have the extra layer on the finer grid. -/
structure Flows (ν : FlowNumbers) (ϑcol ϑf ϑ Cl Cfl cg : ℝ) (Cβ : ℝ → ℝ)
    (L₁ L₂ L₃ : LinkObjects N C.toScales G) : Prop where
  nonneg : 0 ≤ Cfl
  hl₃ : (𝔖₃).IsChainLink n Y₃ A.boundary.hr A.boundary.hG ν ϑcol ϑf ϑ Cl U₃
      L₃.centre L₃.cutoff L₃.baseConst L₃.size L₃.argument L₃.move L₃.exponent L₃.factor
  hf₃ : (𝔖₃).IsCollarFlow A.boundary.hG ν Cfl cg Cβ U₃ L₃.centre L₃.refConst
      L₃.baseConst ⟨L₃.argument.toFlowBase, L₃.move, L₃.exponent⟩ L₃.field L₃.gauge
  hl₂ : (𝔖₂).IsChainLink n Y₂ A.boundary.hr A.boundary.hG ν ϑcol ϑf ϑ Cl U₂
      L₂.centre L₂.cutoff L₂.baseConst L₂.size L₂.argument L₂.move L₂.exponent L₂.factor
  hf₂ : (𝔖₂).IsCollarFlow A.boundary.hG ν Cfl cg Cβ U₂ L₂.centre L₂.refConst
      L₂.baseConst ⟨L₂.argument.toFlowBase, L₂.move, L₂.exponent⟩ L₂.field L₂.gauge
  hl₁ : (𝔖₁).IsChainLink n Y₁ A.boundary.hr A.boundary.hG ν ϑcol ϑf ϑ Cl U₁
      L₁.centre L₁.cutoff L₁.baseConst L₁.size L₁.argument L₁.move L₁.exponent L₁.factor
  hf₁ : (𝔖₁).IsCollarFlow A.boundary.hG ν Cfl cg Cβ U₁ L₁.centre L₁.refConst
      L₁.baseConst ⟨L₁.argument.toFlowBase, L₁.move, L₁.exponent⟩ L₁.field L₁.gauge
  hb : EqOnBondsIn (𝔖₁).Y L₁.argument.config L₃.argument.config

/-- The ordinary-grid version follows from the based chain in `def:chain-base`. -/
theorem flows_of_based {r : ℝ} {hr : G.IsLogRadius r} (hrad : r = A.boundary.r)
    (hgrid : d.regions.first = d.readSites)
    (H : d.small.IsBasedLinkChain d.hL d.stages hr A.boundary.hG ν
      ϑcol ϑf ϑ Cl Cfl cg Cβ d.reading d.regions.second d.regions.third f.centre.chain L₁ L₂ L₃ t) :
    f.Flows ν ϑcol ϑf ϑ Cl Cfl cg Cβ L₁ L₂ L₃ := by
  subst r
  refine ⟨H.flowConst_nonneg, H.link₃, H.flow₃, H.link₂, H.flow₂, ?_, ?_, ?_⟩
  · rw [hgrid]
    exact H.link₁
  · rw [hgrid]
    exact H.flow₁
  · rw [hgrid]
    exact H.config_eq.mono (LocalisedSetting.Y_subset_X _)

namespace InitialLinks

/-- Core `def:evaluation-pairs`(ii) on either grid, including the continuation
when `Y₁` has a finer layer. The exclusion in the history is the order
condition from `prop:membership-operation`. -/
theorem formation (H : f.InitialLinks B ν ϑf ϑ L₂ L₃)
    (hq : f.Presents q) (hy : (C.pi n ℓ.ord_le).unionSites d.regions.pair = Y)
    (ht : f.ThirdData K ε η) (h₁ : f.LastLink ν ϑf ϑ L₁ k₁ (f.refinementCentre ε))
    (hg : g.Analytic f L₁.representative k₁)
    (hf : f.Flows ν ϑcol ϑf ϑ Cl Cfl cg Cβ L₁ L₂ L₃) (hs : Cfl * ϑcol < 1 / 4)
    (hr : X ⊆ d.readSites)
    (harg : IsConstructionPair Q 𝒟 ρ A.classes o κ Ωₙ n Y q Uᵧ B)
    (hscaled : HasScaledConditions Q Ωₙ ρ κ n q Uᵧ B)
    (hne : (n : ℕ∞) ≠ o) (hj : j ≤ n) (hl : ∀ i ≤ j, Ω i ⊆ ℓ.Ω i) (hx : X ∈ 𝒟 j)
    (he : ∀ F : GField G C.size, F.toConfig = (Dᵣ).gaugeField →
      HasExplicitConditions Q Ω (ρ.chainBounds Q.β n j) j
        ((Dᵣ).pair A.boundary.hG X) (restrict X F)) :
    ∃ F : GField G C.size, F.toConfig = (Dᵣ).gaugeField ∧
      IsConstructionPair Q 𝒟 ρ A.classes n .chain Ω j X
        ((Dᵣ).pair A.boundary.hG X) (restrict X F) 0 ∧
      (j < n → HasScaledConditions Q Ω ρ .chain j
        ((Dᵣ).pair A.boundary.hG X) (restrict X F) 0) := by
  have hY : Y₃ ⊆ Y := ((CubeGrid.subset_enlargeSites _ 1 _).trans d.domains.third).trans hy.le
  have hc := H.atCentres hq hY ht.charts h₁
  obtain ⟨h, F, hF⟩ := hg.isThird
  obtain ⟨_, _, _, _, _, hG⟩ := h.frame_data
  have hb := hc.isOver_of_links hG hf.nonneg hs
    hf.hl₃ hf.hf₃ hf.hl₂ hf.hf₂ hf.hl₁ hf.hf₁ hf.hb
  exact ⟨F, hF, h.isConstructionPair hb hy (g.continuation f k₁) hF hr harg hscaled
    (harg.lt_order_iff.2 hne) hj hl hx (he F hF)⟩

variable {T : ChainStageData ℓ} {p : MoveExcessParams} {c Cα b θb : ℝ}
  {D O B' W S J B₀ : Finset (Site C.size)}
  {dist : Site C.size → ℝ} {F₀ : SecondEntryForms N C.size}

/-- **Core `prop:membership-moves`(i), ordinary grid**. Use the sources
and sizes of this operation to obtain the explicit conditions on `X`,
including its intersection with the hole, and give the resulting formation
of kind (ii). The argument, link estimates and glued pair use one centre. -/
theorem operation
    (E : ExteriorMoveData d.small d.hL d.stages ν d.reading d.regions.second d.regions.third
      f.centre.chain L₁ L₂ L₃ T p c Q O D O ∅ ∅)
    (hgrid : d.regions.first = d.readSites)
    (hrad : E.radius = A.boundary.r) (hs : E.Cfl * E.ϑcol < 1 / 4)
    (H : f.InitialLinks B ν E.ϑf E.ϑ L₂ L₃)
    (hq : f.Presents q) (hy : (C.pi n ℓ.ord_le).unionSites d.regions.pair = Y)
    (ht : f.ThirdData K ε η) (h₁ : f.LastLink ν E.ϑf E.ϑ L₁ k₁ (f.refinementCentre ε))
    (hg : g.Analytic f L₁.representative k₁) (hdata : E.data = Dᵣ)
    (src : E.Sources ρ Cα b)
    (r : ExteriorMoveData.Regions ℓ d.P d.components d.stages d.reading Ω j X D O B' W S J B₀ dist)
    (a : E.PairBounds ρ X B' W S J) (u : E.Argument ρ Cα Ω j X)
    (l : E.Background ρ Cα Ω j X W θb F₀)
    (harg : IsConstructionPair Q 𝒟 ρ A.classes o κ Ωₙ n Y q Uᵧ B)
    (hscaled : HasScaledConditions Q Ωₙ ρ κ n q Uᵧ B)
    (hne : (n : ℕ∞) ≠ o) (hj : j ≤ n) (hl : ∀ i ≤ j, Ω i ⊆ ℓ.Ω i) (hx : X ∈ 𝒟 j) :
    ∃ F : GField G C.size, F.toConfig = (Dᵣ).gaugeField ∧
      IsConstructionPair Q 𝒟 ρ A.classes n .chain Ω j X
        ((Dᵣ).pair A.boundary.hG X) (restrict X F) 0 ∧
      (j < n → HasScaledConditions Q Ω ρ .chain j
        ((Dᵣ).pair A.boundary.hG X) (restrict X F) 0) := by
  have hc := E.chain
  refine H.formation hq hy ht h₁ hg (flows_of_based hrad hgrid hc) hs r.domain
    harg hscaled hne hj hl hx ?_
  intro F hF
  rw [← hdata] at hF ⊢
  exact src.explicit hj hl r a u l hF


/-- Core `prop:membership-moves`, an exterior restriction. When all
of `X` lies in both exterior regions the gluing, collar and last-test
hypotheses used above have witnesses with the actual half field. -/
theorem exterior_inputs
    (E : ExteriorMoveData d.small d.hL d.stages ν d.reading d.regions.second d.regions.third
      f.centre.chain L₁ L₂ L₃ T p c Q X X X ∅ ∅)
    (hdata : E.data = Dᵣ) (hr : X ⊆ d.readSites)
    (hd : Disjoint X (ℓ.chainNbhd d.P.toOperationParams d.components 2))
    (ρ : EvaluationRadii) (Cα : ℝ) (Ω : ℕ → Finset (Site C.size)) (j : ℕ) :
    ExteriorMoveData.Regions ℓ d.P d.components d.stages d.reading Ω j X X X ∅ ∅ X ∅ ∅ 0 ∧
      E.PairBounds ρ X ∅ ∅ X ∅ ∧ E.Background ρ Cα Ω j X ∅ ρ.θ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact {
      domain := hr
      hole := (disjoint_iff_inter_eq_empty.mp hd).symm
      test := Subset.rfl
      collar := Subset.rfl
      surface := empty_subset _
      ball := fun _ hx ↦ (notMem_empty _ hx).elim
      cases := fun _ _ _ ↦ .inl fun _ _ hx ↦ hx
      lip := by simp
      pos := fun _ _ hx ↦ (lt_irrefl _ hx).elim
      overlap := fun _ hx _ ↦ hx
      cover := fun i _ _ hx ↦ .inr (.inl ⟨layerOf_subset Ω j X i hx,
        fun _ hz _ ↦ ⟨hz, rfl⟩⟩) }
  · exact {
      rep := E.rep
      complex := E.complex
      entry := E.entry
      box_real := E.box_real
      box_eq := E.box_eq
      box_bound := fun _ hx ↦ (notMem_empty _ hx).elim
      box_form := fun _ hx ↦ (notMem_empty _ hx).elim
      box_plaq := fun _ hx ↦ (notMem_empty _ hx).elim
      box_pair := fun _ hx ↦ (notMem_empty _ hx).elim
      forms := E.forms
      box_size := by constructor <;> simp [HolderBoundOn]
      hole := empty_subset _
      surface := by rw [hdata]; exact fun x ↦ (g.glued.surfaceGauge x).property
      inner_plaq := fun _ hx ↦ (notMem_empty _ hx).elim
      inner_bound := fun _ hx ↦ (notMem_empty _ hx).elim
      modulus := fun _ hx ↦ (notMem_empty _ hx).elim
      remainder := fun _ hx ↦ (notMem_empty _
        (mem_bondsIn.1 (innerBondsIn_subset_bondsIn _ hx)).1).elim }
  · refine ⟨ρ.θ_pos.le, le_rfl, fun h ↦ (not_nonempty_empty h).elim,
      fun _ _ _ _ _ _ hc _ ↦ (notMem_empty _ (plaqCorners_subset_iff.1 hc).1).elim,
      ?_, ?_, fun _ _ _ _ hx ↦ (notMem_empty _ hx).elim⟩
    · constructor <;> intros <;> exact ⟨1, 0, by simp⟩
    · refine ⟨?_, fun i hi ↦ SecondEntryForms.IsOfSizeOn.zero _ _ _ _ _
        (ρ.nonnegUpTo_scaledBy Q.β_lt_one.le ρ.θ_pos.le i hi).2.1⟩
      have hz : (fun a : bondsIn (∅ : Finset (Site C.size)) ↦
          current (C.spacing 0) Q.setting.hG E.data.half a.1.1 a.1.2) = 0 :=
        funext fun a ↦ (notMem_empty _ (mem_bondsIn.1 a.2).1).elim
      rw [hz]
      exact SecondEntryForms.isFormOf_zero ..

end InitialLinks

end Fields

end ConstructionChain

end CoreLean.WilsonLoop
