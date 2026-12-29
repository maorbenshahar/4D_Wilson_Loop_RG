module

public import CoreLean.WilsonLoop.Core.ComponentBoxCost
public import CoreLean.WilsonLoop.Core.ComponentNumbers
public import CoreLean.WilsonLoop.Core.ComponentStageCost
public import CoreLean.WilsonLoop.Core.LeftBehind
public import CoreLean.WilsonLoop.Core.TreatedMeasureMassBound

/-!
# The cost of a treated component — Core `def:component-cost`, `lem:component-cost`

`Label.IsSmallOld.componentCost` takes the supremum of the sum at a common argument.
The domain of real evaluations and the old terms attached to `Z` are parameters. The estimate
`exists_eventually_componentCost_le` works for any such domain, given the estimate on the
unattached terms, the coordinate bounds and the box hypotheses there.

The mass is an extended nonnegative real. Alongside the logarithmic bound we give its
multiplicative version, valid also at mass zero, for `cor:component-integral`.
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.Label

open GaugeGroup

variable {N n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {S : ParameterSystem} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
  {X : Finset (S.pi n ℓ.ord_le).Idx}

/-- The entries used at one real pair and field of `def:component-cost` (Core). The centre
supplies the real stage coordinates and the last data. -/
structure ComponentCostPoint (ℓ : Label S.toCubeSystem n) (P : ROperationParams)
    (X : Finset (S.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers S.toCubeSystem G) where
  /-- The values of `def:left-behind` at this argument. -/
  values : ℓ.LeftBehindValues (TermIndex S.toCubeSystem)
  /-- The real centre of the stages. -/
  centre : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG
  /-- The field of the box. -/
  V : GField G (S.cellNum n)
  /-- The orientation of the box. -/
  R : SignedPerm (Fin 4)

variable {𝔫 : StageNumbers S.toCubeSystem G}

namespace ComponentCostPoint

/-- Core `def:component-cost`, (K1)–(K3) in the body. Remove the old terms attached to `Z`
from the common and old-only lists. New-only terms are never attached. -/
def labelCost (p : ℓ.ComponentCostPoint P X 𝔫) (ρ : ℓ.RChoice)
    (A : Finset (TermIndex S.toCubeSystem)) : ℝ := by
  classical
  let v := { p.values with both := p.values.both \ A, oldOnly := p.values.oldOnly \ A }
  exact (∑ Y ∈ (ℓ.bodyCubes X 0).powerset,
    (v.common ρ.treated Y + v.old ρ.treated Y + v.new ρ.treated Y)).re

/-- Core `def:component-cost`, (K6) without the gauge action. -/
def stageCost (p : ℓ.ComponentCostPoint P X 𝔫) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ S.L) : ℝ :=
  (∑ m : Fin P.depth, (hX.pairStageLogJacobian hL 𝔫 p.centre p.centre.coord
    p.centre.data.toComplex m + (ℓ.stageConstant P.toOperationParams X 𝔫.cubeTest.hG 𝔫
      (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2) : ℂ))).re

open Classical in
/-- Core `def:component-cost`, (K7) without the action. Only the first class pays `c_X`. -/
def boxCost (p : ℓ.ComponentCostPoint P X 𝔫) (ρ : ℓ.RChoice) (s : ℝ) : ℝ :=
  (if X ∈ ρ.first then ℓ.boxGaussianLog P X 𝔫 p.R 𝔫.cubeTest.hG else 0) +
    ℓ.boxRemainder P X 𝔫 p.R s 𝔫.cubeTest.hG p.V

/-- The estimate still needed from "The terms of the label" in Core `lem:component-cost`,
for the old indices `A` attached to `Z` and the real evaluations `D`. -/
def HasLabelCostBound (D : Set (ℓ.ComponentCostPoint P X 𝔫)) (ρ : ℓ.RChoice)
    (A : Finset (TermIndex S.toCubeSystem)) (C x r : ℝ) : Prop :=
  ∀ p ∈ D, p.labelCost ρ A ≤ C * x ^ (4 * r) * P.depth

end ComponentCostPoint

namespace IsSmallOld

open Classical in
/-- The part `K'_X` of (K0) in Core `def:component-cost`. A slot with first index `j`
belongs to order `j + 1`, so the cut is at `h ≤ j`. -/
def componentNumber (hG : G.LieInput) (P : ROperationParams) (ρ : ℓ.RChoice)
    (hLR : 27 < S.L * S.R n) (X : Finset (S.pi n ℓ.ord_le).Idx)
    (a₀ b₀ : ℝ) (κ : ℕ × Finset (Site S.size) → ℝ) : ℝ :=
  ∑ q ∈ univ.filter (fun q : S.HistorySlot n ℓ.ord_le ↦
    P.oldOrder n ≤ q.1 ∧ ℓ.IsAttached P.width q X),
    ((ℓ.rLabel ρ.allFirst hLR).numberAt hG S.coupling S.ε a₀ b₀ κ q -
      ℓ.numberAt hG S.coupling S.ε a₀ b₀ κ q)

/-- The sum before taking the supremum in Core `def:component-cost`. -/
def costAt (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ S.L)
    (ρ : ℓ.RChoice) (hLR : 27 < S.L * S.R n) (a₀ b₀ : ℝ) (κ : ℕ × Finset (Site S.size) → ℝ)
    (A : Finset (TermIndex S.toCubeSystem)) (s : ℝ) (p : ℓ.ComponentCostPoint P X 𝔫) : ℝ :=
  componentNumber 𝔫.cubeTest.hG P ρ hLR X a₀ b₀ κ +
    p.labelCost ρ A + p.stageCost hX hL + p.boxCost ρ s

/-- Core `def:component-cost`. Take `D` to be the real evaluations on the support of the
component measure at the new background and the real points in the domain, and `A` the
indices of old terms attached to `Z`. -/
def componentCost (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ S.L)
    (ρ : ℓ.RChoice) (hLR : 27 < S.L * S.R n) (a₀ b₀ : ℝ) (κ : ℕ × Finset (Site S.size) → ℝ)
    (A : Finset (TermIndex S.toCubeSystem)) (s : ℝ) (D : Set (ℓ.ComponentCostPoint P X 𝔫)) : ℝ :=
  ⨆ p : D, hX.costAt hL ρ hLR a₀ b₀ κ A s p.1

private theorem parent_mem_of_attached (hX : ℓ.IsSmallOld P.toOperationParams X)
    {q : S.HistorySlot n ℓ.ord_le} (h : ℓ.IsAttached P.width q X) :
    q.parent ∈ Cubes.enlargeIter P.width (CubeGrid.cover (S.pi n ℓ.ord_le) (S.r n ℓ.ord_le) X) := by
  obtain ⟨x, hx, hxX⟩ := not_disjoint_iff.1 h
  have hs : q.sites ⊆ (S.r n ℓ.ord_le).unionSites {q.parent} :=
    CubeSystem.HistorySlot.sites_subset_iff.2 (mem_singleton_self _)
  have hy := (S.r n ℓ.ord_le).enlargeSites_mono P.width hs hx
  rw [CubeGrid.enlargeSites_unionSites] at hy
  rw [← hX.unionSites_cover] at hxX
  obtain ⟨d, hd, hdx⟩ := Cubes.mem_enlargeIter.1 (CubeGrid.mem_unionSites.1 hy)
  obtain rfl := mem_singleton.1 hd
  exact Cubes.mem_enlargeIter.2 ⟨_, CubeGrid.mem_unionSites.1 hxX, hdx.symm⟩

private theorem cost_mass_le {I : Type} {B b x m : ℝ} {μ : ℝ≥0∞} (v : I → ℝ)
    (hB : 0 ≤ B * x) (hv : ∀ i, v i ≤ B * x)
    (hb : 0 ≤ b * x) (hm : m ≤ b * x) (hμ : μ ≤ ENNReal.ofReal (Real.exp m)) :
    (∀ i, v i ≤ ⨆ j, v j) ∧ (⨆ i, v i) + Real.log μ.toReal ≤ (B + b) * x ∧
      ENNReal.ofReal (Real.exp (⨆ i, v i)) * μ ≤ ENNReal.ofReal (Real.exp ((B + b) * x)) := by
  have hC := Real.iSup_le hv hB
  refine ⟨fun i ↦ le_ciSup ⟨B * x, by rintro _ ⟨j, rfl⟩; exact hv j⟩ i, ?_⟩
  rw [add_mul]
  constructor
  · refine add_le_add hC ?_
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := μ)) with h | h
    · rwa [← h, Real.log_zero]
    apply (Real.log_le_iff_le_exp h).2
    simpa using (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ).trans
      ((ENNReal.toReal_ofReal (Real.exp_pos m).le).le.trans (Real.exp_le_exp.2 hm))
  · refine (mul_le_mul' le_rfl hμ).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (add_le_add hC hm))

/-- Core `lem:component-cost`. The constant is chosen before `γ`, the system, the label and
the domain of evaluation. The estimate on (K1)–(K3) is an input. The box estimate uses the
regime of `prop:box-denominator` at every field in the domain. -/
theorem exists_eventually_componentCost_le {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {c₉ Cd : ℝ} {Mmin : ℕ}
    {ρmin : ℕ → ℝ} (hK : K.IsBoxDenominatorConstants hr hG eMc c₉ Cd Mmin ρmin)
    (hL : 1 < L) {M : ℕ} (hM : Mmin ≤ M) {M₀ γ₀ Cₗ : ℝ} (hM₀ : 0 < M₀)
    (hγ₀ : 0 < γ₀) (hCₗ : 0 ≤ Cₗ) (a₀ b₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : AdmissibleConstants,
      0 < a.p₀ ∨ a.p₀ = 0 ∧ ρmin M ≤ M₀ * a.A₀ →
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → S.M = M →
    ∀ (hL₂₈ : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G) {n : ℕ}
      {ℓ : Label S.toCubeSystem n} {P : ROperationParams} {X : Finset (S.pi n ℓ.ord_le).Idx}
      (hX : ℓ.IsSmallOld P.toOperationParams X) (ρ : ℓ.RChoice) (hLR : 27 < S.L * S.R n)
      (κ : ℕ × Finset (Site S.size) → ℝ) (A : Finset (TermIndex S.toCubeSystem))
      (D : Set (ℓ.ComponentCostPoint P X 𝔫)),
      X ∈ ρ.treated → ℓ.IsolatedRelics → 𝔫.HasSystemNumbers n → P.M₀ = M₀ →
      P.depth = S.depth a ĝ n → (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
      ComponentCostPoint.HasLabelCostBound D ρ A Cₗ (Real.log (ĝ n ^ (-2 : ℤ))) a.r →
      (∀ p ∈ D, ℓ.DenominatorHyp K hr hG eMc a γ S ĝ 𝔫 P X p.V) →
      (∀ p ∈ D, ∀ m hm s, ‖LieSpace.val (p.centre.coord m hm s)‖ ≤ P.δ' (P.oldOrder n + m)) →
    ∀ (t : ℕ → ℝ≥0∞) (R : SignedPerm (Fin 4)),
      (∀ p : D, hX.costAt hL₂₈ ρ hLR a₀ b₀ κ A (c₉ * (S.M : ℝ)⁻¹ ^ 10) p.1 ≤
        hX.componentCost hL₂₈ ρ hLR a₀ b₀ κ A (c₉ * (S.M : ℝ)⁻¹ ^ 10) D) ∧
      hX.componentCost hL₂₈ ρ hLR a₀ b₀ κ A (c₉ * (S.M : ℝ)⁻¹ ^ 10) D +
          Real.log (hX.treatedMass hL₂₈ 𝔫 t R γ₀).toReal ≤
        C * (Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) * P.depth) ∧
      ENNReal.ofReal (Real.exp
          (hX.componentCost hL₂₈ ρ hLR a₀ b₀ κ A (c₉ * (S.M : ℝ)⁻¹ ^ 10) D)) *
          hX.treatedMass hL₂₈ 𝔫 t R γ₀ ≤
        ENNReal.ofReal (Real.exp (C * (Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) * P.depth))) := by
  classical
  obtain ⟨Cₙ, hn, Hn⟩ := exists_eventually_abs_sum_numberAt_sub_le_of_attached hG hL M a₀ b₀
  obtain ⟨Cₛ, hs, Hs⟩ := exists_eventually_norm_sum_stage_le hG hL M
  obtain ⟨Cₘ, hm, Hm⟩ := exists_eventually_treatedMass_le hG hL M hγ₀
  let Cᵦ : ℝ := 16 * (Module.finrank ℝ (LieSpace hG) + |Real.log (haarDensityZero hG)|) *
    (100 * M) ^ 4 + |Cd| * M ^ 5
  have hb : 0 ≤ Cᵦ := by unfold Cᵦ; positivity
  refine ⟨Cₙ + Cₗ + Cₛ + Cᵦ + Cₘ, by positivity, fun a ha ↦ ?_⟩
  obtain ⟨δ, hδ, Hb⟩ := hK.exists_abs_box_le M hM M₀ hM₀ a ha
  filter_upwards [Hn a, Hs a, Hm a, a.eventually_forall_log_ref (eventually_ge_atTop 1),
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hδ)]
    with γ Hn Hs Hm Hx hγ S ĝ h hg hSL hSM hL₂₈ 𝔫 n ℓ P X hX ρ hLR κ A D
      hρ hℓ h𝔫 hP hN hδ' hl hv hc t R
  let x := Real.log (ĝ n ^ (-2 : ℤ))
  have hx : 1 ≤ x := Hx h hg n ℓ.ord_le
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hpow := Real.rpow_le_rpow_of_exponent_le hx (le_add_of_nonneg_right
    (show (0 : ℝ) ≤ 1 by norm_num) : 4 * a.r ≤ 4 * a.r + 1)
  refine cost_mass_le _ (by positivity) ?_ (by positivity) ?_
    (Hm h hg hSL hSM hL₂₈ 𝔫 hX t R h𝔫 hN hδ')
  · rintro ⟨p, hp⟩
    unfold costAt
    rw [add_mul, add_mul, add_mul]
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
    · unfold componentNumber
      rw [← mul_assoc]
      refine (le_abs_self _).trans (Hn h hg hSL hSM (ρ := ρ) hLR hX hρ hℓ hN
        (w := P.width) (by omega) κ _ (fun _ hq ↦ (mem_filter.1 hq).2.1) ?_)
      exact fun _ hq ↦ parent_mem_of_attached hX (mem_filter.1 hq).2.2
    · rw [← mul_assoc]
      exact (hl p hp).trans (by gcongr)
    · have hstage := Hs h hg hSL hSM hL₂₈ 𝔫 hX p.centre p.centre.coord p.centre.data.toComplex
        (fun m ↦ ℓ.outerCentralBonds X _ (hX.isActive.oldOrder_add_lt m.2)) hN
        (fun m hmn s ↦ (hc p hp m hmn s).trans_eq (hδ' _ hmn.le)) (fun m ↦
          inter_subset_right.trans (Scales.bondsMeeting_mono (fun z hz ↦
            mem_inter.2 ⟨mem_compl.2 (mem_sdiff.1 hz).2, (mem_sdiff.1 hz).1⟩)))
      rw [← mul_assoc]
      refine (Complex.re_le_norm _).trans (le_trans (le_of_eq (congrArg norm ?_)) hstage)
      refine sum_congr rfl fun m _ ↦ ?_
      have hj := hX.isActive.oldOrder_add_lt m.2
      rw [stageConstant, h𝔫.g_eq _ hj.le, h𝔫.ε_eq _ hj.le,
        ENNReal.toReal_ofReal (S.ε_pos _ (hj.le.trans ℓ.ord_le)).le,
        mul_comm (↑(#(ℓ.outerCentralBonds X _ hj)) : ℝ)]
    · have hbox := Hb hSM hP ((hv p hp).mono hγ) p.R
      refine le_trans ?_ (hbox.trans ?_)
      · unfold ComponentCostPoint.boxCost
        refine add_le_add ?_ (le_abs_self _)
        split
        · exact le_abs_self _
        · exact abs_nonneg _
      · have h₁ : x ≤ x ^ (4 * a.r + 1) := by
          exact (Real.rpow_one x).symm.le.trans
            (Real.rpow_le_rpow_of_exponent_le hx (by linarith [a.two_le_r]))
        exact mul_le_mul_of_nonneg_left (h₁.trans (le_mul_of_one_le_right (by positivity)
          (by exact_mod_cast P.one_le_depth))) hb
  · rw [← mul_assoc]
    gcongr

end IsSmallOld

end CoreLean.WilsonLoop.Label
