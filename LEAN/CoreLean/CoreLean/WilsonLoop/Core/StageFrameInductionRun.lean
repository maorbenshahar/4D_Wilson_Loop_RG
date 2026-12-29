module

public import CoreLean.WilsonLoop.Core.StageFrameInductionLink

/-!
# Downward induction on the configurations in the frame

## Main definitions

`StageFrameData` holds the data chosen at a stage. `Ready` gives the tests before the
link is taken, and `State` its conclusions. `IsStageFrameRun` relates consecutive links.

## Main statements

`exists_stageFrameRun` constructs all the links from the last state and a construction
of the preceding data. `stageBudget_le` controls the affine recurrence independently
of the number of stages.

## Implementation notes

The affine recurrence concerns the form estimates. The current constant is kept
separate. The estimates on a link use the same maps and constants at every depth.

## References

Core `lem:stage-frame` (i), `eq:link-smallness`, `lem:chain-link`, `lem:frame-base`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LocalisedSetting SupportField

/-- Majorant for the first and third base constants after stages `N,…,m` in
`lem:stage-frame` (d). The cost at stage `i` is `C_fl s_i`. -/
def stageBudget (N : ℕ) (cost : ℕ → ℝ) (τ : ℝ) (m : ℕ) : ℝ :=
  (∏ i ∈ Ico m (N + 1), (1 + cost i)) * (1 + τ) - 1

@[simp] theorem stageBudget_start (N : ℕ) (cost : ℕ → ℝ) (τ : ℝ) :
    stageBudget N cost τ (N + 1) = τ := by simp [stageBudget]

/-- One downward step of the affine recurrence of `lem:stage-frame` (d). -/
theorem stageBudget_step {N m : ℕ} (hm : m ≤ N) (cost : ℕ → ℝ) (τ : ℝ) :
    stageBudget N cost τ m =
      (1 + cost m) * stageBudget N cost τ (m + 1) + cost m := by
  rw [stageBudget, prod_eq_prod_Ico_succ_bot (Nat.lt_succ_of_le hm), stageBudget]
  ring

/-- Every suffix product is at most `e` and the resulting base bound is small with
the initial value and the total cost, as in `lem:stage-frame` (d). -/
theorem stageBudget_le {N : ℕ} {cost : ℕ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hc : ∀ i ≤ N, 0 ≤ cost i) (hs : ∑ i ∈ range (N + 1), cost i ≤ 1) (m : ℕ) :
    (∏ i ∈ Ico m (N + 1), (1 + cost i)) ≤ Real.exp 1 ∧
      stageBudget N cost τ m ≤ Real.exp 1 * (τ + ∑ i ∈ range (N + 1), cost i) := by
  let a := ∑ i ∈ range (N + 1), cost i
  have h₀ : 0 ≤ a := sum_nonneg fun i hi ↦ hc i (Nat.le_of_lt_succ (mem_range.mp hi))
  have hp : (∏ i ∈ Ico m (N + 1), (1 + cost i)) ≤ Real.exp a := by
    rw [show Real.exp a = ∏ i ∈ range (N + 1), Real.exp (cost i) from Real.exp_sum _ _]
    refine (prod_le_prod₀ (g := fun i ↦ Real.exp (cost i)) ?_ ?_).trans ?_
    · exact fun i hi ↦ add_nonneg zero_le_one (hc i (Nat.le_of_lt_succ (mem_Ico.mp hi).2))
    · exact fun i _ ↦ (add_comm _ _).le.trans (Real.add_one_le_exp _)
    · exact prod_le_prod_of_subset_of_one_le₀
        (fun i hi ↦ mem_range.mpr (mem_Ico.mp hi).2)
        (fun i _ ↦ (Real.exp_pos _).le)
        (fun i hi _ ↦ Real.one_le_exp (hc i (Nat.le_of_lt_succ (mem_range.mp hi))))
  have h₁ := Real.exp_le_exp.mpr (show a ≤ 1 from hs)
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h₂
  refine ⟨hp.trans h₁, le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (add_nonneg hτ h₀))⟩
  unfold stageBudget
  linarith only [mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 1 + τ), h₂]

/-- The maps, base and data of one stage of `lem:stage-frame`. The bounds `a` and `b`
apply to the two fields together and the exponent respectively. -/
structure StageFrameData {N : ℕ} (G : GaugeGroup N) (S : Scales) (E : Type) where
  maps : LinkMaps N S G
  base : E → FlowBase N S
  inner : E → Form1 N S.size
  outer : E → Form1 N S.size
  exponent : E → LayerValues (Matrix (Fin N) (Fin N) ℂ) S
  transform : E → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  τ : ℝ
  γ : ℝ
  a : ℝ
  b : ℝ

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {E : Type}
  {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] [NeZero R']
  {𝔖 : LocalisedSetting he R he' R'}

namespace StageFrameData

variable (D : StageFrameData G S E)

/-- The full argument of `lem:chain-link`, with zero fluctuation. -/
def argument (p : E) : LinkArgument N S :=
  stageLinkArgument (D.base p) (D.inner p) (D.outer p) (D.exponent p)

/-- Field of the link in `lem:stage-frame` (i). -/
def field (p : E) : Form1 N S.size :=
  (D.maps.eval D.τ (D.a + D.b) (D.argument p)).field

/-- Configuration of the link on the whole field domain, including the hole. -/
def config (p : E) : Config N S.size :=
  expMul (S.spacing 0 : ℂ) (D.field p) (D.base p).config

/-- Gauge of the link in `lem:stage-frame` (i), including the transformation of its data. -/
def gauge (𝔖 : LocalisedSetting he R he' R') (p : E) :
    Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  𝔖.linkGauge D.maps.move D.maps.exponent D.maps.factor D.maps.gauge
    (D.argument p) (D.transform p)

variable [NeZero N] [CompactSpace G.carrier] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers}
  {U : GField G S.size} {n : ℕ} {Y : Finset (Site S.size)} {P Pℝ : Set E}
  {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {c : E → Config N S.size}

variable (𝔖 n Y hr hG ν Cl Cfl cg Cβ U P Pℝ c) in
/-- The hypotheses of the stage step, before taking the link. The centre, source
and gauge tests are those in `eq:link-smallness` and `lem:collar-flow` (i). -/
structure Ready : Prop where
  inputs : 𝔖.StageLinkInputs n Y hG ν U D.maps.centre D.τ D.γ D.a D.b P Pℝ
    D.base D.inner D.outer D.exponent
  link : ∃ ϑcol ϑf ϑ, 𝔖.AreLinkMaps n Y hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
    (restrict 𝔖.X U) D.maps ∧ D.τ ≤ ϑ ∧ D.a + D.b ≤ ϑ ∧
    ∀ p ∈ P, 𝔖.HasStageRestriction n Y hr hG ν ϑf ϑ (D.a + D.b) U (D.argument p)
      (c p) (D.transform p)
  base_nonneg : 0 ≤ D.τ
  size_nonneg : 0 ≤ D.a + D.b
  gauge_le : D.γ ≤ 1
  rate : 0 ≤ ν.rate
  link_nonneg : 0 ≤ Cl
  flow_nonneg : 0 ≤ Cfl
  volume : 2 ≤ S.mT
  width : 2 * S.L ≤ R' * S.L ^ e'
  collar : 𝔖.D'.HasCollar 𝔖.Y
  reference : IsReferenceField 𝔖 hG D.maps.refConst (restrict 𝔖.X U)
  ref_nonneg : 0 ≤ D.maps.refConst
  vac_nonneg : 0 ≤ ν.a₀v
  vac_le : ν.a₀v ≤ stageLinkRadius hr hG S.L
  bound_nonneg : 0 ≤ D.maps.centre.bound
  radius : D.maps.centre.radius ≤ stageLinkRadius hr hG S.L
  bound : D.maps.centre.bound * D.maps.centre.radius ≤ stageLinkRadius hr hG S.L
  small : D.maps.refConst + 20 * (D.τ + Cfl * stageFlowSize Cl (D.a + D.b)) ≤
    stageLinkRadius hr hG S.L

variable (𝔖 n Y hr hG ν Cl Cfl cg Cβ U P Pℝ c) in
/-- State at the computed maps of `lem:stage-frame` (i). -/
def State : Prop :=
  𝔖.IsStageFrameState n Y hr hG ν Cl Cfl D.τ D.γ (D.a + D.b) U D.maps P Pℝ D.argument
    c D.config (D.gauge 𝔖) D.field cg Cβ

variable {D}

/-- Compute one state from its input tests, including the step at `N` in
`lem:stage-frame`. -/
theorem Ready.state (h : D.Ready 𝔖 hr hG ν U n Y P Pℝ Cl Cfl cg Cβ c) :
    D.State 𝔖 hr hG ν U n Y P Pℝ Cl Cfl cg Cβ c := by
  obtain ⟨_, _, _, hM, hτ, hs, hd⟩ := h.link
  exact hM.exists_stageFrameState (h.inputs.isChainLinkFamily le_rfl) (fun _ _ ↦ rfl)
    hd hτ hs h.base_nonneg h.size_nonneg h.gauge_le h.rate h.link_nonneg h.flow_nonneg
    h.volume h.width h.collar h.reference h.ref_nonneg h.vac_nonneg h.vac_le h.bound_nonneg
    h.radius h.bound h.small

end StageFrameData

namespace Label.AreSmallOld

variable [NeZero N] [CompactSpace G.carrier] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {hX : X ∈ 𝒳} {ν : FlowNumbers}
  {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {U : GField G C.size} {Q Qℝ : Set E}
  {c : ℕ → E → Config N C.size} {W₂ : E → Config N C.size}
  {D : ℕ → StageFrameData G C.toScales E}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X

variable (h𝒳 hL 𝔫 hX ν Cl Cfl cg Cβ U Q Qℝ c W₂ D) in
/-- Successive links in the same frame of Core `lem:stage-frame` (i). The parent
identity holds on the full field, before restriction to the punctured support. -/
structure IsStageFrameRun : Prop where
  state : ∀ m ≤ P.depth, (D m).State (Rₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ m)
    Q Qℝ Cl Cfl cg Cβ (c m)
  parent : ∀ m < P.depth, ∀ p ∈ Q, ((D m).base p).config = (D (m + 1)).config p
  last : ∀ p ∈ Q, ((D P.depth).base p).config = W₂ p

/-- Downward induction in `lem:stage-frame`. The predicate `I` allows one to carry
extra smallness and restriction conditions needed to choose the next inputs. The
step supplies the data before taking the link, and the conclusion includes the
holomorphic families and the estimates after taking it. -/
theorem exists_stageFrameRun {I : ℕ → StageFrameData G C.toScales E → Prop}
    {L : StageFrameData G C.toScales E} (hI : I P.depth L)
    (hN : L.State (Rₘ P.depth) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ P.depth)
      Q Qℝ Cl Cfl cg Cβ (c P.depth))
    (hlast : ∀ p ∈ Q, (L.base p).config = W₂ p)
    (hstep : ∀ m < P.depth, ∀ T : StageFrameData G C.toScales E, I (m + 1) T →
      T.State (Rₘ (m + 1)) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ (m + 1))
        Q Qℝ Cl Cfl cg Cβ (c (m + 1)) →
      ∃ A : StageFrameData G C.toScales E, I m A ∧
        A.Ready (Rₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ m) Q Qℝ Cl Cfl cg Cβ (c m) ∧
        ∀ p ∈ Q, (A.base p).config = T.config p) :
    ∃ D, h𝒳.IsStageFrameRun hL 𝔫 hX ν Cl Cfl cg Cβ U Q Qℝ c W₂ D ∧
      D P.depth = L ∧ ∀ m ≤ P.depth, I m (D m) := by
  have suffix (m) (hm : m ≤ P.depth) :
      ∃ D : ℕ → StageFrameData G C.toScales E, D P.depth = L ∧
        (∀ i, m ≤ i → i ≤ P.depth → I i (D i) ∧
          (D i).State (Rₘ i) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ i)
            Q Qℝ Cl Cfl cg Cβ (c i)) ∧
        ∀ i, m ≤ i → i < P.depth → ∀ p ∈ Q, ((D i).base p).config = (D (i + 1)).config p := by
    induction hm using Nat.decreasingInduction with
    | self =>
      refine ⟨fun _ ↦ L, rfl, ?_, fun i hi hi' ↦ (not_lt_of_ge hi hi').elim⟩
      intro i hi hi'
      obtain rfl := le_antisymm hi' hi
      exact ⟨hI, hN⟩
    | of_succ m hm ih =>
      obtain ⟨D, hD, h, he⟩ := ih
      obtain ⟨h₁, h₂⟩ := h (m + 1) le_rfl hm
      obtain ⟨A, hi, ha, hp⟩ := hstep m hm _ h₁ h₂
      refine ⟨Function.update D m A, by rw [Function.update_of_ne hm.ne', hD], ?_, ?_⟩
      · intro i hmi hi'
        rcases hmi.eq_or_lt with rfl | hmi
        · rw [Function.update_self]
          exact ⟨hi, ha.state⟩
        · rw [Function.update_of_ne hmi.ne']
          exact h i hmi hi'
      · intro i hmi hi'
        rw [Function.update_of_ne (show i + 1 ≠ m by omega)]
        rcases hmi.eq_or_lt with rfl | hmi
        · rwa [Function.update_self]
        · rw [Function.update_of_ne hmi.ne']
          exact he i hmi hi'
  obtain ⟨D, hD, h, he⟩ := suffix 0 (Nat.zero_le _)
  exact ⟨D, ⟨fun i hi ↦ (h i (Nat.zero_le _) hi).2, fun i ↦ he i (Nat.zero_le _),
    by rwa [hD]⟩, hD, fun i hi ↦ (h i (Nat.zero_le _) hi).1⟩

variable (H : h𝒳.IsStageFrameRun hL 𝔫 hX ν Cl Cfl cg Cβ U Q Qℝ c W₂ D)
  {p : E} {m : ℕ}

include H in
/-- The exponential recursion and frame identity of `lem:stage-frame` (i). The
recursion uses the continuation of each link across the hole. -/
theorem IsStageFrameRun.step (hp : p ∈ Q) (hm : m ≤ P.depth) :
    (D m).config p = expMul (C.spacing 0 : ℂ) ((D m).field p)
      (if m + 1 ≤ P.depth then (D (m + 1)).config p else W₂ p) ∧
    EqOnBondsIn (ℓ.stageFrameSupport P.toOperationParams 𝒳 X m) (c m p)
      (((D m).config p).gauge ((D m).gauge (Rₘ m) p)) := by
  have h := H.state m hm
  unfold StageFrameData.State at h
  refine ⟨?_, h.config p hp⟩
  rw [StageFrameData.config]
  split
  · rw [H.parent m (by omega) p hp]
  · obtain rfl := show m = P.depth by omega
    rw [H.last p hp]

local notation "cost" =>
  fun i ↦ Cfl * stageFlowSize Cl (StageFrameData.a (D i) + StageFrameData.b (D i))

include H in
/-- The first and third constants are uniformly small at all sites of each
punctured support, given the affine transfer and a summable flow cost. The middle
constant is the current estimate of `lem:collar-flow` (i). -/
theorem IsStageFrameRun.uniform_base {τ b : ℝ} (hp : p ∈ Q) (hm : m ≤ P.depth)
    (ht : 0 ≤ τ) (hτ : (D P.depth).τ ≤ τ)
    (hnext : ∀ i < P.depth, (D i).τ ≤ stageFormBound Cfl
      (stageFlowSize Cl ((D (i + 1)).a + (D (i + 1)).b)) (D (i + 1)).τ)
    (hc : ∀ i ≤ P.depth, (0 : ℝ) ≤ (cost) i)
    (hs : ∑ i ∈ range (P.depth + 1), (cost) i ≤ b) (hb : b ≤ 1) :
    ∃ A : Form1 N C.size, (∀ d ∈ bondsIn (Rₘ m).X, A d.1 d.2 ∈ G.lieC) ∧
      EqOnBondsIn (Rₘ m).X ((D m).config p)
        (expMul (C.spacing 0 : ℂ) A ((restrict (Rₘ m).X U).extend 1).toConfig) ∧
      ∀ x ∈ (Rₘ m).Y, (Rₘ m).IsBaseBoundAt 𝔫.cubeTest.hG ν.βd
        ((restrict (Rₘ m).X U).extend 1).toConfig A ((D m).config p) x x
        (Real.exp 1 * (τ + b))
        (Cfl * ((D m).maps.refConst + (D m).τ + stageFlowSize Cl ((D m).a + (D m).b)))
        (Real.exp 1 * (τ + b)) := by
  have bound (i) (hi : i ≤ P.depth) :
      stageFormBound Cfl (stageFlowSize Cl ((D i).a + (D i).b)) (D i).τ ≤
        stageBudget P.depth (cost) τ i := by
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [stageBudget_step le_rfl, stageBudget_start, stageFormBound]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hτ (add_nonneg zero_le_one
        (hc _ le_rfl))) _
    | of_succ i hi ih =>
      rw [stageBudget_step hi.le, stageFormBound]
      exact add_le_add_left (mul_le_mul_of_nonneg_left ((hnext i hi).trans ih)
        (add_nonneg zero_le_one (hc _ hi.le))) _
  have h := H.state m hm
  unfold StageFrameData.State at h
  obtain ⟨A, hA, he, hbase⟩ := h.base p hp
  have hle := (bound m hm).trans (((stageBudget_le ht hc (hs.trans hb) m).2).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hs τ) (Real.exp_pos 1).le))
  exact ⟨A, hA, he, fun x hx ↦ (hbase x hx).mono hle le_rfl hle⟩

end Label.AreSmallOld

end CoreLean.WilsonLoop
