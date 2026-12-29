module

public import CoreLean.WilsonLoop.Core.StageFrameReadyDistance

/-!
# Observation estimates for the rows in the stage frame

## Main statements

`stageRowEstimates` reduces the row estimates to the support of the ordinary
rows, their input budgets, the box rows, and unweighted strip estimates.
`stageFrameOmega` is the remainder of Core `lem:stage-frame` (ii).

## Implementation notes

Use the distances of the refined sequence for each individual stage.
The two boundary weights pay for the comparison at the box stage. The
ordinary comparison at the hole already has exponential decay.

## References

Core `lem:stage-frame` (i),(ii), `eq:boundary-norm`, `prop:third-configuration`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks SmallFieldBlocks LocalisedSetting SupportField

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {x : Site C.size}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "σ" => C.M * C.R (ord + 1) * C.L ^ (ord + 1)
local notation "Mc" => C.L ^ (CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))

variable (h𝒳 hL 𝔫 hX) in
/-- Distance to the initial centres of the changed rows in the refinement of
stage `j - h`. When there are no rows the convention is zero. -/
def stageFineDistance (x : Site C.size) (j : ℕ) : ℝ :=
  if hj : j < n then sInf ((fun b : Fin 4 × Site (C.cellNum j) ↦
    (Rₘ (j - ord)).D'.siteDist x ((C.cells j (hj.le.trans ℓ.ord_le)).centre b.2)) ''
      (ℓ.stageFineBonds P.toOperationParams X j hj : Set _)) else 0

/-- Nonnegativity also for an empty set of changed rows. -/
theorem stageFineDistance_nonneg (j : ℕ) : 0 ≤ h𝒳.stageFineDistance hX hL 𝔫 x j := by
  unfold stageFineDistance
  split
  · exact Real.sInf_nonneg (by rintro _ ⟨b, -, rfl⟩; exact DomainSeq.siteDist_nonneg _ _ _)
  exact le_rfl

/-- The three error terms per link in `ω_X` of Core `lem:stage-frame` (ii).
The arguments are `a = a_⋆ + t`, `b = t + 𝔪₂ + δ'_n` and `q = C₃₁ (r_h + δ'_n)`. -/
def stageStripError (C : CubeSystem) (P : ROperationParams) (n : ℕ)
    (δ₂ δ a b q : ℝ) : ℝ :=
  Real.exp (-(δ₂ * (C.M * C.R (P.oldOrder n + 1) : ℝ)) / 4) * a +
  Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ)) / 4) * q +
  Real.exp (-(δ * (C.M * C.R n : ℝ)) / 4) * b

/-- The remainder `ω_X` of Core `lem:stage-frame` (ii), with the depth factor. -/
def stageFrameOmega (C : CubeSystem) (P : ROperationParams) (n : ℕ)
    (K δ₂ δ a b q : ℝ) : ℝ :=
  K * (P.depth + 1) * stageStripError C P n δ₂ δ a b q

/-- Charge the inner and outer terms in the product estimate to `ω_X`. -/
theorem stageStripError_le_stageFrameOmega {K δ₂ δ a b q H Cl Cfl : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hK : 4 * Cfl * (1 + Cl) * H ≤ K) :
    2 * (P.depth + 1) * (2 * Cfl * (1 + Cl) * H * stageStripError C P n δ₂ δ a b q) ≤
      stageFrameOmega C P n K δ₂ δ a b q := by
  unfold stageFrameOmega
  have h : 0 ≤ stageStripError C P n δ₂ δ a b q := by unfold stageStripError; positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (by positivity)) h)
  ring

variable [NeZero N] [CompactSpace G.carrier] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ν : FlowNumbers} {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {U : GField G C.size} {Q Qℝ : Set E}
  {c : ℕ → E → Config N C.size} {D : ℕ → StageFrameData G C.toScales E}
  {p : E} {B H a b δ₂ ϑ C₃₁ rh d₀ : ℝ} {V : ComplexData N C.toScales}

local notation "q₀" => C₃₁ * (rh + P.δ' n)
local notation "err" => stageStripError C P n δ₂ (FlowNumbers.rate ν) a b q₀

omit [NeZero N] [CompactSpace G.carrier] [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- The estimates of `lem:stage-frame` (ii) on a comparison family of
rows. They use only the sign of the rate, so the family need not be
the exponents fed to the flow. -/
theorem stageRowEstimates_of_rate {δ' : ℕ → ℝ} (hn : P.δ' n ≤ δ' n)
    (hm : P.depth + 2 ≤ C.R n)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hbox : ∀ z ∈ ℓ.treatedBox P.toOperationParams X, d₀ * (C.L : ℝ) ^ n ≤ dinf x z)
    (hδ : 0 ≤ ν.rate)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q₀) (hH : 1 ≤ H) (hB : 2 ≤ B) (ht : 0 ≤ ϑ)
    (hi : ∀ m < P.depth, ∀ y ∈ (Rₘ m).plusSites,
      unitNorm ((restrict (Rₘ m).X U).extend 1).toConfig ((D m).inner p)
        ((Rₘ m).D.spacingAt y) y ≤ H * (Real.exp (-(δ₂ * (C.M * C.R (ord + 1) : ℝ)) / 4) * a))
    (ho : ∀ m ≤ P.depth, ∀ y ∈ (Rₘ m).boundarySites n (Yₘ m),
      unitNorm ((restrict (Rₘ m).X U).extend 1).toConfig ((D m).outer p)
        ((Rₘ m).D.spacingAt y) y ≤ H * (Real.exp (-(δ₂ * (C.M * C.R (ord + 1) : ℝ)) / 4) * a + b))
    (hh : h𝒳.ThirdStageHole hX hL 𝔫 U V ((D P.depth).base p) ((D P.depth).inner p)
      ((D P.depth).transform p) C₃₁ rh)
    (hsupp : ∀ m < P.depth, ∀ i hi, ∀ l ∈ (Rₘ m).D'.layerBonds i hi,
      l ∈ C.bondsWithin i hi (Rₘ m).Y → (D m).exponent p i l.1 l.2 ≠ 0 →
      (∃ hi' : i < n, i = ord + m ∧ l ∈ ℓ.stageFineBonds P.toOperationParams X i hi') ∧
      ‖(D m).exponent p i l.1 l.2‖ ≤ B * δ' (ord + m))
    (hlast : h𝒳.IsLastStageRows hX hL 𝔫 ϑ V ((D P.depth).base p) ((D P.depth).inner p)
      ((D P.depth).outer p) ((D P.depth).transform p) ((D P.depth).exponent p)) :
    h𝒳.StageRowEstimates hL 𝔫 hX ν Cl Cfl U D p x B
      (2 * Cfl * (1 + Cl) * H * err) ϑ (δ' n) d₀ δ' (h𝒳.stageFineDistance hX hL 𝔫 x) := by
  have hE : 0 ≤ err := by unfold stageStripError; positivity
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have h₁ : Real.exp (-(δ₂ * (C.M * C.R (ord + 1) : ℝ)) / 4) * a ≤ err := by
    unfold stageStripError
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  constructor
  · intro m hm'
    refine ⟨H * err, H * err, by positivity, by positivity, le_of_eq (by ring), ?_, ?_⟩
    · intro y hy
      have hn := unitNorm_nonneg (U := ((restrict (Rₘ m).X U).extend 1).toConfig)
        (c := (D m).inner p) (x := y) ((Rₘ m).D.spacingAt_pos y).le
      rcases hm'.lt_or_eq with h | rfl
      · refine (mul_le_of_le_one_left hn (Real.exp_le_one_iff.2 ?_)).trans
          ((hi m h y hy).trans (mul_le_mul_of_nonneg_left h₁ hH₀))
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (DomainSeq.siteDist_nonneg _ _ _)
      by_cases hz : ∃ z ∈ siteNbhd hole (8 * Mc * C.L ^ ord), dinf y z ≤ 1
      · have hdist := stageObservation_hole (h𝒳 := h𝒳) (hL := hL) (hX := hX) (𝔫 := 𝔫)
          hfar hz P.depth
        have hw : -ν.rate * (Rₘ P.depth).D'.siteDist x y ≤
            -(ν.rate * (C.L * C.M * C.R (ord + 1) : ℝ)) / 4 := by
          linarith [mul_le_mul_of_nonneg_left hdist hδ]
        refine (mul_le_mul (Real.exp_le_exp.mpr hw) (hh.estimate y hy hz) hn
          (Real.exp_pos _).le).trans (le_trans ?_ (le_mul_of_one_le_left hE hH))
        · unfold stageStripError
          exact (le_add_of_nonneg_left (by positivity)).trans
            (le_add_of_nonneg_right (by positivity))
      have hz' (μ z) (hd : dinf y z ≤ 1) : (D P.depth).inner p μ z = 0 :=
        hh.support μ z fun h ↦ hz ⟨z, h, hd⟩
      rw [unitNorm_congr_form (c' := 0) hz', unitNorm_zero, mul_zero]
      positivity
    intro y hy
    have hd := (stageObservation_outer (h𝒳 := h𝒳) (hL := hL) (hX := hX) (𝔫 := 𝔫) hm hx m).1 y hy
    have he := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ)
      ((Rₘ m).D'.siteDist_nonneg x y))
    have he' : Real.exp (-ν.rate * (Rₘ m).D'.siteDist x y) ≤
        Real.exp (-(ν.rate * (C.M * C.R n : ℝ)) / 4) := by
      have h := mul_le_mul_of_nonneg_left hd hδ
      have : 0 ≤ ν.rate * (C.M * C.R n : ℝ) := by positivity
      exact Real.exp_le_exp.mpr (by linarith)
    refine (mul_le_mul_of_nonneg_left (ho m hm' y hy) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hH₀
    unfold stageStripError
    exact add_le_add ((mul_le_of_le_one_left (by positivity) he).trans
      (le_add_of_nonneg_right (by positivity))) (mul_le_mul_of_nonneg_right he' hb)
  · intro m hm i hi l hl hy hne
    obtain ⟨⟨hi', rfl, hs'⟩, hs⟩ := hsupp m hm i hi l hl hy hne
    refine ⟨rfl, ?_, hs⟩
    rw [stageFineDistance, dite_eq_left hi', Nat.add_sub_cancel_left]
    exact csInf_le ⟨0, by rintro _ ⟨b, -, rfl⟩; exact DomainSeq.siteDist_nonneg _ _ _⟩
      (Set.mem_image_of_mem _ hs')
  intro i hi l hl hy hne
  obtain ⟨hzero, hsize⟩ := hlast.box i hi l hl hy
  refine ⟨stageObservation_box hbox hl (by_contra fun h ↦ hne (hzero h)), hsize.trans ?_⟩
  have := P.δ'_pos n
  have := C.spacing_pos i
  have := C.spacing_pos n
  rw [mul_assoc, ← mul_add]
  gcongr

/-- Core `lem:stage-frame` (ii). Allow the ordinary exponents to be bounded
on complex discs. Only the threshold used at the last step must dominate
the box threshold of `IsLastStageRows`. -/
theorem stageRowEstimates_of_le {δ' : ℕ → ℝ} (hn : P.δ' n ≤ δ' n)
    (hm : P.depth + 2 ≤ C.R n)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hbox : ∀ z ∈ ℓ.treatedBox P.toOperationParams X, d₀ * (C.L : ℝ) ^ n ≤ dinf x z)
    (hr : ∀ m ≤ P.depth, (D m).Ready (Rₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ m)
      Q Qℝ Cl Cfl cg Cβ (c m))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q₀) (hH : 1 ≤ H) (hB : 2 ≤ B) (ht : 0 ≤ ϑ)
    (hi : ∀ m < P.depth, ∀ y ∈ (Rₘ m).plusSites,
      unitNorm ((restrict (Rₘ m).X U).extend 1).toConfig ((D m).inner p)
        ((Rₘ m).D.spacingAt y) y ≤ H * (Real.exp (-(δ₂ * (C.M * C.R (ord + 1) : ℝ)) / 4) * a))
    (ho : ∀ m ≤ P.depth, ∀ y ∈ (Rₘ m).boundarySites n (Yₘ m),
      unitNorm ((restrict (Rₘ m).X U).extend 1).toConfig ((D m).outer p)
        ((Rₘ m).D.spacingAt y) y ≤ H * (Real.exp (-(δ₂ * (C.M * C.R (ord + 1) : ℝ)) / 4) * a + b))
    (hh : h𝒳.ThirdStageHole hX hL 𝔫 U V ((D P.depth).base p) ((D P.depth).inner p)
      ((D P.depth).transform p) C₃₁ rh)
    (hsupp : ∀ m < P.depth, ∀ i hi, ∀ l ∈ (Rₘ m).D'.layerBonds i hi,
      l ∈ C.bondsWithin i hi (Rₘ m).Y → (D m).exponent p i l.1 l.2 ≠ 0 →
      (∃ hi' : i < n, i = ord + m ∧ l ∈ ℓ.stageFineBonds P.toOperationParams X i hi') ∧
      ‖(D m).exponent p i l.1 l.2‖ ≤ B * δ' (ord + m))
    (hlast : h𝒳.IsLastStageRows hX hL 𝔫 ϑ V ((D P.depth).base p) ((D P.depth).inner p)
      ((D P.depth).outer p) ((D P.depth).transform p) ((D P.depth).exponent p)) :
    h𝒳.StageRowEstimates hL 𝔫 hX ν Cl Cfl U D p x B
      (2 * Cfl * (1 + Cl) * H * err) ϑ (δ' n) d₀ δ' (h𝒳.stageFineDistance hX hL 𝔫 x) :=
  stageRowEstimates_of_rate hn hm hx hfar hbox (hr _ le_rfl).rate ha hb hq hH hB ht hi ho hh
    hsupp hlast

/-- Core `lem:stage-frame` (ii), input estimates at the observation site.
The ordinary rows are supported on `𝖻(D_j)`. The box support and the size
at each scale are supplied by `IsLastStageRows`. -/
theorem stageRowEstimates (hp : p ∈ Q) (hm : P.depth + 2 ≤ C.R n)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hbox : ∀ z ∈ ℓ.treatedBox P.toOperationParams X, d₀ * (C.L : ℝ) ^ n ≤ dinf x z)
    (hr : ∀ m ≤ P.depth, (D m).Ready (Rₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ m)
      Q Qℝ Cl Cfl cg Cβ (c m))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q₀) (hH : 1 ≤ H) (hB : 2 ≤ B) (ht : 0 ≤ ϑ)
    (hi : ∀ m < P.depth, ∀ y ∈ (Rₘ m).plusSites,
      unitNorm ((restrict (Rₘ m).X U).extend 1).toConfig ((D m).inner p)
        ((Rₘ m).D.spacingAt y) y ≤ H * (Real.exp (-(δ₂ * (C.M * C.R (ord + 1) : ℝ)) / 4) * a))
    (ho : ∀ m ≤ P.depth, ∀ y ∈ (Rₘ m).boundarySites n (Yₘ m),
      unitNorm ((restrict (Rₘ m).X U).extend 1).toConfig ((D m).outer p)
        ((Rₘ m).D.spacingAt y) y ≤ H * (Real.exp (-(δ₂ * (C.M * C.R (ord + 1) : ℝ)) / 4) * a + b))
    (hh : h𝒳.ThirdStageHole hX hL 𝔫 U V ((D P.depth).base p) ((D P.depth).inner p)
      ((D P.depth).transform p) C₃₁ rh)
    (hs : ∀ m < P.depth, (D m).b ≤ B * P.δ' (ord + m))
    (hsupp : ∀ m < P.depth, ∀ i hi, ∀ l ∈ (Rₘ m).D'.layerBonds i hi,
      l ∈ C.bondsWithin i hi (Rₘ m).Y → (D m).exponent p i l.1 l.2 ≠ 0 →
      ∃ hi' : i < n, i = ord + m ∧ l ∈ ℓ.stageFineBonds P.toOperationParams X i hi')
    (hlast : h𝒳.IsLastStageRows hX hL 𝔫 ϑ V ((D P.depth).base p) ((D P.depth).inner p)
      ((D P.depth).outer p) ((D P.depth).transform p) ((D P.depth).exponent p)) :
    h𝒳.StageRowEstimates hL 𝔫 hX ν Cl Cfl U D p x B
      (2 * Cfl * (1 + Cl) * H * err) ϑ (P.δ' n) d₀ P.δ' (h𝒳.stageFineDistance hX hL 𝔫 x) := by
  refine stageRowEstimates_of_le le_rfl hm hx hfar hbox hr ha hb hq hH hB ht hi ho hh ?_ hlast
  intro m h i hi l hl hy hn
  exact ⟨hsupp m h i hi l hl hy hn,
    (((hr m h.le).inputs.rows p hp).norm_le _ _ _ hl hy).trans (hs m h)⟩

end CoreLean.WilsonLoop.Label.AreSmallOld
