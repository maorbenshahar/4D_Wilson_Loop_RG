module

public import CoreLean.WilsonLoop.Core.ThirdConfigEndsForm

/-!
# The two supports in the third source

## Main statements

* `ThirdRowEstimates.enlarge` keeps the rows of the original link and
  accounts for the uncovered ends on a larger support.
* `ThirdRowEstimates.split_on_stencil` gives the input `ThirdSourceSplit`
  of the refined chain estimate for the actual cut-off and its stencil.

## Implementation notes

The gauge estimate has a term proportional to the depth times the largest
stage datum. There is no such lower bound on the field estimate at a given
site. We use the existing budget `q` for the two remainders and compare just
the box terms by the ratio of the units. The change of majorants keeps
`q`, the distances, the rates and the arguments of all three links fixed.

## References

Core `lem:stage-frame` (ii), `prop:third-configuration` (i)–(ii),
`eq:third-objects`, `prop:chain-excess`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid RetainedSmallField

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {T : ChainStageData ℓ} {p : MoveExcessParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {Λ₁ : LinkObjects N C.toScales G} {ϑ a : ℝ}
  {ψ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}

/-- Budget for `prop:chain-excess` on a larger support. Half of `q` pays for
the original stage terms, half is reserved at each end for the remainder.
The stage fields and transformations themselves are unchanged. -/
def ChainStageData.onSupport (T : ChainStageData ℓ) (p : MoveExcessParams)
    (ψ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ) : ChainStageData ℓ :=
  { T with χ := ψ, KE := T.KE / 2, ω := fun _ ↦ p.q / 2 }

/-- Compensate the halving in `ChainStageData.onSupport` and allow for
the ratio of the units at a layer end (`prop:third-configuration` (ii)). -/
def MoveExcessParams.forSupport (p : MoveExcessParams) (L : ℕ) : MoveExcessParams :=
  { p with C₃₁ := p.C₃₁ * (2 * (1 + L)) }

namespace Label.AreSmallOld

local notation "stages" => StageSourceData (P := P) 𝒳 ν Y₁ T p
local notation "U" => ChainStageData.onSupport T p ψ
local notation "p'" => MoveExcessParams.forSupport p (Scales.L (CubeSystem.toScales C))
local notation "cost" => 2 * (1 + (Scales.L (CubeSystem.toScales C) : ℝ))
local notation "old" => chainOldSeq h𝒳 hL
local notation "w" => stageBoxWeight ℓ P ν

/-- The budget of `lem:stage-frame` still holds with the same `q`. -/
theorem StageSourceData.onSupport (H : stages) :
    StageSourceData (P := P) 𝒳 ν Y₁ U p' := by
  refine { H with
    stage := div_nonneg H.stage zero_le_two
    coeff := mul_nonneg H.coeff (by positivity)
    omega := fun _ _ _ ↦ div_nonneg H.error zero_le_two
    budget := ?_ }
  intro X hX hY
  dsimp only [ChainStageData.onSupport, MoveExcessParams.forSupport]
  linarith only [H.budget X hX hY, H.omega X hX hY]

private theorem support_coeff (H : stages) : p.C₃₁ ≤ (p').C₃₁ :=
  le_mul_of_one_le_right H.coeff (by linarith [Nat.cast_nonneg (α := ℝ) C.L])

local notation "field" X:arg => thirdStageBound h𝒳 hL ν U p' X ϑ

private theorem support_field (H : stages) (hX : X ∈ 𝒳) (hY : X ⊆ Y₁) (y : Site C.size) :
    p.q + T.KE * (ℓ.toDomainSeq.spacingAt y / C.spacing n * (w X y * ϑ)) ≤
      2 * (field X) y := by
  have H₀ : StageSourceData (ℓ := ℓ) (P := P) 𝒳 ν Y₁ { T with ω := fun _ ↦ 0 } p :=
    { H with
      omega := fun _ _ _ ↦ le_rfl
      budget := fun X hX hY ↦ (add_le_add le_rfl (H.omega X hX hY)).trans (H.budget X hX hY) }
  have hq := H₀.remainder_nonneg (h𝒳 := h𝒳) (hL := hL) hX hY y
  rw [thirdStageBound_eq]
  dsimp only [ChainStageData.onSupport, MoveExcessParams.forSupport, stageRemainder,
    stageFieldBound] at hq ⊢
  linarith only [hq]

private theorem field_le_support (H : stages) (hX : X ∈ 𝒳) (hY : X ⊆ Y₁) (y : Site C.size) :
    h𝒳.thirdStageBound hL ν T p X ϑ y ≤ 2 * (field X) y := by
  rw [thirdStageBound_eq]
  exact (add_le_add_left (H.remainder_le hX hY y).1 _).trans (support_field H hX hY y)

variable {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
local notation "ends" =>
  ({Prod.snd b, Prod.snd b + unit _ (Prod.fst b)} : Finset (Site (C.cellNum i)))

private theorem old_unit_le (he : h𝒳.IsThirdExponentBond hL T.χ i hi b)
    {u} (hu : u ∈ ends) :
    (old).spacingAt ((C.cells i hi).centre u) ≤
      C.L * ℓ.toDomainSeq.spacingAt ((C.cells i hi).centre u) := by
  have ho := (DomainSeq.mem_layerBonds _).1 he.mem_old_layer
  have hy : (C.cells i hi).centre u ∈ C.bondCells hi b ∧
      (C.cells i hi).centre u ∉ (old).Ω (i + 1) := by
    rcases mem_insert.1 hu with rfl | hu
    · exact ⟨C.centre_mem_bondCells_left hi b, ho.2.1⟩
    obtain rfl := mem_singleton.1 hu
    exact ⟨C.centre_mem_bondCells_right hi b, ho.2.2⟩
  have hs := (ℓ.toDomainSeq.toDomSeq.mem_iff _ (i - 1)).1
    (ℓ.toDomainSeq.bondCells_subset_Ω_pred C.two_mul_L_le_mul_pow_eM hi he.1 hy.1)
  refine (C.spacing_monotone (DomainSeq.sc_le_of_notMem hy.2)).trans ?_
  rw [DomainSeq.spacingAt, ← C.spacing_succ]
  exact C.spacing_monotone (by omega)

private theorem end_le_support (H : stages) (hϑ : 0 ≤ ϑ)
    (he : h𝒳.IsThirdExponentBond hL T.χ i hi b) (hX : X ∈ 𝒳) (hY : X ⊆ Y₁) {u} (hu : u ∈ ends) :
    h𝒳.thirdStageEnd hL ν T p i hi ϑ X u ≤ cost * h𝒳.thirdStageEnd hL ν U p' i hi ϑ X u := by
  let y := (C.cells i hi).centre u
  have hL₁ : (1 : ℝ) ≤ C.L := Nat.one_le_cast.2 C.L_pos
  have hw : 0 ≤ w X y := supOn_nonneg fun _ ↦ Real.exp_nonneg _
  have hK := H.stage
  have hh := H.error
  obtain ⟨hf, hu', -⟩ := thirdStageEnd_costs (h𝒳 := h𝒳) (hL := hL) (hi := hi)
    (H.onSupport (ψ := ψ)) hϑ hX hY u
  change 0 ≤ (field X) y at hf
  have hbox := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (old_unit_le he hu) (C.spacing_pos n).le)
      (mul_nonneg hw hϑ)) hK
  rw [mul_div_assoc] at hbox
  have hq := (H.remainder_le (h𝒳 := h𝒳) (hL := hL) hX hY y).2
  have hsup := mul_le_mul_of_nonneg_left (support_field (h𝒳 := h𝒳) (hL := hL)
    (ψ := ψ) (ϑ := ϑ) H hX hY y) (Nat.cast_nonneg (α := ℝ) C.L)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu' (by positivity))
  rw [thirdStageEnd]
  have hold := field_le_support (h𝒳 := h𝒳) (hL := hL) (ψ := ψ) (ϑ := ϑ) H hX hY y
  dsimp only [y] at *
  split
  · linarith only [hold, hq, hsup, hbox, le_mul_of_one_le_left hh hL₁]
  · linarith only [hold, mul_nonneg (Nat.cast_nonneg (α := ℝ) C.L) hf]

local notation "πₙ" => CubeSystem.pi C n (Label.ord_le ℓ)
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL
  (CubeGrid.unionSites πₙ Y₁)
local notation "J₁" => LinkObjects.argument Λ₁

/-- Row estimates on any larger mask supported in the domain. For an old
stage row both terms of the old charge are paid at the same end. A row
which has only become active under enlargement is either a box row or
zero (`prop:third-configuration` (ii)). -/
theorem ThirdRowEstimates.enlarge
    (R : ThirdRowEstimates h𝒳 hL 𝔫 ν Y₁ Λ₁ T p ϑ) (H : stages) (hϑ : 0 ≤ ϑ)
    (hle : ∀ X ∈ 𝒳, ∀ z, T.χ X z ≠ 0 → ψ X z ≠ 0)
    (hdom : ∀ X ∈ 𝒳, ∀ z, ψ X z ≠ 0 → X ⊆ Y₁) :
    ThirdRowEstimates h𝒳 hL 𝔫 ν Y₁ Λ₁ U p' ϑ := by
  classical
  have hpos (i) : 0 ≤ T.ς * C.spacing i / C.spacing n + p.δ' :=
    add_nonneg (div_nonneg (mul_nonneg H.size (C.spacing_pos i).le) (C.spacing_pos n).le) H.datum
  have hmiss {i hi b} (h : ∀ X ∈ 𝒳, ∀ z ∈ C.bondCells (i := i) hi b, ψ X z = 0) :
      ∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, T.χ X z = 0 :=
    fun X hX z hz ↦ Classical.byContradiction fun hn ↦ hle X hX z hn (h X hX z hz)
  constructor
  · intro i hi b hn
    apply R.off i hi b
    rintro ⟨hb, hs, hd⟩
    refine hn ⟨hb, hs, hd.imp_right ?_⟩
    rintro ⟨X, hX, z, hz, hχ⟩
    exact ⟨X, hX, z, hz, hle X hX z hχ⟩
  · intro i hi b hb hy he hm
    have ho : h𝒳.IsThirdExponentBond hL T.χ i hi b :=
      ⟨he.1, he.2.1, Or.inl (he.2.2.resolve_right (by
        rintro ⟨X, hX, z, hz, hz'⟩
        exact hz' (hm X hX z hz)))⟩
    exact (R.box i hi b hb hy ho (hmiss hm)).trans
      (mul_le_mul_of_nonneg_right (support_coeff H) (ite_nonneg H.third (hpos i)))
  intro i hi b hb hy he hs
  by_cases h : ∃ X ∈ 𝒳, ∃ z ∈ C.bondCells hi b, T.χ X z ≠ 0
  · have ho : h𝒳.IsThirdExponentBond hL T.χ i hi b := ⟨he.1, he.2.1, Or.inr h⟩
    obtain ⟨X, hX, hY, ⟨z, hz, hc⟩, hd⟩ := R.stage i hi b hb hy ho h
    refine ⟨X, hX, hY, ⟨z, hz, hle X hX z hc⟩, hd.trans ?_⟩
    rw [mul_add, mul_add (p').C₃₁]
    refine add_le_add (mul_le_mul_of_nonneg_right (support_coeff H)
      (ite_nonneg (ite_nonneg H.third (hpos i)) le_rfl)) ?_
    change _ ≤ p.C₃₁ * (cost) * _
    rw [mul_assoc, Finset.mul_sum _ _ (cost)]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun _ hu ↦ end_le_support H hϑ ho hX hY hu) H.coeff
  obtain ⟨X, hX, z, hz, hc⟩ := hs
  have hY := hdom X hX z hc
  refine ⟨X, hX, hY, ⟨z, hz, hc⟩, ?_⟩
  have hn (u : Site (C.cellNum i)) :
      0 ≤ h𝒳.thirdStageEnd hL ν U p' i hi ϑ X u := by
    have hh := thirdStageEnd_costs (h𝒳 := h𝒳) (hL := hL) (hi := hi)
      (H.onSupport (ψ := ψ)) hϑ hX hY u
    exact hh.1.trans hh.2.1
  have hC : 0 ≤ (p').C₃₁ := H.coeff.trans (support_coeff H)
  by_cases ho : h𝒳.IsThirdExponentBond hL T.χ i hi b
  · rw [ite_eq_left (ho.2.2.resolve_right h)]
    refine (R.box i hi b hb hy ho (by simpa using h)).trans ?_
    exact mul_le_mul (support_coeff H) (le_add_of_nonneg_right (sum_nonneg fun u _ ↦ hn u))
      (ite_nonneg H.third (hpos i)) hC
  rw [R.off i hi b ho, norm_zero]
  exact mul_nonneg hC (add_nonneg (ite_nonneg (ite_nonneg H.third (hpos i)) le_rfl)
    (sum_nonneg fun u _ ↦ hn u))

/-- Use the actual cut-off in the row hypotheses and the enlarged
Hölder stencil in the form hypotheses. The result has exactly the type
used by `ThirdSourceSplit.hasRefinedLinkSources` in `prop:chain-excess`. -/
theorem ThirdRowEstimates.split_on_stencil
    {F : ThirdSurfaceFields N C} {d₂ : Form1 N C.size}
    {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}
    (R : ThirdRowEstimates h𝒳 hL 𝔫 ν Y₁ Λ₁ T p ϑ) (H : stages)
    (hχ : T.χ = thirdStageCutoffs ℓ P 𝒳 Y₁ hL)
    (hψ : ψ = thirdStageStencil ℓ P 𝒳 hL Y₁)
    (A : ThirdFormEstimates h𝒳 hL 𝔫 ν Y₁ Z Λ₁ { T with χ := ψ } p ϑ T.χ)
    (h₁₃ : (πₙ).unionSites Y₁ ⊆ (πₙ).unionSites Y₃)
    (hϑ : 0 ≤ ϑ) (hϑ' : ϑ ≤ T.ς)
    (ha : (p').C₃₁ * (4 * ((U).KE * (C.L * Real.exp ((1 + 4 * (C.L : ℝ)) * ν.rate)))) ≤ a)
    (hθ : ∀ z ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n)), F.θ z = 0)
    (hJ : (J₁).inner = thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F (ℓ.thirdSurface P 𝒳 Y₁)
      d₂ T.χ aX) :
    ThirdSourceSplit h𝒳 hL 𝔫 ν Y₁ Y₃ Z Λ₁ U p' a := by
  have hr := R.enlarge H hϑ (ψ := ψ)
    (fun X _ z hz ↦ by
      rw [hψ]
      rw [hχ] at hz
      exact thirdStageStencil_ne_zero.2 ⟨z, by simp, hz⟩)
    (fun X hX z hz ↦ by
      rw [hψ] at hz
      exact (thirdStageStencil_region (h𝒳 := h𝒳) hX hz).1)
  refine ThirdFormEstimates.split ?_ hr H.onSupport h₁₃ hϑ' ha hθ hJ
  refine ⟨fun y hy hs ↦ (A.surface y hy hs).trans
    (mul_le_mul_of_nonneg_right (support_coeff H) H.third), A.support, ?_⟩
  intro X hX hY y hy hs
  have hpos : 0 ≤ (field X) y := by
    rw [thirdStageBound_eq]
    refine add_nonneg ((H.onSupport (ψ := ψ)).remainder_nonneg hX hY y) ?_
    have := H.stage
    have := ℓ.toDomainSeq.spacingAt_pos y
    have := C.spacing_pos n
    have hw : 0 ≤ w X y := supOn_nonneg fun _ ↦ Real.exp_nonneg _
    exact mul_nonneg (div_nonneg H.stage zero_le_two) (by positivity)
  refine (A.stage X hX hY y hy hs).trans ?_
  change _ ≤ p.C₃₁ * (cost) * (field X) y
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((field_le_support H hX hY y).trans
    (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) C.L]) hpos)) H.coeff

end Label.AreSmallOld

end CoreLean.WilsonLoop
