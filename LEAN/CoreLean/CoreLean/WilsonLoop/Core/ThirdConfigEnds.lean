module

public import CoreLean.WilsonLoop.Core.ThirdConfigInputsSource
public import CoreLean.WilsonLoop.Core.StageFrameLinksSum

/-!
# Endpoint comparison in the third configuration

## Main statements

* `DomainSeq.sc_centre_of_mem_bondCells` identifies the layer of a site
  with that of the centre of its own averaging cell.
* `stageFineDistance_le_add` compares the actual distances to the changed rows.
* `StageSourceData.thirdStageBound_le_sum` supplies the shift in
  `ThirdRowEstimates.of_cells`.

## Implementation notes

The two centres can have different layers. In the preceding layer the
averaging cell can contain several determining cells. We use the separation
of successive domains for the lower bound on their common layer and route
both weighted distances through an end in the current domain.

## References

Core `lem:distance`, `lem:stage-frame` (ii), `prop:third-configuration` (ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid RetainedSmallField

/-- On either cell of a layer bond, the layer is constant even if it is
the preceding one (Core `eq:cells`, `prop:third-configuration` (ii)). -/
theorem DomainSeq.sc_centre_of_mem_bondCells {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
    (D : DomainSeq S e he R) (hRM : 2 * S.L ≤ R * S.L ^ e)
    {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)} {x : Site S.size}
    (hb : b ∈ D.layerBonds i hi) (hx : x ∈ S.bondCells hi b) :
    D.toDomSeq.sc ((S.cells i hi).centre ((S.cells i hi).cubeOf x)) = D.toDomSeq.sc x := by
  by_cases h : i ≤ D.toDomSeq.sc x
  · exact D.sc_centre_cubeOf h
  have hn : x ∉ D.Ω i := fun hm ↦ h ((D.toDomSeq.mem_iff x i).1 hm)
  have hc := mt ((D.isUnion_cells hi).mem_iff_centre x).2 hn
  have hy : (S.cells i hi).centre ((S.cells i hi).cubeOf x) ∈ S.bondCells hi b := by
    rw [Scales.mem_bondCells, cubeOf_centre]
    exact Scales.mem_bondCells.1 hx
  have hl {z} (hz : z ∈ S.bondCells hi b) (ho : z ∉ D.Ω i) :
      D.toDomSeq.sc z = i - 1 := by
    have hp := (D.toDomSeq.mem_iff z (i - 1)).1 (D.bondCells_subset_Ω_pred hRM hi hb hz)
    have ht : ¬ i ≤ D.toDomSeq.sc z := fun hle ↦ ho ((D.toDomSeq.mem_iff z i).2 hle)
    omega
  exact (hl hy hc).trans (hl hx hn).symm

namespace Label.AreSmallOld

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ : Finset (C.pi n ℓ.ord_le).Idx}
  {T : ChainStageData ℓ} {p : MoveExcessParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} {ϑ : ℝ}
  {x y : Site C.size}

local notation "old" => chainOldSeq h𝒳 hL
local notation "weight" => stageBoxWeight ℓ P ν
local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "stageSeq" hX:arg m:arg =>
  LocalisedSetting.D' (stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX m)
local notation "field" => thirdStageBound h𝒳 hL ν T p X ϑ
local notation "loss" => Real.exp (16 * (C.L : ℝ) * FlowNumbers.rate ν)

/-- The distance to the initial centres of the changed rows is Lipschitz
in the stage metric, including when the set is empty (`lem:stage-frame` (ii)). -/
theorem stageFineDistance_le_add (hX : X ∈ 𝒳) {j : ℕ} (hj : j < n) :
    h𝒳.stageFineDistance hX hL 𝔫 y j ≤
      h𝒳.stageFineDistance hX hL 𝔫 x j + (stageSeq hX (j - ord)).siteDist y x := by
  let D := stageSeq hX (j - ord)
  let B := ℓ.stageFineBonds P.toOperationParams X j hj
  unfold stageFineDistance
  rw [dite_eq_left hj, dite_eq_left hj]
  rcases B.eq_empty_or_nonempty with hb | ⟨u, hu⟩
  · unfold B at hb
    simpa only [hb, coe_empty, Set.image_empty, Real.sInf_empty, zero_add] using
      D.siteDist_nonneg y x
  rw [← sub_le_iff_le_add]
  refine le_csInf ⟨_, Set.mem_image_of_mem _ hu⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  rw [sub_le_iff_le_add, add_comm]
  exact (csInf_le ⟨0, by rintro _ ⟨w, -, rfl⟩; exact D.siteDist_nonneg _ _⟩
    (Set.mem_image_of_mem _ hv)).trans (D.siteDist_triangle y x _)

private theorem stageBoxWeight_le (hδ : 0 ≤ ν.rate) (hd : dinf x y ≤ 2 * C.L ^ n) :
    weight X x ≤ loss * weight X y := by
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have ha : 0 < (C.L : ℝ) ^ n := pow_pos (by linarith) _
  have hw : 0 ≤ weight X y := supOn_nonneg fun _ ↦ Real.exp_nonneg _
  refine (supOn_le_iff (mul_nonneg (Real.exp_nonneg _) hw)).2 fun u hu ↦ ?_
  have hd' : (dinf u y : ℝ) / (C.L : ℝ) ^ n ≤ (dinf u x : ℝ) / (C.L : ℝ) ^ n + 2 := by
    rw [div_le_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne']
    exact_mod_cast (dinf_triangle u x y).trans (Nat.add_le_add_left hd _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_supOn (a := u) (f := fun v ↦
    Real.exp (-(ν.rate / 2) * ((dinf v y : ℝ) / (C.L : ℝ) ^ n))) hu) (Real.exp_nonneg _))
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hL₁ hδ, hδ, mul_le_mul_of_nonneg_left hd' hδ]

private theorem stageFineDistance_le_of_row (hX : X ∈ 𝒳)
    (hm : P.depth + 2 ≤ C.R n) (he : h𝒳.IsThirdExponentBond hL T.χ i hi b)
    {z w : Site C.size} (hz : z ∈ C.bondCells hi b)
    (hw : w ∈ ℓ.stageCells P.toOperationParams X) (hd : dinf z w ≤ 2 * C.L ^ sc w)
    (hx : x ∈ C.bondCells hi b) (hy : y ∈ C.bondCells hi b) {j : ℕ} (hj : j < n) :
    h𝒳.stageFineDistance hX hL 𝔫 y j ≤ h𝒳.stageFineDistance hX hL 𝔫 x j + 16 * C.L := by
  let D := stageSeq hX (j - ord)
  refine (stageFineDistance_le_add hX hj).trans (add_le_add_right ?_ _)
  have key (v) (hv : v ∈ ℓ.Ω i) (hc : v ∈ C.bondCells hi b) :
      D.siteDist y x ≤ 16 * C.L := by
    obtain ⟨hreg, hfar, -⟩ := he.stage_cells hX hw hd hz hc
    have hle : i ≤ D.toDomSeq.sc v := (ℓ.le_sc_iff.2 hv).trans
      (stageObservation_layer_le hm hreg hfar _)
    have hdist (u) (hu : u ∈ C.bondCells hi b) : D.siteDist v u ≤ 4 * 2 * C.L := by
      simpa using D.siteDist_le_of_dinf_le (c := 2)
        (C.mul_L_le_mul_pow (by decide) 𝔫.one_le_eMc)
        ((Scales.dinf_le_two_mul_of_mem_bondCells hc hu).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hle)))
    refine (D.siteDist_triangle y v x).trans ?_
    rw [DomainSeq.siteDist_comm _ y v]
    linarith only [hdist x hx, hdist y hy]
  exact ((DomainSeq.mem_layerBonds _).1 he.1).1.elim
    (fun h ↦ key _ h (C.centre_mem_bondCells_left hi b))
    (fun h ↦ key _ h (C.centre_mem_bondCells_right hi b))

local notation "stages" => StageSourceData (P := P) 𝒳 ν Y₁ T p

private theorem thirdStageBound_le_mul (H : stages) (hϑ : 0 ≤ ϑ)
    (hX : X ∈ 𝒳) (hY : X ⊆ Y₁) (hs : sc y = sc x)
    (ho : (old).spacingAt y = (old).spacingAt x) (hd : dinf x y ≤ 2 * C.L ^ n)
    (ht : ∀ j < n, T.d X y j ≤ T.d X x j + 16 * C.L) :
    field x ≤ loss * field y := by
  have hδ := H.rate
  have hl : 1 ≤ loss := Real.one_le_exp (by positivity)
  have hp := ℓ.toDomainSeq.spacingAt_pos x
  have hu : ℓ.toDomainSeq.spacingAt y = ℓ.toDomainSeq.spacingAt x := congrArg C.spacing hs
  unfold thirdStageBound
  rw [ho, hu, hs, mul_add (Real.exp _), mul_left_comm (Real.exp _) T.KE,
    mul_add (Real.exp _), mul_add (Real.exp _)]
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) H.stage)
    (le_mul_of_one_le_left (H.omega X hX hY) hl)
  · exact le_mul_of_one_le_left (mul_nonneg
      (div_nonneg hp.le ((old).spacingAt_pos _).le) H.datum) hl
  · rw [← mul_assoc (Real.exp _), mul_left_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (stageBoxWeight_le hδ hd)
      (div_nonneg hp.le (C.spacing_pos _).le)) hϑ
  rw [mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  rw [← mul_assoc (Real.exp _), mul_left_comm (Real.exp _)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (div_nonneg hp.le (C.spacing_pos _).le)) (H.data j).1
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (ht j (mem_Ico.1 hj).2) hδ]

variable {r : ℝ}

/-- The endpoint hypothesis of `ThirdRowEstimates.of_cells`, even without
the refinement or domain tests. The parameter `r` covers both the full
rate in `lem:stage-frame` (ii) and the factor `7/8` of `field_from_layer`. -/
theorem StageSourceData.thirdStageBound_le_sum (H : stages) (hϑ : 0 ≤ ϑ)
    (hm : P.depth + 2 ≤ C.R n) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ X, ∀ hX : X ∈ 𝒳, ∀ y, ∀ j < n,
      T.d X y j = r * h𝒳.stageFineDistance hX hL 𝔫 y j)
    (hs : ∀ X ∈ 𝒳, ∀ y, T.χ X y ≠ 0 → X ⊆ Y₁ ∧
      ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ 2 * C.L ^ sc z)
    (he : h𝒳.IsThirdExponentBond hL T.χ i hi b) (hX : X ∈ 𝒳)
    (hcut : ∃ z ∈ C.bondCells hi b, T.χ X z ≠ 0) (hx : x ∈ C.bondCells hi b) :
    field x ≤ loss * ∑ u ∈ ({b.2, b.2 + unit _ b.1} : Finset (Site (C.cellNum i))),
      field ((C.cells i hi).centre u) := by
  obtain ⟨z, hz, hχ⟩ := hcut
  obtain ⟨hY, w, hw, hw'⟩ := hs X hX z hχ
  let u := (C.cells i hi).cubeOf x
  let y := (C.cells i hi).centre u
  have hy : y ∈ C.bondCells hi b := by
    rw [Scales.mem_bondCells, cubeOf_centre]
    exact Scales.mem_bondCells.1 hx
  have hu : u ∈ ({b.2, b.2 + unit _ b.1} : Finset (Site (C.cellNum i))) := by
    exact Finset.mem_insert.mpr ((Scales.mem_bondCells.1 hx).imp_right Finset.mem_singleton.mpr)
  have hn := DomainSeq.le_of_mem_layerBonds (D := ℓ.toDomainSeq)
    (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) he.1
  refine le_trans (thirdStageBound_le_mul H hϑ hX hY (y := y)
    (ℓ.toDomainSeq.sc_centre_of_mem_bondCells C.two_mul_L_le_mul_pow_eM he.1 hx)
    (congrArg C.spacing ((old).sc_centre_of_mem_bondCells C.two_mul_L_le_mul_pow_eM
      he.mem_old_layer hx))
    ((Scales.dinf_le_two_mul_of_mem_bondCells hx hy).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hn))) ?_) ?_
  · intro j hj
    rw [hd X hX _ _ hj, hd X hX _ _ hj]
    refine (mul_le_mul_of_nonneg_left
      (stageFineDistance_le_of_row hX hm he hz hw hw' hx hy hj) hr.1).trans ?_
    rw [mul_add]
    exact add_le_add_right (mul_le_of_le_one_left (by positivity) hr.2) _
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun v _ ↦
      (thirdStageEnd_costs (h𝒳 := h𝒳) (hL := hL) (hi := hi) H hϑ hX hY v).1) hu)
        (Real.exp_nonneg _)

variable {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {ω : Finset (C.pi n ℓ.ord_le).Idx → ℝ} {KE : ℝ} {δ : ℕ → ℝ} {δmax ς r' : ℝ}

variable (h𝒳 hL 𝔫 r χ ω KE δ δmax ς r') in
/-- Stage data for `prop:chain-excess` using the actual initial centres of
`lem:stage-frame` (ii). The rate multiplier is applied only to the stage
distances. The top datum is separate, so the stage sequence stops before `n`. -/
def thirdStageData : ChainStageData ℓ where
  χ := χ
  d X x j := if hX : X ∈ 𝒳 then r * h𝒳.stageFineDistance hX hL 𝔫 x j else 0
  ω := ω
  KE := KE
  δ j := if j < n then δ j else 0
  δmax := δmax
  ς := ς
  r' := r'

local notation "data₁" => thirdStageData h𝒳 hL 𝔫 r χ ω KE δ δmax ς r'

@[simp] theorem thirdStageData_distance (hX : X ∈ 𝒳) (j : ℕ) :
    (data₁).d X x j = r * h𝒳.stageFineDistance hX hL 𝔫 x j :=
  dite_eq_left hX

/-- Build the source hypotheses at the distances used for the endpoint
comparison. Only the bounds below the top scale are needed for the stage
data, as in `prop:third-configuration`. -/
theorem stageSourceData_thirdStageData (hr : 0 ≤ r) (hν : 0 ≤ ν.rate)
    (hς : 0 ≤ ς) (ht : 0 ≤ r') (hk : 0 ≤ KE) (hc : 0 ≤ p.C₃₁)
    (hw : 0 ≤ p.ω) (hn : 0 ≤ p.δ') (hq : 0 ≤ p.q) (hm : 0 ≤ δmax)
    (hd : ∀ j < n, δ j ∈ Set.Icc (0 : ℝ) δmax)
    (ho : ∀ X ∈ 𝒳, X ⊆ Y₁ → 0 ≤ ω X)
    (hb : ∀ X ∈ 𝒳, X ⊆ Y₁ → KE * (P.depth + 1) * (p.δ' + δmax) + ω X ≤ p.q) :
    StageSourceData (P := P) 𝒳 ν Y₁ data₁ p where
  rate := hν
  size := hς
  third := ht
  stage := hk
  coeff := hc
  tail := hw
  datum := hn
  error := hq
  data j := by
    change (if j < n then δ j else 0) ∈ Set.Icc (0 : ℝ) δmax
    split
    · exact hd _ ‹_›
    exact ⟨le_rfl, hm⟩
  distance X hX _ y j _ := by
    rw [thirdStageData_distance hX]
    exact mul_nonneg hr (stageFineDistance_nonneg _)
  omega := ho
  budget := hb

end Label.AreSmallOld

end CoreLean.WilsonLoop
