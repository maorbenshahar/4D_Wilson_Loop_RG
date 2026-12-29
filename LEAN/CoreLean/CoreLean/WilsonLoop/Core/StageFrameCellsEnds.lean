module

public import CoreLean.WilsonLoop.Core.StageFrameCellsStraight

/-!
# The transformation at a shared stage endpoint

## Main statements

* `exists_stageCutoffGauges_iff` tests compatibility only at points
  shared by an added row and a common row. The test includes rows at
  different orders.
* `stageCutoffGauge` pastes the transformations on the two strips.

## References

Core `lem:stage-frame` (b)–(d), `eq:link-data`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open IsSmallOld LocalisedSetting

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}
  {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P 𝒳} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {m i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} {x : Site C.size}
  {B : FlowBase N C.toScales} {f : Form1 N C.size}
  {z k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "R" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX m
local notation "Y" => Label.stageFrameDomain ℓ P X m
local notation "ord" => OperationParams.oldOrder P n
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
variable (h𝒳 hX hL 𝔫 m x) in
/-- An endpoint of at least one added row, at any order. -/
def IsAddedStageEnd : Prop :=
  ∃ i hi, ∃ b ∈ (R).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (R).Y ∧
    b ∉ (R).D.layerBonds i hi ∧ x ∈
      ({(C.cells i hi).centre b.2, (C.cells i hi).centre (b.2 + unit _ b.1)} :
        Finset (Site C.size))

/-- On added rows the outer and hole prescriptions are separated by a
test on the site alone. In particular no choice of row is needed. -/
theorem stageAddedEnd_outer_iff (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n)
    (hb : b ∈ (R).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (R).Y)
    (hd : b ∉ (R).D.layerBonds i hi) (hx : x ∈
      ({(C.cells i hi).centre b.2, (C.cells i hi).centre (b.2 + unit _ b.1)} :
        Finset (Site C.size))) :
    b ∈ (R).boundaryBonds n Y i hi ↔ x ∈ (R).D.Ω n := by
  constructor
  · intro ho
    obtain ⟨j, hj, T, _, he, _, _, hΩ, ht⟩ := stageStraight_region hm hR hb hy hd
    rw [ite_eq_left ho] at he
    subst j
    apply hΩ.trans inter_subset_right
    rcases mem_insert.1 hx with rfl | h
    · exact (Scales.mem_bondsWithin.1 ht).1
    rw [mem_singleton.1 h]
    exact (Scales.mem_bondsWithin.1 ht).2
  · intro ho
    by_contra hn
    have hcell : x ∈ C.bondCells hi b := by
      rcases mem_insert.1 hx with rfl | h
      · exact C.centre_mem_bondCells_left hi b
      rw [mem_singleton.1 h]
      exact C.centre_mem_bondCells_right hi b
    obtain ⟨w, hw, hdw⟩ := mem_siteNbhd.1 ((stageFrame_hole_cells hb hy hn hd).2 hcell)
    have hsep := h𝒳.distGE_chainOldΩ_chainNbhd hL 𝔫.eMc_add_two_le
      (le_refl ord) x ((h𝒳.chainOldSeq hL).Ω_anti (by omega : ord + 1 ≤ n)
        (h𝒳.stageΩ_subset_chainOldΩ hX m n ho)) w hw
    rw [Nat.sub_self, pow_zero, mul_one, mul_assoc] at hsep
    rw [mul_assoc] at hdw
    omega

variable (h𝒳 hX hL 𝔫 m B f z k) in
/-- On the outer strip remove the gauging transformation of the move.
At the hole the full move already enters the average. -/
def stageAddedGauge (x : Site C.size) : GLN :=
  if x ∈ (R).D.Ω n then z x * k x * ((R).D.moveGauge (stageOuterForm k f) B.config x)⁻¹
  else z x * k x

local notation "newGauge" => stageAddedGauge h𝒳 hX hL 𝔫 m B f z k
local notation "added" => IsAddedStageEnd h𝒳 hX hL 𝔫 m

open scoped Classical in
variable (h𝒳 hX hL 𝔫 m B f z k) in
/-- Use the parent gauge off the endpoints of the added rows. -/
def stageCutoffGauge (x : Site C.size) : GLN :=
  if added x then newGauge x else k x

/-- There is one transformation on all rows precisely when the added
prescription gives the parent gauge at the shared endpoints. -/
theorem exists_stageCutoffGauges_iff (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n) :
    (∃ g, h𝒳.StageCutoffGauges hX hL 𝔫 m B f z k g) ↔
      ∀ i hi, ∀ b ∈ (R).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (R).Y →
        b ∈ (R).D.layerBonds i hi → ∀ x ∈
          ({(C.cells i hi).centre b.2, (C.cells i hi).centre (b.2 + unit _ b.1)} :
            Finset (Site C.size)), added x → newGauge x = k x := by
  classical
  constructor
  · rintro ⟨g, hg⟩ i hi b hb hy hd x hx ⟨j, hj, c, hc, hcy, hcd, hcx⟩
    have he := hg i hi b hb hy x hx
    have he' := hg j hj c hc hcy x hcx
    rw [ite_eq_left hd] at he
    simp only [ite_eq_right hcd, stageAddedEnd_outer_iff hm hR hc hcy hcd hcx] at he'
    unfold stageAddedGauge
    refine Eq.trans ?_ he
    split_ifs at he' ⊢
    · exact (eq_mul_inv_iff_mul_eq.mpr he').symm
    exact he'.symm
  intro H
  refine ⟨h𝒳.stageCutoffGauge hX hL 𝔫 m B f z k, ?_⟩
  intro i hi b hb hy x hx
  unfold stageCutoffGauge
  by_cases hd : b ∈ (R).D.layerBonds i hi
  · rw [ite_eq_left hd]
    split
    · exact H i hi b hb hy hd x hx ‹_›
    rfl
  have ha : added x := ⟨i, hi, b, hb, hy, hd, hx⟩
  simp only [ite_eq_left ha, ite_eq_right hd, stageAddedEnd_outer_iff hm hR hb hy hd hx]
  unfold stageAddedGauge
  split_ifs
  · exact inv_mul_cancel_right _ _
  rfl

end CoreLean.WilsonLoop.Label.AreSmallOld
