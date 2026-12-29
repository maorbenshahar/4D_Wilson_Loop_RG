module

public import CoreLean.WilsonLoop.Core.ChainFrameAway
public import CoreLean.WilsonLoop.Core.LastStageNear
public import CoreLean.WilsonLoop.Core.StageFrameProduct
public import CoreLean.WilsonLoop.Core.StageFrameSourcesDecay

/-!
# Summing all the stages in the unit of the label

## Main definitions

`stageFieldSum` includes every source layer `h ≤ j < n`.
`IsStageFieldSource` records the pointwise input from Core `lem:stage-frame` (i).

## Main statements

`IsStageFieldSource.sum_le` bounds twice the sum used in `stageFrameProduct_le`.

## Implementation notes

The exponent rows are tested only on refined layer bonds in the punctured supports.
The two other sources (hole and outer boundary) enter through a common pointwise
majorant `η` after multiplication by their flow constants. The spatial estimate
of this majorant is separate from the summation.

## References

Core `lem:stage-frame` (i)–(ii), `lem:collar-geometry` (i), `prop:third-configuration`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

/-- The all-stage bound in Core `lem:stage-frame` (ii), retaining the contribution
of `j < l` and spending one eighth of the rate on comparison of the units. -/
def stageFieldSum (C : CubeSystem) (h n : ℕ) (K δ ϑ δn : ℝ) (δ' : ℕ → ℝ)
    (l : ℕ) (a'' D : ℝ) (d : ℕ → ℝ) (ω : ℝ) : ℝ :=
  K * (C.spacing l / a'' * δn +
    C.spacing l / C.spacing n * Real.exp (-(1 / 2) * δ * D) * ϑ +
    ∑ j ∈ Ico h n, stageSourceWeight δ (C.spacing l) (C.spacing j) (d j) * δ' j) + ω

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {hX : X ∈ 𝒳} {x : Site C.size}
  {F B η K δ ϑ δn : ℝ} {δ' : ℕ → ℝ} {D ω : ℝ} {d : ℕ → ℝ}
  {E : ℕ → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales} {p : ℕ → ℝ}

local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "old" => chainOldSeq h𝒳 hL
local notation "R" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "a" => DomainSeq.spacingAt (Label.toDomainSeq ℓ) x
local notation "stages" =>
  List.range (OperationParams.depth (ROperationParams.toOperationParams P) + 1)

variable (h𝒳 hL 𝔫 hX x F B η δ ϑ δn δ' D d E p) in
/-- Pointwise bounds of the form (i) in Core `lem:stage-frame`. Take `F = 2 C_fl`,
`B = max (4 K_sc) 2`. The distances need only be lower bounds on the nonzero rows,
allowing the one-unit loss for a box bond. -/
structure IsStageFieldSource : Prop where
  field : ∀ m ≤ P.depth, p m ≤ F * (R m).dataNorm δ (E m) x + η
  ordinary : ∀ m < P.depth, ∀ i hi, ∀ b ∈ (R m).D'.layerBonds i hi,
    b ∈ C.bondsWithin i hi (R m).Y → E m i b.1 b.2 ≠ 0 → i = ord + m ∧
    d (ord + m) ≤ (R m).D'.siteDist x ((C.cells i hi).centre b.2) ∧
    ‖E m i b.1 b.2‖ ≤ B * δ' (ord + m)
  box : ∀ i hi, ∀ b ∈ (R P.depth).D'.layerBonds i hi,
    b ∈ C.bondsWithin i hi (R P.depth).Y → E P.depth i b.1 b.2 ≠ 0 →
    D - 1 ≤ (R P.depth).D'.siteDist x ((C.cells i hi).centre b.2) ∧
    ‖E P.depth i b.1 b.2‖ ≤ B * (δn + ϑ * (C.spacing i / C.spacing n))

/-- At all the observation sites of Core `lem:stage-frame` (ii) the last unit is
exactly the old unit. The distance from the hole is immaterial here. -/
theorem spacingAt_stageSeq_depth (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hL : 28 ≤ C.L) (hX : X ∈ 𝒳)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n)) :
    ((h𝒳 X hX).stageSeq hL P.depth).spacingAt x = (h𝒳.chainOldSeq hL).spacingAt x := by
  obtain ⟨y, hy, hd⟩ := mem_siteNbhd.1 hx
  have hM : C.L ≤ C.M := Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _
  have hR : 0 < C.R n := pow_pos C.L_pos _
  have h₁ : 3 ≤ C.M * C.R n :=
    (show 3 ≤ C.M by omega).trans (Nat.le_mul_of_pos_right _ hR)
  have hxX := (distGE_componentInterior X 2).symm.mem_of_dinf_le
    (by have := C.L_pos; positivity) hy (hd.trans ((Nat.mul_le_mul_right _ h₁).trans
      (Nat.le_mul_of_pos_left _ (by norm_num))))
  exact congrArg C.spacing (DomainSeq.sc_eq_of_mem_Ω_iff
    (fun _ ↦ h𝒳.mem_stageSeq_Ω_iff hX hL hxX))

/-- The field source estimate before comparison with the printed sum
(Core `lem:stage-frame` (ii)). The last stage occurs once, after all `N` ordinary ones. -/
theorem IsStageFieldSource.sum_le
    (H : h𝒳.IsStageFieldSource hL 𝔫 hX x F B η δ ϑ δn δ' D d E p)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hδ : 0 ≤ δ) (hlog : 8 * Real.log C.L ≤ δ * (27 * (C.L : ℝ) ^ 𝔫.cubeTest.eMc))
    (hF : 0 ≤ F) (hB : 0 ≤ B) (hη : 0 ≤ η) (ht : 0 ≤ ϑ) (hn : 0 ≤ δn)
    (hs : ∀ j ∈ Ico ord n, 0 ≤ δ' j)
    (hK : 2 * F * (B * stageScaleLoss C.L δ) ≤ K)
    (hω : 2 * (P.depth + 1) * η ≤ ω) :
    2 * ((stages).map (h𝒳.stageInLabelUnit hL hX x p)).sum ≤
      stageFieldSum C ord n K δ ϑ δn δ' (ℓ.toDomainSeq.toDomSeq.sc x)
        ((old).spacingAt x) D d ω := by
  have ha := ℓ.toDomainSeq.spacingAt_pos x
  have hdep := (h𝒳 X hX).isActive.depth_lt.le
  have hu (m) : a ≤ (R m).D.spacingAt x :=
    DomainSeq.spacingAt_le_of_Ω_subset ((h𝒳 X hX).Ω_subset_stageΩ m) x
  have step (m) (hm : m ≤ P.depth) (q : ℝ) (hq : 0 ≤ q)
      (he : a / (R m).D.spacingAt x * (R m).dataNorm δ (E m) x ≤
        B * stageScaleLoss C.L δ * q) :
      2 * h𝒳.stageInLabelUnit hL hX x p m ≤ K * q + 2 * η := by
    have hp := (R m).D.spacingAt_pos x
    have hr := (div_le_one hp).2 (hu m)
    have h₁ := mul_le_mul_of_nonneg_left (H.field m hm) (div_pos ha hp).le
    change 2 * (a / (R m).D.spacingAt x * p m) ≤ _
    linarith only [h₁, mul_le_mul_of_nonneg_left he hF, mul_le_mul_of_nonneg_right hK hq,
      mul_le_of_le_one_left hη hr]
  let f (j : ℕ) := stageSourceWeight δ a (C.spacing j) (d j) * δ' j
  have early (m) (hm : m ∈ range P.depth) :
      2 * h𝒳.stageInLabelUnit hL hX x p m ≤ K * f (ord + m) + 2 * η := by
    have hm' := mem_range.1 hm
    have hs' := hs (ord + m) (mem_Ico.2
      ⟨Nat.le_add_right _ _, OperationParams.oldOrder_add_lt hdep hm'⟩)
    refine step m hm'.le _ ?_ (LocalisedSetting.dataNorm_stage_le hδ hlog
      𝔫.two_mul_L_le_mul_pow_eMc ha (hu m) hB hs' (H.ordinary m hm'))
    have hj := C.spacing_pos (ord + m)
    unfold f stageSourceWeight
    positivity
  have ho := (old).spacingAt_pos x
  have hn' := C.spacing_pos n
  have last := step P.depth le_rfl
    (a / (old).spacingAt x * δn + a / C.spacing n * Real.exp (-(1 / 2) * δ * D) * ϑ)
    (by positivity) (by
      have hb := LocalisedSetting.dataNorm_box_le (𝔖 := R P.depth) (E := E P.depth)
        (x := x) (d := D) (n := n) hδ hlog 𝔫.two_mul_L_le_mul_pow_eMc hB hn ht H.box
      refine (mul_le_mul_of_nonneg_left hb
        (div_pos ha ((R P.depth).D.spacingAt_pos x)).le).trans_eq ?_
      rw [stageFrameSetting_D, spacingAt_stageSeq_depth h𝒳 hL hX hx]
      field_simp)
  have eq : (stages).toFinset = range (P.depth + 1) := by ext; simp
  have he := sum_le_sum early
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at he
  rw [← List.sum_toFinset _ List.nodup_range, eq, sum_range_succ, mul_add,
    stageFieldSum, sum_Ico_eq_sum_range, show n - ord = P.depth from Nat.sub_sub_self hdep]
  change _ ≤ K * (a / (old).spacingAt x * δn +
    a / C.spacing n * Real.exp (-(1 / 2) * δ * D) * ϑ + ∑ m ∈ range P.depth, f (ord + m)) + ω
  linarith only [he, last, hω]

/-- The all-stage estimate for the product itself in Core `lem:stage-frame` (ii).
It retains the spatial decay of the lower layers before any change of remainder. -/
theorem IsStageFieldSource.unitNorm_stageFrameProduct_le
    (H : h𝒳.IsStageFieldSource hL 𝔫 hX x F B η δ ϑ δn δ' D d E p)
    {Y : Finset (C.pi n ℓ.ord_le).Idx → ℕ → Form1 N C.size} {V : Config N C.size}
    (hV : LatticeKappa.IsGField G V)
    (hy : ∀ m ≤ P.depth, unitNorm V (Y X m) (((h𝒳 X hX).stageSeq hL m).spacingAt x) x ≤ p m)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hδ : 0 ≤ δ) (hlog : 8 * Real.log C.L ≤ δ * (27 * (C.L : ℝ) ^ 𝔫.cubeTest.eMc))
    (hF : 0 ≤ F) (hB : 0 ≤ B) (hη : 0 ≤ η) (ht : 0 ≤ ϑ) (hn : 0 ≤ δn)
    (hs : ∀ j ∈ Ico ord n, 0 ≤ δ' j)
    (hK : 2 * F * (B * stageScaleLoss C.L δ) ≤ K)
    (hω : 2 * (P.depth + 1) * η ≤ ω)
    (hc : stageFieldSum C ord n K δ ϑ δn δ' (ℓ.toDomainSeq.toDomSeq.sc x)
      ((old).spacingAt x) D d ω ≤ 1 / 10000) :
    unitNorm V (stageFrameProduct (ℓ := ℓ) P Y X) a x ≤
      stageFieldSum C ord n K δ ϑ δn δ' (ℓ.toDomainSeq.toDomSeq.sc x)
        ((old).spacingAt x) D d ω := by
  have hsum := H.sum_le hx hδ hlog hF hB hη ht hn hs hK hω
  exact (stageFrameProduct_le (h𝒳 := h𝒳) (hX := hX) (hL := hL) (Y := Y) hV hy
    (by linarith only [hsum, hc])).1.trans hsum

/-! ### Comparison with the interface of the third configuration -/

variable {l h : ℕ} {δmax a₀ : ℝ}

private theorem sum_stageSourceWeight_le {T : Finset ℕ} (hδ : 0 ≤ δ)
    (hd : ∀ j ∈ T, 0 ≤ d j) (hs : ∀ j ∈ T, δ' j ∈ Set.Icc (0 : ℝ) δmax) :
    ∑ j ∈ T, stageSourceWeight δ a₀ (C.spacing j) (d j) * δ' j ≤ T.card * δmax := by
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun j hj ↦ le_trans ?_ (hs j hj).2
  apply mul_le_of_le_one_left (hs j hj).1
  exact (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left _ _)).trans
    (Real.exp_le_one_iff.2 (by rw [neg_mul]; exact neg_nonpos.2 (mul_nonneg
      (by positivity) (hd j hj))))

/-- Smallness test for the ordered product in Core `lem:stage-frame` (ii).
Only the uniform source sizes are needed here. -/
theorem stageFieldSum_le_uniform (hl : C.spacing l ≤ a₀) (hu : a₀ ≤ C.spacing n)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (ht : 0 ≤ ϑ) (hn : 0 ≤ δn) (hD : 0 ≤ D)
    (hd : ∀ j ∈ Ico h n, 0 ≤ d j) (hs : ∀ j ∈ Ico h n, δ' j ∈ Set.Icc (0 : ℝ) δmax) :
    stageFieldSum C h n K δ ϑ δn δ' l a₀ D d ω ≤
      K * (δn + ϑ + ((n - h : ℕ) : ℝ) * δmax) + ω := by
  have hp := (C.spacing_pos l).trans_le hl
  have hq := (div_le_one hp).2 hl
  have hr := (div_le_one (C.spacing_pos n)).2 (hl.trans hu)
  have he : Real.exp (-(1 / 2) * δ * D) ≤ 1 :=
    Real.exp_le_one_iff.2 (by rw [neg_mul, neg_mul]; exact neg_nonpos.2 (by positivity))
  have hsum := sum_stageSourceWeight_le (C := C) (a₀ := C.spacing l) hδ hd hs
  rw [Nat.card_Ico] at hsum
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (mul_le_of_le_one_left hn hq)
      (mul_le_of_le_one_left ht ((mul_le_of_le_one_left (Real.exp_nonneg _) hr).trans he)))
    hsum) hK) le_rfl

/-- Use the existing interface of Core `prop:third-configuration` with distances
rescaled by `7/8`. The omitted layers cost at most `K (n - h) δmax` in the uniform
remainder. This charge need not have the rapid decay of the printed `ω_X`. -/
theorem stageFieldSum_le_stageFieldBound (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hm : 0 ≤ δmax)
    (hd : ∀ j ∈ Ico h n, 0 ≤ d j) (hs : ∀ j ∈ Ico h n, δ' j ∈ Set.Icc (0 : ℝ) δmax)
    (hs' : ∀ j ∈ Ico l n, 0 ≤ δ' j) :
    stageFieldSum C h n K δ ϑ δn δ' l a₀ D d ω ≤
      stageFieldBound C n K δ ϑ δn δ' l a₀ D (fun j ↦ 7 / 8 * d j)
        (ω + K * (((n - h : ℕ) : ℝ) * δmax)) := by
  let T := (Ico h n).filter (fun j ↦ l ≤ j)
  let U := (Ico h n).filter (fun j ↦ ¬l ≤ j)
  let f := fun j ↦ C.spacing l / C.spacing j * Real.exp (-δ * (7 / 8 * d j)) * δ' j
  have hT : T ⊆ Ico l n := fun j hj ↦
    mem_Ico.2 ⟨(mem_filter.1 hj).2, (mem_Ico.1 (mem_filter.1 hj).1).2⟩
  have h₁ : ∑ j ∈ T, stageSourceWeight δ (C.spacing l) (C.spacing j) (d j) * δ' j ≤
      ∑ j ∈ Ico l n, f j := by
    refine le_trans (sum_le_sum fun j hj ↦ ?_)
      (sum_le_sum_of_subset_of_nonneg hT fun j hj _ ↦ ?_)
    · unfold f stageSourceWeight
      rw [min_eq_right ((div_le_one (C.spacing_pos j)).2
        (C.spacing_monotone (mem_Ico.1 (hT hj)).1)),
        show -(7 / 8 * δ) * d j = -δ * (7 / 8 * d j) by ring]
    · have := hs' j hj
      have := C.spacing_pos l
      have := C.spacing_pos j
      unfold f
      positivity
  have hU : U ⊆ Ico h n := filter_subset _ _
  have h₂ := (sum_stageSourceWeight_le (T := U) (C := C) (a₀ := C.spacing l) hδ
    (fun j hj ↦ hd j (hU hj)) (fun j hj ↦ hs j (hU hj))).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hU)) hm)
  rw [Nat.card_Ico] at h₂
  unfold stageFieldSum stageFieldBound
  rw [← sum_filter_add_sum_filter_not _ (fun j ↦ l ≤ j)]
  unfold f T at h₁
  unfold U at h₂
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hK]

/-- At `l = n` even one positive source is lost by the printed truncation in
Core `lem:stage-frame` (ii). This compares the majorants alone. -/
theorem stageFieldBound_lt_stageFieldSum (hK : 0 < K) (h : n = l + 1) (hs : 0 < δ' l) :
    stageFieldBound C n K δ ϑ δn δ' n a₀ D d ω <
      stageFieldSum C l n K δ ϑ δn δ' n a₀ D d ω := by
  subst n
  have hp := C.spacing_pos l
  have hq := C.spacing_pos (l + 1)
  simp only [stageFieldBound, stageFieldSum, Ico_self, sum_empty, add_zero,
    Nat.Ico_succ_singleton, sum_singleton]
  exact add_lt_add_left (mul_lt_mul_of_pos_left (lt_add_of_pos_right _
    (by unfold stageSourceWeight; positivity)) hK) _

/-- The two sum requirements of `HasStageProductSources.field` at an observation
site, with the explicit change of distances and remainder from
`stageFieldSum_le_stageFieldBound`. The smallness test uses the all-stage bound. -/
theorem IsStageFieldSource.product_bounds
    (H : h𝒳.IsStageFieldSource hL 𝔫 hX x F B η δ ϑ δn δ' D d E p)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hδ : 0 ≤ δ) (hlog : 8 * Real.log C.L ≤ δ * (27 * (C.L : ℝ) ^ 𝔫.cubeTest.eMc))
    (hF : 0 ≤ F) (hB : 0 ≤ B) (hη : 0 ≤ η) (ht : 0 ≤ ϑ) (hn : 0 ≤ δn) (hm : 0 ≤ δmax)
    (hD : 0 ≤ D) (hd : ∀ j ∈ Ico ord n, 0 ≤ d j) (hs : ∀ j < n, 0 ≤ δ' j)
    (hs' : ∀ j ∈ Ico ord n, δ' j ≤ δmax)
    (hK : 2 * F * (B * stageScaleLoss C.L δ) ≤ K)
    (hω : 2 * (P.depth + 1) * η ≤ ω)
    (hc : K * (δn + ϑ + P.depth * δmax) + ω ≤ 1 / 10000) :
    ((stages).map (h𝒳.stageInLabelUnit hL hX x p)).sum ≤ 1 / 20000 ∧
    2 * ((stages).map (h𝒳.stageInLabelUnit hL hX x p)).sum ≤
      stageFieldBound C n K δ ϑ δn δ' (ℓ.toDomainSeq.toDomSeq.sc x) ((old).spacingAt x)
        D (fun j ↦ 7 / 8 * d j) (ω + K * (P.depth * δmax)) := by
  have h₀ : 0 ≤ K := le_trans (by unfold stageScaleLoss; positivity) hK
  have hdep : n - ord = P.depth := Nat.sub_sub_self (h𝒳 X hX).isActive.depth_lt.le
  have hsize (j) (hj : j ∈ Ico ord n) : δ' j ∈ Set.Icc (0 : ℝ) δmax :=
    ⟨hs j (mem_Ico.1 hj).2, hs' j hj⟩
  have hsum := H.sum_le hx hδ hlog hF hB hη ht hn (fun j hj ↦ (hsize j hj).1) hK hω
  have hu : (old).spacingAt x ≤ C.spacing n := C.spacing_monotone
    (DomainSeq.sc_le_of_notMem fun h ↦
      absurd ((chainOldΩ_of_gt n.lt_succ_self).subset h) (notMem_empty _))
  have hl : C.spacing (ℓ.toDomainSeq.toDomSeq.sc x) ≤ (old).spacingAt x :=
    DomainSeq.spacingAt_le_of_Ω_subset h𝒳.Ω_subset_chainOldΩ x
  have hsmall := hsum.trans (stageFieldSum_le_uniform hl hu h₀ hδ ht hn hD hd hsize)
  rw [hdep] at hsmall
  refine ⟨by linarith only [hsmall, hc], hsum.trans ?_⟩
  simpa only [hdep] using stageFieldSum_le_stageFieldBound (C := C)
    (l := ℓ.toDomainSeq.toDomSeq.sc x) (a₀ := (old).spacingAt x) (D := D) (ϑ := ϑ)
    (δn := δn) (ω := ω) h₀ hδ hm hd hsize (fun j hj ↦ hs j (mem_Ico.1 hj).2)

/-- With zero exponent and field, the source conditions in Core `lem:stage-frame`
hold for every choice of distances and every nonnegative error. -/
theorem isStageFieldSource_zero (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (hX : X ∈ 𝒳) (hη : 0 ≤ η) :
    h𝒳.IsStageFieldSource hL 𝔫 hX x F B η δ ϑ δn δ' D d (fun _ _ _ _ ↦ 0) 0 where
  field _ _ := by simpa [LocalisedSetting.dataNorm_zero] using hη
  ordinary _ _ _ _ _ _ _ he := (he rfl).elim
  box _ _ _ _ _ he := (he rfl).elim

end CoreLean.WilsonLoop.Label.AreSmallOld
