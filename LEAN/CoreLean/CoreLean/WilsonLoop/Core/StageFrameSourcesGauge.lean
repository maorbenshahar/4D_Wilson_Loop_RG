module

public import CoreLean.WilsonLoop.Core.StageFrameSources

/-!
# Ordered gauge factors of the frame

## Main definitions

`IsStageGaugeSource` bounds the individual right factors relating successive frames
at a determining point. The sites at which the gauges are evaluated can vary by stage.

## Main statements

`IsStageGaugeSource.exists_factors` gives the product and sum needed in
`HasStageProductSources.gauge`, with the original box rate and remainder.

## Implementation notes

Index the factors in descending order of stage so that telescoping works in a
noncommutative group. The last stage supplies the first factor.

## References

Core `lem:stage-frame` (ii), `eq:flow`, `lem:chain-link`, `prop:third-configuration`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SmallFieldBlocks

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The inverse relative transformation of a flow is small at any site where its
block sources are small, without equality of spacing and unit (Core `eq:flow`,
the factor estimate in `lem:stage-frame` (ii)). -/
theorem LocalisedSetting.IsCollarFlow.norm_stageGaugeFactor_sub_one_le [NeZero N]
    {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R']
    {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {ν : FlowNumbers}
    {Cfl cg : ℝ} {Cβ : ℝ → ℝ} {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S}
    {t τ₀ : ℝ} {I : FlowArgument N S} {A : Form1 N S.size} {g : Site S.size → GLN}
    (H : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ I A g)
    {y : Site S.size} (hy : y ∈ 𝔖.Y) {r : ℝ} (hc : 0 ≤ cg) (hr : 0 ≤ r)
    (hs : cg * r ≤ 1 / 2)
    (h : ∀ z ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq z = bc 𝔖.D'.toDomSeq y →
      𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move z +
        𝔖.dataNorm ν.rate I.exponent z ≤ r) :
    ‖((I.gauge y * (g y)⁻¹ : GLN) : Mat) - 1‖ ≤ 2 * (cg * r) := by
  have hq := (div_le_one (𝔖.D.spacingAt_pos _)).2 (𝔖.spacingAt_le (bc 𝔖.D'.toDomSeq y))
  have hb := (H.norm_gauge_sub_one_le y hy r h).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc hq) hr)
  simpa only [mul_inv_rev, inv_inv] using Units.norm_inv_sub_one_le_two_mul _ hb hs

/-- Right factors of the `N` ordinary stages and the box stage, as in the last paragraph
of Core `lem:stage-frame`. Here `u = k_X(y)`, `v = k₂(y₀)` and `b` is the box contribution.
Only individual factor estimates are required. -/
def IsStageGaugeSource (u v : GLN) (n : ℕ) (A b δmax η : ℝ) : Prop :=
  ∃ κ : ℕ → GLN, κ 0 = u ∧ κ (n + 1) = v ∧
    (∀ m < n, ‖(((κ (m + 1))⁻¹ * κ m : GLN) : Mat) - 1‖ ≤ A * δmax + η) ∧
    ‖(((κ (n + 1))⁻¹ * κ n : GLN) : Mat) - 1‖ ≤ A * b + η

variable {u v : (Matrix (Fin N) (Fin N) ℂ)ˣ} {n : ℕ} {A b δmax η K ω : ℝ}

/-- Constant gauges meet the factor hypotheses of Core `lem:stage-frame` (ii). -/
theorem IsStageGaugeSource.refl (u : GLN) (n : ℕ) (A : ℝ) :
    IsStageGaugeSource u u n A 0 0 0 :=
  ⟨fun _ ↦ u, rfl, rfl, by simp⟩

/-- The product starts with the box stage. The intermediate gauges cancel without
commuting any factors (Core `lem:stage-frame` (ii)). -/
theorem IsStageGaugeSource.exists_factors (H : IsStageGaugeSource u v n A b δmax η)
    (hb : 0 ≤ b) (hm : 0 ≤ δmax) (hK : 2 * A ≤ K) (hω : 2 * (n + 1) * η ≤ ω)
    (hs : K * (b + n * δmax) + ω ≤ 2) :
    ∃ (g : ℕ → GLN) (p : ℕ → ℝ), v⁻¹ * u = ((List.range (n + 1)).map g).prod ∧
      (∀ i ≤ n, ‖(g i : Mat) - 1‖ ≤ p i) ∧ ((List.range (n + 1)).map p).sum ≤ 1 ∧
      2 * ((List.range (n + 1)).map p).sum ≤ K * (b + n * δmax) + ω := by
  obtain ⟨κ, rfl, rfl, h, hlast⟩ := H
  let f (i : ℕ) := (κ (n + 1 - i))⁻¹
  let g (i : ℕ) := f i / f (i + 1)
  let p (i : ℕ) := ‖(g i : Mat) - 1‖
  have h₀ : p 0 ≤ A * b + η := by simpa [p, g, f, div_eq_mul_inv] using hlast
  have he (i : ℕ) (hi : i ∈ range n) : p (i + 1) ≤ A * δmax + η := by
    have hi' := mem_range.1 hi
    unfold p g f
    rw [div_eq_mul_inv, inv_inv, show n + 1 - (i + 1) = n + 1 - (i + 1 + 1) + 1 by omega]
    exact h _ (by omega)
  have hsum : 2 * ((List.range (n + 1)).map p).sum ≤ K * (b + n * δmax) + ω := by
    have h₁ := sum_le_card_nsmul _ _ _ he
    rw [card_range, nsmul_eq_mul] at h₁
    have eq : (List.range n).toFinset = range n := by ext; simp
    rw [List.sum_range_succ', ← List.sum_toFinset _ List.nodup_range, eq]
    linarith only [h₀, h₁, hω, mul_le_mul_of_nonneg_right hK
      (show 0 ≤ b + n * δmax by positivity)]
  refine ⟨g, p, ?_, fun _ _ ↦ le_rfl, by linarith only [hsum, hs], hsum⟩
  simpa [f, g, div_eq_mul_inv] using (List.prod_range_div' (n + 1) f).symm

/-- The gauge estimate with the original remainder of Core `lem:stage-frame` (ii),
independent of the omission of lower layers in the field estimate. -/
theorem IsStageGaugeSource.norm_error_le (H : IsStageGaugeSource u v n A b δmax η)
    (hb : 0 ≤ b) (hm : 0 ≤ δmax) (hK : 2 * A ≤ K) (hω : 2 * (n + 1) * η ≤ ω)
    (hs : K * (b + n * δmax) + ω ≤ 2) :
    ‖((v⁻¹ * u : GLN) : Mat) - 1‖ ≤ K * (b + n * δmax) + ω := by
  obtain ⟨g, p, he, hg, hp, hsum⟩ := H.exists_factors hb hm hK hω hs
  rw [he]
  exact (norm_stageGauge_sub_one_le (g := g)
    (fun i hi ↦ hg i (Nat.le_of_lt_succ (List.mem_range.1 hi))) hp).trans hsum

namespace Label.AreSmallOld

variable {C : CubeSystem} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {hX : X ∈ 𝒳}
  {V : Config N C.size} {Y : Finset (C.pi n ℓ.ord_le).Idx → ℕ → Form1 N C.size}
  {k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {F B δ ϑ δn : ℝ} {δ' : ℕ → ℝ} {w : Finset (C.pi n ℓ.ord_le).Idx → ℝ}
  {D : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {d : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ}

local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "σ" => C.M * C.R (ord + 1) * C.L ^ (ord + 1)
local notation "r₉" => 9 * C.L ^ (CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))) * C.L ^ ord
local notation "old" => chainOldSeq h𝒳 hL

/-- Assemble Core `lem:stage-frame` (ii) for `HasStageProductSources.isStageFrameBounds`.
The field input is the link estimate in each stage unit, and the gauge input consists
of bounds on individual factors only. The error is the relative gauge to the old
centre. Only the conversion to the truncated field sum costs `K N δmax` extra.
The distances in that sum are multiplied by `7/8`, leaving the box rate unchanged. -/
theorem hasStageProductSources_of_stageSources
    (hδ : 0 ≤ δ) (hlog : 8 * Real.log C.L ≤ δ * (27 * (C.L : ℝ) ^ 𝔫.cubeTest.eMc))
    (hF : 0 ≤ F) (hB : 0 ≤ B) (hη : 0 ≤ η) (ht : 0 ≤ ϑ) (hn : 0 ≤ δn) (hm : 0 ≤ δmax)
    (hs : ∀ j < n, 0 ≤ δ' j) (hs' : ∀ j ∈ Ico ord n, δ' j ≤ δmax)
    (hK : 2 * F * (B * stageScaleLoss C.L δ) ≤ K) (hA : 2 * A ≤ K)
    (hw : 2 * (P.depth + 1) * η ≤ w X)
    (hc : K * (δn + ϑ + P.depth * δmax) + w X ≤ 1 / 10000)
    (hfield : ∀ x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n),
      (∀ z ∈ hole, σ ≤ 2 * dinf x z) → 0 ≤ D X x ∧ (∀ j ∈ Ico ord n, 0 ≤ d X x j) ∧
        ∃ E p, h𝒳.IsStageFieldSource hL 𝔫 hX x F B η δ ϑ δn δ' (D X x) (d X x) E p ∧
          ∀ m ≤ P.depth, unitNorm V (Y X m) (((h𝒳 X hX).stageSeq hL m).spacingAt x) x ≤ p m)
    (hgauge : ∀ y ∈ detB ℓ.toDomainSeq.toDomSeq,
      y ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n) → y ∉ siteNbhd hole r₉ →
      (∀ z ∈ hole, σ ≤ 2 * dinf y z) →
      IsStageGaugeSource (kX X y) (k₂ (bc (old).toDomSeq y)) P.depth A
        (δn + (old).spacingAt y / C.spacing n * Real.exp (-(1 / 2) * δ * D X y) * ϑ) δmax η) :
    h𝒳.HasStageProductSources hL 𝔫 Y k₂ kX
      (fun Z y ↦ (k₂ (bc (old).toDomSeq y))⁻¹ * kX Z y) K δ ϑ δn δmax δ'
      (fun Z ↦ w Z + K * (P.depth * δmax)) D (fun Z x j ↦ 7 / 8 * d Z x j) V hX where
  field x hx hfar := by
    obtain ⟨hD, hd, E, p, H, hy⟩ := hfield x hx hfar
    exact ⟨p, hy, H.product_bounds hx hδ hlog hF hB hη ht hn hm hD hd hs hs' hK hw hc⟩
  gauge y hy hx hr := by
    refine ⟨(mul_inv_cancel_left _ _).symm, fun hfar ↦ ?_⟩
    have hD := (hfield y hx hfar).1
    have h₀ : 0 ≤ K := le_trans (by unfold stageScaleLoss; positivity) hK
    have hsc : (old).toDomSeq.sc y ≤ n :=
      DomainSeq.sc_le_of_notMem fun h ↦
        absurd ((chainOldΩ_of_gt n.lt_succ_self).subset h) (notMem_empty _)
    have hp := (old).spacingAt_pos y
    have hn' := C.spacing_pos n
    have hq : (old).spacingAt y / C.spacing n ≤ 1 :=
      (div_le_one hn').2 (C.spacing_monotone hsc)
    have he : Real.exp (-(1 / 2) * δ * D X y) ≤ 1 :=
      Real.exp_le_one_iff.2 (by rw [neg_mul, neg_mul]; exact neg_nonpos.2 (by positivity))
    have ht' := mul_le_of_le_one_left ht ((mul_le_of_le_one_left (Real.exp_nonneg _) hq).trans he)
    obtain ⟨g, p, heq, hg, hp', hsum⟩ := (hgauge y hy hx hr hfar).exists_factors
      (by positivity) hm hA hw (by linarith only [hc, mul_le_mul_of_nonneg_left ht' h₀])
    exact ⟨g, p, heq, hg, hp', hsum.trans (add_le_add le_rfl
      (le_add_of_nonneg_right (by positivity)))⟩

/-- In the interface of Core `prop:third-configuration`, the extra field remainder
can be paid from the term in `q_E` linear in the number of stages. The maximum
`ωmax` is taken over the original remainders. This gives the hypotheses on a
component used by `IsStageFrameBounds.stage_end` and `thirdError_le`. -/
theorem HasStageProductSources.isStageFrameBounds_and_qE
    {ωmax : ℝ} {eX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : h𝒳.HasStageProductSources hL 𝔫 Y k₂ kX eX K δ ϑ δn δmax δ'
      (fun Z ↦ w Z + K * (P.depth * δmax)) D d V hX)
    (hV : LatticeKappa.IsGField G V) (hK : 0 ≤ K) (hn : 0 ≤ δn)
    (hm : 0 ≤ δmax) (hw : w X ≤ ωmax) :
    h𝒳.IsStageFrameBounds hL 𝔫 (stageFrameProduct (ℓ := ℓ) P Y) k₂ kX eX K δ ϑ δn δmax δ'
      (fun Z ↦ w Z + K * (P.depth * δmax)) D d V X ∧
    K * (P.depth + 1) * (δn + δmax) + (w X + K * (P.depth * δmax)) ≤
      2 * K * (P.depth + 1) * (δn + δmax) + ωmax := by
  refine ⟨H.isStageFrameBounds hV, ?_⟩
  have hs : 0 ≤ K * ((P.depth + 1) * δn + δmax) := by positivity
  linarith only [hs, hw]

end Label.AreSmallOld

end CoreLean.WilsonLoop
