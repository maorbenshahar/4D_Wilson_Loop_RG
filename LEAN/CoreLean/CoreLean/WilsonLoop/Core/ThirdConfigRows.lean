module

public import CoreLean.WilsonLoop.Core.ThirdConfigSurfaceBounds
public import CoreLean.WilsonLoop.Core.ChainSecondCentre
public import CoreLean.WilsonLoop.Core.ChainSecondTransform
public import CoreLean.WilsonLoop.Core.SecondConstraintBound

/-!
# Quotients of rows for the third link

## Main definitions

* `IsThirdRowFactor` records membership in the group of the logarithmic chart and
  distance from the identity.
* `IsThirdRowComparison` distinguishes the three comparisons before taking the
  quotient in `prop:third-configuration` (ii).

## Main statements

* `IsThirdRowComparison.quotient` bounds the quotient, including both orientations
  of a bond crossing the nine-unit cut-off.
* `IsThirdRowComparison.exponent` gives the row and its exponential in the gauge
  of the third link.

## Implementation notes

In the stage case both averages are compared with the same average of `W₂`.
Only its adjoint enters. In the surface case the common gauge is unitary.

## References

Core `prop:third-configuration` (ii), `eq:second-trivial`, `eq:third-objects`,
`prop:relative-average-order` (vi), `lem:stage-frame` (ii).
-/

@[expose] public section

open Finset Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- A factor of a quotient in `prop:third-configuration` (ii), in the group used by
`thirdExponent_spec` and within `δ` of the identity. -/
def IsThirdRowFactor (G : GaugeGroup N) (δ : ℝ) (u : GLN) : Prop :=
  u ∈ G.complexified ⊔ G.carrier ∧ ‖(u : Mat) - 1‖ ≤ δ

namespace IsThirdRowFactor

variable {u w : (Matrix (Fin N) (Fin N) ℂ)ˣ} {δ ε : ℝ}

theorem mono (hu : IsThirdRowFactor G δ u) (h : δ ≤ ε) : IsThirdRowFactor G ε u :=
  ⟨hu.1, hu.2.trans h⟩

theorem one (G : GaugeGroup N) (h : 0 ≤ δ) : IsThirdRowFactor G δ 1 :=
  ⟨one_mem _, by simpa using h⟩

/-- The quotient of two factors in the surface case of `prop:third-configuration`. -/
theorem div (hu : IsThirdRowFactor G δ u) (hw : IsThirdRowFactor G ε w) (hε : ε ≤ 1 / 2) :
    IsThirdRowFactor G (2 * (δ + ε)) (u * w⁻¹) := by
  refine ⟨mul_mem hu.1 (inv_mem hw.1), (Units.norm_mul_inv_sub_one_le _ _ hu.2 hw.2
    (by linarith)).trans ?_⟩
  have h := add_nonneg ((norm_nonneg _).trans hu.2) ((norm_nonneg _).trans hw.2)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The box datum `e^{iB'}V₀` in case (2) of `prop:third-configuration` (ii).
The exponent may be complex. -/
theorem box_datum (hG : G.LieInput) {B : Mat} (hB : B ∈ G.lieC) (hn : ‖B‖ ≤ ε)
    (he : ε ≤ 1 / 2) (hu : IsThirdRowFactor G δ u) :
    IsThirdRowFactor G (2 * (δ + ε)) (expU (Complex.I • B) * u) := by
  have hy := norm_expU_I_smul_sub_one_le_two_mul (hn.trans (by linarith))
  have hh := norm_mul_mul_sub_one_le (hy.trans (mul_le_mul_of_nonneg_left hn (by norm_num :
    (0 : ℝ) ≤ 2))) hu.2 (show ‖(1 : Mat) - 1‖ ≤ (0 : ℝ) by simp)
  rw [mul_one] at hh
  refine ⟨mul_mem (Subgroup.mem_sup_left (expU_mem_complexified hG hB)) hu.1, hh.trans ?_⟩
  nlinarith [(norm_nonneg _).trans hu.2]

/-- At the end on the near side of a crossing bond, `k₂ = v g₂⁻¹` and `h = κ₁v`. -/
theorem crossing {v k h : GLN} (hv : v ∈ G.carrier) (hk : k = v * u⁻¹) (hh : h = w * v)
    (hu : IsThirdRowFactor G δ u) (hw : IsThirdRowFactor G δ w) (hs : δ ≤ 1 / 2) :
    IsThirdRowFactor G (6 * δ) (k * h⁻¹) := by
  have hv' := Subgroup.mem_sup_right (S := G.complexified) hv
  have hi : IsThirdRowFactor G (2 * δ) (v * u⁻¹ * v⁻¹) := by
    refine ⟨mul_mem (mul_mem hv' (inv_mem hu.1)) (inv_mem hv'), ?_⟩
    rw [LatticePaths.norm_conj_sub_one' (G.unitary _ hv)]
    exact Units.norm_inv_sub_one_le_two_mul _ hu.2 hs
  rw [hk, hh, mul_inv_rev, ← mul_assoc]
  exact (hi.div hw hs).mono (by linarith)

end IsThirdRowFactor

/-- The comparisons in the proof of `prop:third-configuration` (ii). The arguments
are the transported datum and the average of the cut-off move, before division.
`δ` bounds each small factor, so it may vary from bond to bond. -/
inductive IsThirdRowComparison (G : GaugeGroup N) (δ : ℝ) : GLN → GLN → Prop
  /-- `eq:second-trivial`, with changes `u,w` at the two ends (possibly one). -/
  | box {k k' u D w : GLN} (hk : k ∈ G.complexified ⊔ G.carrier)
      (hAd : ∀ X : Mat, ‖Ad k⁻¹ X‖ ≤ 2 * ‖X‖)
      (hu : IsThirdRowFactor G δ u) (hD : IsThirdRowFactor G δ D)
      (hw : IsThirdRowFactor G δ w) :
      IsThirdRowComparison G δ (k⁻¹ * (u * D * w⁻¹) * k') (k⁻¹ * k')
  /-- Both ends near the hole. The two averages are taken in the box gauge. -/
  | surface {v v' A B : GLN} (hv : v ∈ G.carrier)
      (ha : IsThirdRowFactor G δ A) (hb : IsThirdRowFactor G δ B) :
      IsThirdRowComparison G δ (v⁻¹ * A * v') (v⁻¹ * B * v')
  /-- The averages with the full and cut-off stage moves, relative to `M = Mⁱ(W₂)`. -/
  | stage {u A w B M : GLN} (hm : M ∈ G.complexified ⊔ G.carrier)
      (hAd : ∀ X : Mat, ‖Ad M X‖ ≤ 2 * ‖X‖)
      (hu : IsThirdRowFactor G δ u) (hw : IsThirdRowFactor G δ w)
      (ha : IsThirdRowFactor G δ (A * M⁻¹)) (hb : IsThirdRowFactor G δ (B * M⁻¹)) :
      IsThirdRowComparison G δ (u * A * w⁻¹) B

namespace IsThirdRowComparison

variable {δ : ℝ} {V W : (Matrix (Fin N) (Fin N) ℂ)ˣ}

private theorem conj_bound {u v : GLN} (hu : u ∈ G.complexified ⊔ G.carrier)
    (hAd : ∀ X : Mat, ‖Ad u X‖ ≤ 2 * ‖X‖) (hv : IsThirdRowFactor G δ v) :
    IsThirdRowFactor G (2 * δ) (u * v * u⁻¹) := by
  refine ⟨mul_mem (mul_mem hu hv.1) (inv_mem hu), ?_⟩
  have heq : ((u * v * u⁻¹ : GLN) : Mat) - 1 = Ad u ((v : Mat) - 1) := by
    simp only [Ad, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
  rw [heq]
  exact (hAd _).trans (by linarith [hv.2])

/-- The local quotient estimate in (ii) of `prop:third-configuration`, before
applying the logarithmic chart. -/
theorem quotient (H : IsThirdRowComparison G δ V W) (hs : δ ≤ 1 / 32) :
    IsThirdRowFactor G (34 * δ) (V * W⁻¹) := by
  cases H with
  | @box k k' u D w hk hAd hu hD hw =>
    have h : IsThirdRowFactor G (8 * δ) (u * D * w⁻¹) :=
      ⟨mul_mem (mul_mem hu.1 hD.1) (inv_mem hw.1),
        norm_mul_mul_inv_sub_one_le (by linarith) hu.2 hD.2 hw.2⟩
    rw [show k⁻¹ * (u * D * w⁻¹) * k' * (k⁻¹ * k')⁻¹ = k⁻¹ * (u * D * w⁻¹) * (k⁻¹)⁻¹ by group]
    exact (conj_bound (inv_mem hk) hAd h).mono (by linarith [(norm_nonneg _).trans hu.2])
  | @surface v v' A B hv ha hb =>
    have h := ha.div hb (by linarith)
    rw [show v⁻¹ * A * v' * (v⁻¹ * B * v')⁻¹ = v⁻¹ * (A * B⁻¹) * (v⁻¹)⁻¹ by group]
    refine ⟨mul_mem (mul_mem (Subgroup.mem_sup_right (inv_mem hv)) h.1)
      (inv_mem (Subgroup.mem_sup_right (inv_mem hv))), ?_⟩
    rw [LatticePaths.norm_conj_sub_one' (G.unitary _ (inv_mem hv))]
    exact h.2.trans (by linarith [(norm_nonneg _).trans ha.2])
  | @stage u A w _ M hm hAd hu hw ha hb =>
    have hδ := (norm_nonneg _).trans hu.2
    have hw' := conj_bound hm hAd hw
    have h : IsThirdRowFactor G (8 * (2 * δ)) (u * (A * M⁻¹) * (M * w * M⁻¹)⁻¹) :=
      ⟨mul_mem (mul_mem hu.1 ha.1) (inv_mem hw'.1),
        norm_mul_mul_inv_sub_one_le (by linarith) (hu.2.trans (by linarith))
          (ha.2.trans (by linarith)) hw'.2⟩
    rw [show u * A * w⁻¹ * W⁻¹ =
      u * (A * M⁻¹) * (M * w * M⁻¹)⁻¹ * (W * M⁻¹)⁻¹ by group]
    exact (h.div hb (by linarith)).mono (by linarith)

/-- Case (2), outside the nine-unit neighbourhood or crossing its edge.
The factor at a far end is one. -/
theorem of_second_trivial {k k' l r : GLN} (hW : k * W * k'⁻¹ = 1)
    (hk : k ∈ G.complexified ⊔ G.carrier) (hAd : ∀ X : Mat, ‖Ad k⁻¹ X‖ ≤ 2 * ‖X‖)
    (hl : IsThirdRowFactor G δ (k * l⁻¹)) (hr : IsThirdRowFactor G δ (k' * r⁻¹))
    (hV : IsThirdRowFactor G δ V) : IsThirdRowComparison G δ (l⁻¹ * V * r) W := by
  have hw : W = k⁻¹ * k' := by
    calc W = k⁻¹ * (k * W * k'⁻¹) * k' := by group
         _ = _ := by rw [hW, mul_one]
  rw [hw, show l⁻¹ * V * r = k⁻¹ * (k * l⁻¹ * V * (k' * r⁻¹)⁻¹) * k' by group]
  exact .box hk hAd hl hV hr

/-- Case (4), after covariance of the full stage average `A`. -/
theorem of_stage {k k' l r A M : GLN} (hV : V = k * A * k'⁻¹)
    (hm : M ∈ G.complexified ⊔ G.carrier) (hAd : ∀ X : Mat, ‖Ad M X‖ ≤ 2 * ‖X‖)
    (hl : IsThirdRowFactor G δ (l⁻¹ * k)) (hr : IsThirdRowFactor G δ (r⁻¹ * k'))
    (ha : IsThirdRowFactor G δ (A * M⁻¹)) (hb : IsThirdRowFactor G δ (W * M⁻¹)) :
    IsThirdRowComparison G δ (l⁻¹ * V * r) W := by
  rw [hV, show l⁻¹ * (k * A * k'⁻¹) * r = l⁻¹ * k * A * (r⁻¹ * k')⁻¹ by group]
  exact .stage hm hAd hl hr ha hb

/-- The comparison at the trivial fields, for every radius. -/
theorem one (G : GaugeGroup N) (h : 0 ≤ δ) : IsThirdRowComparison G δ 1 1 := by
  simpa using surface (v' := 1) (one_mem G.carrier) (.one G h) (.one G h)

open AverageHolo in
/-- Case (2) with both ends near the surface. The estimates are on all the bonds
in the union of the two blocks, with the field size in units of the layer. -/
theorem exists_surface [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] (L : ℕ) :
    ∃ c > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
    ∀ {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)} {U W : Config N S.size}
      {A B : Form1 N S.size} {κ v h : Site S.size → GLN} {t : ℝ}, 0 ≤ t → t ≤ c →
      EqOnBondsIn (S.bondCells hi b) U ((moveC 1 ((S.spacing 0 : ℂ) • A)).gauge κ) →
      EqOnBondsIn (S.bondCells hi b) (W.gauge v) (moveC 1 ((S.spacing 0 : ℂ) • B)) →
      h ((S.cells i hi).centre b.2) = κ ((S.cells i hi).centre b.2) *
        v ((S.cells i hi).centre b.2) →
      h ((S.cells i hi).centre (b.2 + unit _ b.1)) =
        κ ((S.cells i hi).centre (b.2 + unit _ b.1)) *
          v ((S.cells i hi).centre (b.2 + unit _ b.1)) →
      v ((S.cells i hi).centre b.2) ∈ G.carrier →
      (∀ d ∈ bondsIn (S.bondCells hi b), A d.1 d.2 ∈ G.lieC ∧ S.spacing i * ‖A d.1 d.2‖ ≤ t) →
      (∀ d ∈ bondsIn (S.bondCells hi b), B d.1 d.2 ∈ G.lieC ∧ S.spacing i * ‖B d.1 d.2‖ ≤ t) →
      IsThirdRowComparison G (K * t)
        ((S.complexAverages U).transform (fun x ↦ (h x)⁻¹) i b.1 b.2)
        (S.complexAverages W i b.1 b.2) := by
  obtain ⟨c, hc, K, hK, hav⟩ := Scales.exists_complexAverages_near_one G L
  refine ⟨c, hc, K, hK, ?_⟩
  intro S hL hm i hi b U W A B κ v h t ht hs hu hw hl hr hv ha hb
  have small (F : Form1 N S.size) (hf : ∀ d ∈ bondsIn (S.bondCells hi b),
      F d.1 d.2 ∈ G.lieC ∧ S.spacing i * ‖F d.1 d.2‖ ≤ t) :
      IsThirdRowFactor G (K * t)
        (S.complexAverage i hi (moveC 1 ((S.spacing 0 : ℂ) • F)) b.1 b.2) := by
    have hn := hav hL hm (S.isUnion_bondCells hi b) (U := moveC 1 ((S.spacing 0 : ℂ) • F))
      (P := 1) (𝔞 := F) (p := 0) hc.le ht hs (fun _ _ ↦ ⟨one_mem _, by simp⟩) hf
      (fun _ _ ↦ by simp [Config.gauge]) le_rfl (hi := hi) (b := b)
      (Scales.mem_bondsWithin.2
        ⟨S.centre_mem_bondCells_left hi b, S.centre_mem_bondCells_right hi b⟩)
    rw [zero_add, Scales.complexAverages_of_le _ hi] at hn
    exact ⟨Subgroup.mem_sup_left hn.1, hn.2⟩
  rw [ComplexData.transform, dite_eq_left hi, inv_inv, hl, hr,
    Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi,
    Scales.complexAverage_congr hu, Scales.complexAverage_gauge, Config.gauge,
    Scales.complexAverage_eq_of_gauge_eq hw]
  convert surface (v' := v ((S.cells i hi).centre (b.2 + unit _ b.1))) hv
    (small A ha) (small B hb) using 1
  exact (show ∀ a b c d e : GLN, (a * b)⁻¹ * (a * c * d⁻¹) * (d * e) =
    b⁻¹ * c * e from fun _ _ _ _ _ ↦ by group) _ _ _ _ _

/-- For a complex background `W₂` which is a small move of a regular real field,
the relative average costs only the size of the additional move. Use the two-move
bound on a disk in that move, then Schwarz's lemma at its centre. In case (4) use
this twice, with `I = 𝔞_X` and `I = χ_X 𝔞_X`, on the same two blocks. -/
theorem exists_stage_average [NeZero N] {r : ℝ} (hr : G.IsLogRadius r)
    [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
    ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
    ∀ {X : Finset (Site S.size)} {U : GField G S.size} {α : ℝ}, 0 ≤ α → α ≤ c →
      SupportField.restrict X U ∈ regularFields D X hG α →
    ∀ {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)},
      b ∈ S.bondsMeeting i hi (D.Ω i) → S.bondCells hi b ⊆ X →
    ∀ {A I : Form1 N S.size} {W : Config N S.size} {t : ℝ}, 0 ≤ t → t ≤ c →
      EqOnBondsIn (S.bondCells hi b) W (expMul (S.spacing 0 : ℂ) A U.toConfig) →
      (∀ d ∈ bondsIn (S.bondCells hi b), A d.1 d.2 ∈ G.lieC ∧
        D.spacingAt d.2 * ‖A d.1 d.2‖ ≤ c) →
      (∀ d ∈ bondsIn (S.bondCells hi b), I d.1 d.2 ∈ G.lieC ∧
        D.spacingAt d.2 * ‖I d.1 d.2‖ ≤ t) →
      S.complexAverage i hi W b.1 b.2 ∈ G.complexified ⊔ G.carrier ∧
      (∀ Z : Mat, ‖Ad (S.complexAverage i hi W b.1 b.2) Z‖ ≤ 2 * ‖Z‖) ∧
      IsThirdRowFactor G (K * t) (S.complexAverage i hi (expMul (S.spacing 0 : ℂ) I W) b.1 b.2 *
        (S.complexAverage i hi W b.1 b.2)⁻¹) := by
  obtain ⟨a, ha, B, hB, hav⟩ := DomainSeq.exists_complexAverage_eq_of_two_moves hr hG L
  have hB₀ : 0 < B := by linarith
  set c := min (a / 2) (1 / (32 * B))
  have hc : 0 < c := by positivity
  have hca : c ≤ a / 2 := min_le_left _ _
  have hcb : c * (32 * B) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨c, hc, 1 / c + 1, by linarith [one_div_pos.2 hc], ?_⟩
  intro S hL hm e he R D hR X U α hα hαc hU i hi b hb hX A I W t ht htc hW hA hI
  let F (z : ℂ) := expMul (S.spacing 0 : ℂ) (z • I) W
  let M (z : ℂ) := S.complexAverage i hi (F z) b.1 b.2
  let g : GLN := fieldAverage S hr i hi U b.1 b.2
  have hg : g ∈ G.carrier := (fieldAverage S hr i hi U b.1 b.2).2
  have key (z : ℂ) (hz : ‖z‖ * t ≤ c) :
      S.IsAverageDefined i hi (F z) b ∧ IsThirdRowFactor G (1 / 8) (M z * g⁻¹) := by
    have hzI (d) (hd : d ∈ bondsIn (S.bondCells hi b)) :
        (z • I) d.1 d.2 ∈ G.lieC ∧ D.spacingAt d.2 * ‖(z • I) d.1 d.2‖ ≤ c := by
      obtain ⟨h₁, h₂⟩ := hI d hd
      refine ⟨(G.lieCSubmodule hG).smul_mem z h₁, ?_⟩
      rw [Pi.smul_apply, Pi.smul_apply, norm_smul, mul_left_comm]
      exact (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)).trans hz
    obtain ⟨hdef, Y, hY, hy, hEq⟩ := hav hL hm D hR hα (hαc.trans (by linarith)) hU
      (W := F z) hc.le hc.le (by linarith) hA hzI
      (fun d hd ↦ by simp only [F, expMul, hW d hd]) hi hb hX (Finset.Subset.refl _)
    change M z = expU (Complex.I • Y) * g at hEq
    refine ⟨hdef, ?_⟩
    rw [hEq, mul_inv_cancel_right]
    exact ⟨Subgroup.mem_sup_left (expU_mem_complexified hG hY),
      (norm_expU_I_smul_sub_one_le_two_mul (by nlinarith : ‖Y‖ ≤ 1)).trans (by nlinarith)⟩
  have h₀ := (key 0 (by simpa using hc.le)).2
  have h₁ : ‖(1 : ℂ)‖ * t ≤ c := by simpa using htc
  have hm₀ : M 0 = S.complexAverage i hi W b.1 b.2 := by simp [M, F, expMul_zero_left]
  have hm₁ : M 1 = S.complexAverage i hi (expMul (S.spacing 0 : ℂ) I W) b.1 b.2 := by
    simp [M, F]
  have rel (z : ℂ) (hz : ‖z‖ * t ≤ c) : IsThirdRowFactor G 1 (M z * (M 0)⁻¹) := by
    have H := (key z hz).2.div h₀ (by norm_num)
    rw [show M z * g⁻¹ * (M 0 * g⁻¹)⁻¹ = M z * (M 0)⁻¹ by group] at H
    exact H.mono (by norm_num)
  rw [← hm₀, ← hm₁]
  refine ⟨?_, fun Z ↦ ?_, (rel 1 h₁).1, ?_⟩
  · simpa using mul_mem h₀.1 (Subgroup.mem_sup_right (S := G.complexified) hg)
  · simpa using (norm_Ad_mul_le_two (h₀.2.trans (by norm_num)) hg Z).1
  rcases ht.eq_or_lt with hzero | ht'
  · have H : M 1 = M 0 := by
      apply Scales.complexAverage_congr (b := b)
      intro d hd
      have hp : 0 < D.spacingAt d.2 := S.spacing_pos _
      have hI₀ := (hI d hd).2
      have heq : I d.1 d.2 = 0 := norm_le_zero_iff.1 (by nlinarith)
      simp [F, expMul, heq]
    rw [H, mul_inv_cancel, Units.val_one, sub_self, norm_zero]
    positivity
  have hone : ‖(1 : ℂ)‖ ≤ c / t := (le_div_iff₀ ht').2 h₁
  have H := Complex.norm_sub_le_div_mul_norm_sub_of_mapsTo_ball_of_mem_closedBall
    (f := fun z : ℂ ↦ ((M z * (M 0)⁻¹ : GLN) : Mat)) (c := 0) (z := 1)
    (R₁ := c / t) (R₂ := 1) (fun z hz ↦ ?_) (fun z hz ↦ ?_) (by simpa using hone) ?_
  · simp only [mul_inv_cancel, Units.val_one, sub_zero, norm_one, mul_one] at H
    refine H.trans ?_
    rw [div_div_eq_mul_div, one_mul, add_mul, one_div, ← div_eq_inv_mul]
    exact le_add_of_nonneg_right (by positivity)
  · have hd := (key z ((le_div_iff₀ ht').1 (mem_ball_zero_iff.1 hz).le)).1
    have han : AnalyticAt ℂ (fun z ↦ (M z : Mat)) z := by
      refine hd.analyticAt (U := F) fun d _ ↦ ?_
      exact analyticAt_expMul (A := fun z : ℂ ↦ z • I) (U := fun _ ↦ W)
        (analyticAt_id.smul analyticAt_const) analyticAt_const
    exact (han.fun_mul analyticAt_const).differentiableAt.differentiableWithinAt
  · rw [mul_inv_cancel, Units.val_one]
    exact (rel z ((le_div_iff₀ ht').1 (mem_ball_zero_iff.1 hz).le)).2
  · rw [mul_inv_cancel, Units.val_one]
    exact (rel 1 h₁).2

end IsThirdRowComparison


open SequenceIndex

namespace Label.AreSmallOld

variable {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}
  {h k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {kX eX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {KE δ ϑ δn δmax ς qE m₂ r' κ : ℝ} {δ' : ℕ → ℝ}
  {ω : Finset (C.pi n ℓ.ord_le).Idx → ℝ}
  {D : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {d : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ}
  {U : Config N C.size} {X : Finset (C.pi n ℓ.ord_le).Idx} {x : Site C.size}

local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "mcExp" =>
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "r₉" => 9 * C.L ^ mcExp *
  C.L ^ (OperationParams.oldOrder (ROperationParams.toOperationParams P) n)
local notation "old" => chainOldSeq h𝒳 hL
local notation "σ" => C.M * C.R (OperationParams.oldOrder (ROperationParams.toOperationParams P) n
  + 1) * C.L ^ (OperationParams.oldOrder (ROperationParams.toOperationParams P) n + 1)
local notation "stage" => IsStageFrameBounds h𝒳 hL 𝔫 aX k₂ kX eX KE δ ϑ δn δmax δ' ω D d U

/-- The change at either end of the mixed bond of case (4). Only an end off
the support needs the error estimate of `lem:stage-frame` (ii). -/
theorem IsStageFrameBounds.stage_end (H : stage X)
    (hx : x ∈ detB ℓ.toDomainSeq.toDomSeq)
    (hnear : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : x ∉ siteNbhd hole r₉) (hσ : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hh : h x = kX X x ∨ h x = k₂ (bc (old).toDomSeq x))
    (he : eX X x ∈ G.complexified ⊔ G.carrier)
    (hKE : 0 ≤ KE) (hδ : 0 ≤ δ) (hD : 0 ≤ D X x) (hϑ : 0 ≤ ϑ) (hς : ϑ ≤ ς)
    (hn : 0 ≤ δn) (hm : 0 ≤ δmax)
    (hq : KE * (P.depth + 1) * (δn + δmax) + ω X ≤ qE) :
    IsThirdRowFactor G (qE + KE * ς) ((h x)⁻¹ * kX X x) := by
  have hs := H.error_le_qE hx hnear hfar hσ hKE hδ hD hϑ hς hn hm hq
  rcases hh with hh | hh
  · rw [hh, inv_mul_cancel]
    exact .one G ((norm_nonneg _).trans hs)
  rw [hh, H.gauge_eq x hx hnear hfar, inv_mul_cancel_left]
  exact ⟨he, hs⟩

/-- The size for the comparison of stage averages in case (4), in the units of
the layer of the bond. This applies to the full field, its cut-off and the difference. -/
theorem IsStageFrameBounds.stage_field (H : stage X)
    (hnear : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hσ : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (i : ℕ) (μ : Fin 4) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    C.spacing i * ‖(t : ℂ) • aX X μ x‖ ≤ C.spacing i / ℓ.toDomainSeq.spacingAt x *
      stageFieldBound C n KE δ ϑ δn δ' (ℓ.toDomainSeq.toDomSeq.sc x)
        ((old).spacingAt x) (D X x) (d X x) (ω X) := by
  have hp : 0 < ℓ.toDomainSeq.spacingAt x := C.spacing_pos _
  have hi := C.spacing_pos i
  have hs := (mul_norm_le_unitNorm hp.le μ).trans (H.field_le x hnear hσ)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ht.2) hi.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (div_nonneg hi.le hp.le))
  rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']

end Label.AreSmallOld

/-- Part (ii) on a bond of the refinement with a local comparison. In particular
`δ` can carry the finer rate of a box bond away from both cut-offs. -/
theorem IsThirdRowComparison.exponent [NeZero N] [CompactSpace G.carrier]
    {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
    {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    {V : ComplexData N C.toScales} {W : Config N C.size} {h : Site C.size → GLN} {δ : ℝ}
    (hb : h𝒳.IsThirdExponentBond hL χ i hi b)
    (H : IsThirdRowComparison G δ (V.transform (fun x ↦ (h x)⁻¹) i b.1 b.2)
      (C.complexAverages W i b.1 b.2)) (hs : δ ≤ 1 / 32)
    (hc : 34 * δ ≤ (exists_bondRows_mem_lieC G).choose) :
    h𝒳.thirdExponent hL χ h V W i b.1 b.2 ∈ G.lieC ∧
    ‖h𝒳.thirdExponent hL χ h V W i b.1 b.2‖ ≤ 68 * δ ∧
    expU (Complex.I • h𝒳.thirdExponent hL χ h V W i b.1 b.2) *
      C.complexAverages W i b.1 b.2 = V.transform (fun x ↦ (h x)⁻¹) i b.1 b.2 := by
  have hf := H.quotient hs
  rw [show 68 * δ = 2 * (34 * δ) by ring]
  exact Label.AreSmallOld.thirdExponent_spec (G := G) (W := W) (V := V) (h := h)
    hb hf.1 hf.2 hc

end CoreLean.WilsonLoop
