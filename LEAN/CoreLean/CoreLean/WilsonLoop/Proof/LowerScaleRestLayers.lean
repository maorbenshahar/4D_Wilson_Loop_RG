module

public import CoreLean.WilsonLoop.Core.LayerBondBridge
public import CoreLean.WilsonLoop.Proof.LowerScaleActualBase
public import CoreLean.WilsonLoop.Proof.LowerScaleActualFamilies

/-!
# Lower reads across layer boundaries

## Main statements

* `DomainSeq.bpt_cell_subset` locates the whole block at a determining point.
* `Label.lowerCellCube_subset_prev` locates the larger reading box of `def:lower-cells`.
* `IsLayerPairRep.lowerSecondMove_of_subset` glues (E3) and (E4) in the common
  unit of the preceding layer, using the layer at the first site of each test.
* `SecondMove.succ` changes to the reading unit in `prop:lower-scale-chain`.

The change of unit costs L for the field and L² for its gradient. For (E4)
the remainder p has weight three in `eq:local-divergence-size`. The common
bound for all five tests includes this extra power of L.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open SequenceIndex LatticePaths Blocks

variable {N n j i m : ℕ} {G : GaugeGroup N} {C : CubeSystem} {S : Scales}

/-- A determining point of layer i has its entire cell in Ωᵢ, hence also
in Ωᵢ₋₁. This uses the partition at i itself. -/
theorem DomainSeq.bpt_cell_subset {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq S e he R) (y : BPt D.toSeqDom) :
    (S.cells y.1.1 y.2.1).sites (D.bptSite y) ⊆ D.Ω y.1.1 :=
  ((D.isUnion_cells y.2.1).centre_mem_iff _).1 (Finset.mem_sdiff.1 (D.centre_bptSite_mem y)).1

/-- At a deep cell, every site of Q_* is in the preceding region. -/
theorem Label.lowerCellCube_subset_prev {ℓ : Label C n} {hj : j ≤ C.k} {b : (C.pi j hj).Idx}
    (hi : j + 2 ≤ ℓ.cellLayer hj b) :
    ℓ.lowerCellCube hj b ⊆ ℓ.Ω (ℓ.cellLayer hj b - 1) := by
  intro x hx
  have hin : ℓ.cellLayer hj b ≤ n := ℓ.topLayer_le _
  have he : ℓ.cellLayer hj b - 1 + 1 = ℓ.cellLayer hj b := by omega
  refine (ℓ.sep _ (by omega) (by omega)).mem_of_dinf_le (Nat.succ_pos _)
    (by rw [he]; exact centre_mem_Ω_cellLayer (hj := hj) (Q := b)) ?_
  have hb := (mem_siteBox.1 hx).trans (Label.cellReach_mul_side_le hi)
  exact hb.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 3 ≤ 27))).trans
    (Nat.le_succ _))

variable [NeZero N] {R : EvaluationRadii} {Ω : ℕ → Finset (Site C.size)}
  {X Y : Finset (Site C.size)} {P : PairSpaceParams N C G} {V : SupportField G X}
  {p : PairOn N X} {B : Form1 N C.size} {F : SecondEntryForms N C.size} {r d : ℝ}

/-- Core (E3) on an arbitrary part of Ωᵢ. The second ends and plaquette
corners may lie in other layers of X. -/
theorem IsLayerPairRep.lowerField_of_subset
    (h : IsLayerPairRep C G P.βd P.Br Ω m (R.plusBounds P.β m) p V B F)
    (hi : i ≤ m) (hX : Y ⊆ X) (hΩ : Y ⊆ Ω i) (hr : ∀ l, i ≤ l → l ≤ m → R.ρ₁ l ≤ r) :
    IsFieldOfSize C.toScales (V.extend 1).toConfig Y i r B := by
  have H (l) (hil : i ≤ l) (hl : l ≤ m) : (R.plusBounds P.β m).form l ≤ r :=
    (mul_le_of_le_one_left (R.ρ₁_pos l).le
      (layerFactorPlus_le_one R.θ_pos.le R.θ_lt_one.le P.β_pos.le P.β_lt_one.le _ _)).trans
        (hr l hil hl)
  constructor
  · intro b hb
    have hx := (mem_bondsIn.1 hb).1
    obtain ⟨l, hil, hl, hx'⟩ := exists_mem_layerOf hi (hX hx) (hΩ hx)
    exact (mul_le_mul_of_nonneg_right (C.spacing_monotone hil) (norm_nonneg _)).trans
      ((h.form_le l hl b (bondsIn_mono hX hb) hx').trans (H l hil hl))
  · intro x μ ν hp
    have hx := hp (mem_plaqCorners_self _ _ _)
    obtain ⟨l, hil, hl, hx'⟩ := exists_mem_layerOf hi (hX hx) (hΩ hx)
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (C.spacing_pos i).le (C.spacing_monotone hil) 2) (norm_nonneg _)).trans
      ((h.grad_le l hl x hx' μ ν (hp.trans hX)).trans (H l hil hl))

/-- The five numbers of (E4) on Y in unit aᵢ. For the Hölder tests the
second site ranges over X throughout the layer comparison. -/
theorem IsLayerPairRep.lowerSize_of_subset
    (h : IsLayerPairRep C G P.βd P.Br Ω m (R.plusBounds P.β m) p V B F)
    (hi : i ≤ m) (hX : Y ⊆ X) (hΩ : Y ⊆ Ω i)
    (hd : ∀ l, i ≤ l → l ≤ m → R.ρ₀ l / R.CJ ≤ d) :
    F.IsOfSizeOn (V.extend 1).toConfig X Y i P.βd d := by
  refine SecondEntryForms.IsOfSizeOn.of_forall_mem fun x hx ↦ ?_
  obtain ⟨l, hil, hl, hx'⟩ := exists_mem_layerOf hi (hX hx) (hΩ hx)
  have hJ := zero_le_one.trans R.one_le_CJ
  have hle : (R.plusBounds P.β m).size l ≤ R.ρ₀ l / R.CJ :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_left (R.ρ₀_pos l).le
      (layerFactorPlus_le_one R.θ_pos.le R.θ_lt_one.le P.β_pos.le P.β_lt_one.le _ _)) hJ
  have hd' := div_nonneg (R.ρ₀_pos l).le hJ
  refine ⟨_, hx', ((((h.size l hl).mono_const hle).of_scale_le hil hd'
    P.βd_pos.le).mono_const ?_)⟩
  refine (mul_le_of_le_one_left hd' ?_).trans (hd l hil hl)
  exact pow_le_one₀ (div_nonneg (C.spacing_pos i).le (C.spacing_pos l).le)
    ((div_le_one (C.spacing_pos l)).2 (C.spacing_monotone hil))

/-- Core `prop:lower-scale-chain` (c) on a reading box meeting several layers,
at the lowest guaranteed index. -/
theorem IsLayerPairRep.lowerSecondMove_of_subset {c : Site C.size} {ρ : ℕ}
    (h : IsLayerPairRep C G P.βd P.Br Ω m (R.plusBounds P.β m) p V B F)
    (hi : i ≤ m) (hX : siteBox c ρ ⊆ X) (hΩ : siteBox c ρ ⊆ Ω i)
    (hr : ∀ l, i ≤ l → l ≤ m → R.ρ₁ l ≤ r)
    (hd : ∀ l, i ≤ l → l ≤ m → R.ρ₀ l / R.CJ ≤ d) (hρ : 4 * ρ < C.size) :
    SecondMove (S := C.toScales) G (V.extend 1).toConfig i P.βd r d
      (p.restrict hX) B F := by
  refine { cfg := ?_
           mem := fun b hb ↦ h.form_mem b (bondsIn_mono hX hb)
           field := h.lowerField_of_subset hi hX hΩ hr
           entry := h.forms.restrict hX
           size := ((h.lowerSize_of_subset hi hX hΩ hd).mono hX Finset.Subset.rfl).hasBaseSize hρ }
  intro b
  rw [PairOn.restrict_U, h.eq, expMul, SupportField.toConfig_extend_of_mem V (bondsIn_mono hX b.2)]

open Transports LatticeKappa SpaceStability

variable {U : Config N S.size} {β : ℝ}

omit [NeZero N] in
/-- Change the unit of a component by L. The supremum costs L².
For increments longer than the old unit we use the two supremum bounds. -/
theorem BaseComponent.succ {T : Site S.size → Prop} {f : Form0 N S.size}
    (h : BaseComponent U T (S.spacing i) β d f)
    (hU : IsGField G U) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d) :
    BaseComponent U T (S.spacing (i + 1)) β (2 * (S.L : ℝ) ^ 3 * d) f := by
  have ha := S.spacing_pos i
  have hL : 1 ≤ (S.L : ℝ) := by exact_mod_cast S.L_pos
  have hL' : 0 < (S.L : ℝ) := by linarith
  have he : 2 * (S.L : ℝ) ^ 3 * d / S.spacing (i + 1) ^ 2 =
      2 * S.L * (d / S.spacing i ^ 2) := by
    rw [S.spacing_succ]
    field_simp
  constructor
  · intro x hx
    rw [he]
    exact (h.norm_le x hx).trans (le_mul_of_one_le_left (by positivity) (by linarith))
  intro x z hx hz hpos hdist γ hγ
  have hratio : S.spacing 0 * d1 x z / S.spacing i =
      S.L * (S.spacing 0 * d1 x z / S.spacing (i + 1)) := by
    rw [S.spacing_succ]
    field_simp
  have h₀ := S.spacing_pos 0
  have ha' := S.spacing_pos (i + 1)
  have hpow : 0 ≤ (S.spacing 0 * d1 x z / S.spacing (i + 1)) ^ β :=
    Real.rpow_nonneg (by positivity) _
  have hscale : (S.spacing 0 * d1 x z / S.spacing i) ^ β ≤
      S.L * (S.spacing 0 * d1 x z / S.spacing (i + 1)) ^ β := by
    rw [hratio, Real.mul_rpow hL'.le (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hL hβ.2) hpow
  rw [he]
  by_cases hsmall : S.spacing 0 * d1 x z ≤ S.spacing i
  · refine (h.holder x z hx hz hpos hsmall γ hγ).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hscale (show 0 ≤ d / S.spacing i ^ 2 by positivity),
      mul_nonneg (show 0 ≤ (S.L : ℝ) * (d / S.spacing i ^ 2) by positivity) hpow]
  · have hlarge := (Real.one_le_rpow ((one_le_div ha).2 (le_of_not_ge hsmall)) hβ.1).trans
      hscale
    refine (norm_sub_le _ _).trans ?_
    rw [G.opNorm_Ad (hU.hol_mem γ)]
    linarith only [h.norm_le z hz, h.norm_le x hx,
      mul_le_mul_of_nonneg_left hlarge (show 0 ≤ d / S.spacing i ^ 2 by positivity)]

omit [NeZero N] in
/-- The move at the next index. The field alone has the sharper bound Lr
on the bonds. Its first differences require L²r. -/
theorem SecondMove.succ {Q : Finset (Site S.size)} {q : PairOn N Q}
    {A : Form1 N S.size} {H : SecondEntryForms N S.size}
    (h : SecondMove G U i β r d q A H) (hU : IsGField G U)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    (∀ b ∈ bondsIn Q, S.spacing (i + 1) * ‖A b.1 b.2‖ ≤ S.L * r) ∧
    SecondMove G U (i + 1) β ((S.L : ℝ) ^ 2 * r) (2 * (S.L : ℝ) ^ 3 * d) q A H := by
  have hL : 1 ≤ (S.L : ℝ) := by exact_mod_cast S.L_pos
  have ha := S.spacing_pos i
  have hL' : 0 < (S.L : ℝ) := by linarith
  have hA (b) (hb : b ∈ bondsIn Q) : S.spacing (i + 1) * ‖A b.1 b.2‖ ≤ S.L * r := by
    rw [S.spacing_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.field.A_le b hb) hL'.le
  refine ⟨hA, h.cfg, h.mem, ⟨fun b hb ↦ (hA b hb).trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hL (by decide : 2 ≠ 0)) hr), ?_⟩,
    h.entry, ⟨fun μ ν ↦ (h.size.K μ ν).succ hU hβ hd, h.size.ψ.succ hU hβ hd, ?_⟩⟩
  · intro x μ ν hp
    rw [S.spacing_succ, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.field.grad_le x μ ν hp) (sq_nonneg _)
  · intro b hb
    refine (h.size.p b hb).trans ?_
    rw [S.spacing_succ, mul_pow]
    field_simp
    linarith

/-- Core `prop:lower-scale-chain` (c) in the reading unit of a deep cell.
The input radii may be taken from `eventually_lowerPairBounds`. -/
theorem IsLayerPairRep.lowerSecondMove_cell {ℓ : Label C n} {hj : j ≤ C.k}
    {b : (C.pi j hj).Idx}
    (h : IsLayerPairRep C G P.βd P.Br Ω m (R.plusBounds P.β m) p V B F)
    (hi : j + 2 ≤ ℓ.cellLayer hj b) (hm : ℓ.cellLayer hj b - 1 ≤ m)
    (hX : ℓ.lowerCellCube hj b ⊆ X)
    (hΩ : ℓ.Ω (ℓ.cellLayer hj b - 1) ⊆ Ω (ℓ.cellLayer hj b - 1))
    (hr : ∀ l, ℓ.cellLayer hj b - 1 ≤ l → l ≤ m → R.ρ₁ l ≤ r)
    (hd : ∀ l, ℓ.cellLayer hj b - 1 ≤ l → l ≤ m → R.ρ₀ l / R.CJ ≤ d)
    (hT : 32 * C.M * C.L ^ C.k ≤ C.size) :
    SecondMove (S := C.toScales) G (V.extend 1).toConfig (ℓ.cellLayer hj b) P.βd
      ((C.L : ℝ) ^ 2 * r) (2 * (C.L : ℝ) ^ 3 * d) (p.restrict hX) B F := by
  have hM := h.lowerSecondMove_of_subset hm hX ((Label.lowerCellCube_subset_prev hi).trans hΩ)
    hr hd (Label.lowerCellCube_small hi hT)
  have hr' := (R.ρ₁_pos m).le.trans (hr m hm le_rfl)
  have hd' := (div_nonneg (R.ρ₀_pos m).le (zero_le_one.trans R.one_le_CJ)).trans (hd m hm le_rfl)
  have H := (hM.succ (V.extend 1).isGField_toConfig ⟨P.βd_pos.le, P.βd_lt_one.le⟩ hr' hd').2
  rwa [show ℓ.cellLayer hj b - 1 + 1 = ℓ.cellLayer hj b by omega] at H

end CoreLean.WilsonLoop

end
