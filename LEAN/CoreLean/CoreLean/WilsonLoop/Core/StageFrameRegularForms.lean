module

public import CoreLean.WilsonLoop.Core.ChainLiftSource
public import CoreLean.WilsonLoop.Core.StageFrameSharedHole

/-!
# The stage logarithm on the enlarged field domain

## Main statements

* `BondBounds.isSmall` checks all four forms of the link.
* `Ready.product_le_of_notMem` pays for the product even on bonds
  entirely inside the deleted set.

## Implementation notes

The pointwise bound on the input base has coefficient one. Doubling
that term at every step would cost an exponential in the depth.
Off the support the flow is the move itself. Use its product formula,
since the weighted supremum only sees the one-site thickening.

## References

Core `lem:stage-frame` (a),(d), `lem:chain-link`, `lem:collar-flow` (i), `lem:product`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.StageFrameData

open LocalisedSetting SupportField

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' R R' : ℕ}
  {he : e ≤ S.mT} {he' : e' ≤ S.mT} {𝔖 : LocalisedSetting he R he' R'}
  {n : ℕ} {Y : Finset (Site S.size)} {E : Type} {D : StageFrameData G S E} {p : E}

variable (𝔖 n Y D p) in
/-- The site-independent allowances in Core `lem:stage-frame` (c),(d),
measured in the fine unit. Only the outer move is restricted to the collar. -/
structure BondBounds : Prop where
  base : S.IsSmallForm (bondsIn 𝔖.X) D.τ (D.base p).form
  inner : S.IsSmallForm (bondsIn 𝔖.X) (D.a + D.b) (D.inner p)
  outer : S.IsSmallForm (𝔖.collarBonds n Y) (D.a + D.b) (D.outer p)


/-- The pointwise part of `lem:chain-link` in the stage recursion. -/
theorem BondBounds.isSmall (h : BondBounds 𝔖 n Y D p) (ht : D.τ ≤ 1 / 2048)
    (hs : D.a + D.b ≤ 1 / 2048) : 𝔖.IsSmallLinkArgument n Y (D.argument p) where
  form_le := h.base.mono Subset.rfl ht
  fluctuation_le := .zero (by norm_num)
  inner_le := h.inner.mono Subset.rfl hs
  outer_le := h.outer.mono Subset.rfl hs

variable {b : Fin 4 × Site S.size} {M₁ : ℕ}

private theorem BondBounds.cut_le (h : BondBounds 𝔖 n Y D p)
    (hχ : 𝔖.IsBoundaryCutoff M₁ n Y D.maps.cutoff) (hb : b ∈ bondsIn 𝔖.X)
    (hs : 0 ≤ D.a + D.b) :
    S.spacing 0 * ‖scaleForm (fun x ↦ (D.maps.cutoff x : ℂ)) (D.outer p) b.1 b.2‖ ≤
      D.a + D.b := by
  have hx := (mem_bondsIn.1 hb).1
  by_cases hz : D.maps.cutoff b.2 = 0
  · simpa [scaleForm_apply, hz] using hs
  have hc : b ∈ 𝔖.collarBonds n Y := mem_filter.2 ⟨hb,
    Classical.byContradiction fun h ↦ hz (hχ.eq_zero_of_far _ hx h),
    Classical.byContradiction fun h ↦ hz (hχ.eq_zero _ hx h)⟩
  rw [scaleForm_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hχ.mem_Icc _ hx).1]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hχ.mem_Icc _ hx).2)
    (S.spacing_pos 0).le).trans (h.outer b hc)

variable [NeZero R] [NeZero R'] [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {ν : FlowNumbers} {U : GField G S.size}
  [NormedAddCommGroup E] [NormedSpace ℂ E] {Q Qℝ : Set E}
  {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {c : E → Config N S.size}

/-- Off the support the first move in `lem:collar-flow` is exactly the
three-factor logarithm of `lem:chain-link`, with zero fluctuation. -/
private theorem Ready.field_le_of_notMem
    (h : D.Ready 𝔖 hr hG ν U n Y Q Qℝ Cl Cfl cg Cβ c) (hp : p ∈ Q)
    (hχ : 𝔖.IsBoundaryCutoff M₁ n Y D.maps.cutoff) (H : BondBounds 𝔖 n Y D p)
    (hs : D.a + D.b ≤ 1 / 2048) (hb : b ∈ bondsIn 𝔖.X) (ho : b ∉ bondsIn 𝔖.Y) :
    S.spacing 0 * ‖D.field p b.1 b.2‖ ≤ 8 * (D.a + D.b) := by
  obtain ⟨_, _, _, hM, hτ, hv, -⟩ := h.link
  obtain ⟨hl, hf⟩ := hM.eval hτ hv ((h.inputs.isChainLinkFamily le_rfl).isLinkArgument p hp)
  have he : D.field p b.1 b.2 = (D.argument p).productField D.maps.cutoff b.1 b.2 :=
    (hf.form_eq b hb (fun h ↦ (ho h).elim)).trans (hl.move_eq b hb)
  rw [he]
  have ha := hs.trans (show (1 : ℝ) / 2048 ≤ 1 / 256 by norm_num)
  have hi := mul_norm_movedForm_le le_rfl (H.cut_le hχ hb h.size_nonneg) (H.inner b hb) ha ha
  have hz := Scales.IsSmallForm.zero (S := S) (N := N) (le_refl (0 : ℝ)) b hb
  exact (mul_norm_movedForm_le le_rfl hi hz (by linarith only [hs]) (by norm_num)).trans
    (by linarith)

/-- The base for the next link at a bond outside the parent support,
including the deep interior of the hole in `lem:stage-frame` (a).
The quadratic remainder costs at most another copy of the new move. -/
theorem Ready.product_le_of_notMem
    (h : D.Ready 𝔖 hr hG ν U n Y Q Qℝ Cl Cfl cg Cβ c) (hp : p ∈ Q)
    (hχ : 𝔖.IsBoundaryCutoff M₁ n Y D.maps.cutoff) (H : BondBounds 𝔖 n Y D p)
    (ht : D.τ ≤ 1 / 2048) (hs : D.a + D.b ≤ 1 / 2048)
    (hb : b ∈ bondsIn 𝔖.X) (ho : b ∉ bondsIn 𝔖.Y) :
    S.spacing 0 * ‖movedForm (S.spacing 0) (D.field p) (D.base p).form b.1 b.2‖ ≤
      D.τ + 16 * (D.a + D.b) := by
  have hy := h.field_le_of_notMem hp hχ H hs hb ho
  have hB := H.base b hb
  have h₀ := S.spacing_pos 0
  have he := norm_movedForm_sub_sub_le h₀ (D.field p) (D.base p).form
    (hy.trans (by linarith only [hs])) (hB.trans (by linarith only [ht]))
  rw [mul_assoc 64] at he
  have hle := he.trans (mul_le_of_le_one_left (norm_nonneg _)
    (by linarith only [hB, ht]))
  have hn := norm_add₃_le
    (a := movedForm (S.spacing 0) (D.field p) (D.base p).form b.1 b.2 -
      (D.base p).form b.1 b.2 - D.field p b.1 b.2)
    (b := D.field p b.1 b.2) (c := (D.base p).form b.1 b.2)
  rw [sub_add_cancel, sub_add_cancel] at hn
  have hmul := mul_le_mul_of_nonneg_left
    (hn.trans (add_le_add_left (add_le_add_left hle _) _)) h₀.le
  linarith only [hmul, hy, hB]

/-- The charge for the one-site collar in `lem:stage-frame` (d) also
covers the pointwise logarithm on the rest of the enlarged domain. -/
theorem le_stageCharge {a s : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ Cl) (hrate : 0 ≤ ν.rate)
    (L : ℕ) (h : 192 * (Real.exp (ν.rate * (4 * L)) * stageFlowSize Cl a) ≤ s) :
    16 * a ≤ s := by
  have he := Real.one_le_exp (show 0 ≤ ν.rate * (4 * L) by positivity)
  have hv : a ≤ stageFlowSize Cl a := le_mul_of_one_le_left ha (by linarith)
  exact (mul_le_mul (by norm_num : (16 : ℝ) ≤ 192)
    (hv.trans (le_mul_of_one_le_left (ha.trans hv) he)) ha (by norm_num)).trans h

/-- The fine bond estimate for the child base in `lem:stage-frame` (a).
At starts on the parent support use the first estimate of `eq:base`;
elsewhere use the logarithm of the actual product. -/
theorem Ready.base_le_on_bonds
    (h : D.Ready 𝔖 hr hG ν U n Y Q Qℝ Cl Cfl cg Cβ c) (hp : p ∈ Q)
    (hχ : 𝔖.IsBoundaryCutoff M₁ n Y D.maps.cutoff) (H : BondBounds 𝔖 n Y D p)
    {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1 / 2048)
    (hstep : (1 + s) * D.τ + s ≤ t)
    (hpay : 192 * (Real.exp (ν.rate * (4 * S.L)) * stageFlowSize Cl (D.a + D.b)) ≤ s)
    {X : Finset (Site S.size)} (hX : X ⊆ 𝔖.X) {A : Form1 N S.size}
    (hin : ∀ x ∈ 𝔖.Y, unitNorm U.toConfig A (𝔖.D.spacingAt x) x ≤ t)
    (hout : ∀ b ∈ bondsIn X, b.2 ∉ 𝔖.Y →
      A b.1 b.2 = movedForm (S.spacing 0) (D.field p) (D.base p).form b.1 b.2) :
    S.IsSmallForm (bondsIn X) t A := by
  intro b hb
  by_cases hy : b.2 ∈ 𝔖.Y
  · exact (mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _))
      (norm_nonneg _)).trans ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos b.2).le _).trans
        (hin b.2 hy))
  have hv := le_stageCharge h.size_nonneg h.link_nonneg h.rate S.L hpay
  have he := (add_le_add
    (le_mul_of_one_le_left h.base_nonneg (le_add_of_nonneg_right hs)) hv).trans hstep
  rw [hout b hb hy]
  exact (h.product_le_of_notMem hp hχ H
    (by linarith only [he, h.size_nonneg, ht]) (by linarith only [he, h.base_nonneg, ht])
    (bondsIn_mono hX hb) (fun hx ↦ hy (mem_bondsIn.1 hx).1)).trans he

end CoreLean.WilsonLoop.StageFrameData

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks IsSmallOld StageFrameData

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {m : ℕ} {x : Site C.size}
  {E : Type} {D T : StageFrameData G C.toScales E} {p : E}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "Mc" => C.L ^ 𝔫.toBoundaryParams.eMc
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable (h𝒳 hX hL 𝔫 m D p) in
/-- What must be retained through the deleted region of `lem:stage-frame`.
The gauge is tested on all deleted sites of the enlarged domain, including
sites not tested by `StageHoleFrame.near`. -/
structure StageBondBounds (s : ℝ) : Prop extends BondBounds (Rₘ m) n (Yₘ m) D p where
  gauge : ∀ y ∈ (Rₘ m).X, y ∈ hole →
    ∃ v g : GLN, D.gauge (Rₘ m) p y = v * g ∧ ‖(v : Mat) - 1‖ ≤ s ∧ g ∈ G.carrier

/-- The inner cutoff of `lem:stage-frame` (c) cannot see another component
from the enlargement, and its support lies inside the unpunctured domain. -/
theorem mem_stageFrameDomain_of_near_hole (hm : m ≤ P.depth + 1) (hR : P.depth + 2 ≤ C.R n)
    (hx : x ∈ (Rₘ m).X) (hw : x ∈ siteNbhd hole (8 * Mc * C.L ^ ord)) :
    x ∈ Yₘ m := by
  have hx' := stageFrameDomain_subset (enlargeSites_stageFrameDomain_subset hm hx)
  have hw' := h𝒳.siteNbhd_chainNbhd_subset_chainNbhd hL 𝔫.eMc_add_two_le
    (siteNbhd_mono Subset.rfl (by rw [mul_assoc]; gcongr <;> first | exact le_rfl | norm_num) hw)
  have hi := (h𝒳 X hX).oldNbhd_subset_componentInterior_two le_rfl
    (h𝒳 X hX).oldOrder_lt (by decide : 3 ≤ 8)
    ((h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by decide) hx').1 hw')
  have hM : 0 < C.M := pow_pos C.L_pos _
  have hRpos : 0 < C.R n := pow_pos C.L_pos _
  have hLpos := C.L_pos
  exact (distGE_stageFrameDomain (P := P.toOperationParams) (m := m)
    ((Nat.sub_le ..).trans hR)).symm.mem_of_dinf_le (by positivity) hi (by simp)

variable [NeZero N] {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {f : Form1 N C.size}
  {V : Config N C.size} {a b : ℝ}

/-- Pointwise part of the change of frame in `lem:stage-frame` (c).
Unlike the bound for first differences this uses only the initial site. -/
theorem mul_norm_stageOuterForm_le (ha : C.spacing 0 ≤ a) (hf : unitNorm V f a x ≤ b)
    (hk : ∃ v g : GLN, k x = v * g ∧ ‖(v : Mat) - 1‖ ≤ 1 / 4 ∧ g ∈ G.carrier)
    (μ : Fin 4) : C.spacing 0 * ‖stageOuterForm k f μ x‖ ≤ 2 * b := by
  obtain ⟨v, g, he, hv, hg⟩ := hk
  have hh := (mul_norm_le_unitNorm ((C.spacing_pos 0).le.trans ha) μ).trans hf
  unfold stageOuterForm AdF1
  rw [Pi.inv_apply, he]
  refine (mul_le_mul ha (norm_Ad_mul_le_two hv hg _).2 (norm_nonneg _)
    ((C.spacing_pos 0).le.trans ha)).trans ?_
  linarith only [hh]

end CoreLean.WilsonLoop.Label.AreSmallOld
