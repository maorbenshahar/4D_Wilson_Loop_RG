module

public import CoreLean.RelativeAverageReduce
public import CoreLean.WilsonLoop.Core.ChainFarAverage
public import CoreLean.WilsonLoop.Core.ChainLink

/-!
# Differences of the outer data — Core `lem:chain-far`

## Main statements

* `HasOuterAverageChart.norm_sub_le` estimates the average after removing the two gauges.
* `HasOuterAverageChart.norm_bondRows_sub_le` estimates the logarithmic rows of the
  actual link data.

## Implementation notes

The number `t` can be any common upper bound on the changes over the two blocks.
The plain move is zero. The initial link has equal fields and identity gauges.

## References

Core `def:chain-pair`(iii)–(v), `def:plain-chain`, `lem:chain-far`, `lem:gauged-covariance`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open AverageHolo

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
  {D : DomainSeq S e he R} {n : ℕ} {hn : n ≤ S.k} {b : Fin 4 × Site (S.cellNum n)}
  {Y : Finset (Site S.size)} {U : GField G S.size} {r t : ℝ}
  {A P H : Form1 N S.size}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

private theorem InBlockDisc.line (hG : G.LieInput) (hA : D.InBlockDisc G Y r A)
    (hP : D.InBlockDisc G Y (r / 2) P)
    (hd : ∀ c ∈ bondsIn Y, D.spacingAt c.2 * ‖(A - P) c.1 c.2‖ ≤ t)
    {z : ℂ} (hz : ‖z‖ * t ≤ r / 2) :
    D.InBlockDisc G Y r (P + z • (A - P)) := by
  intro c hc
  obtain ⟨hp, hp'⟩ := hP c hc
  have hx := (D.spacingAt_pos c.2).le
  refine ⟨(G.lieCSubmodule hG).add_mem hp ((G.lieCSubmodule hG).smul_mem z
    ((G.lieCSubmodule hG).sub_mem (hA c hc).1 hp)), ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hx).trans ?_
  rw [mul_add, Pi.smul_apply, Pi.smul_apply, norm_smul, mul_left_comm]
  exact (add_le_add hp' ((mul_le_mul_of_nonneg_left (hd c hc) (norm_nonneg z)).trans hz)).trans
    (by linarith)

private theorem zero_mem_blockDisc (hG : G.LieInput) (hr : 0 ≤ r) :
    D.InBlockDisc G Y r 0 := fun _ _ ↦
  ⟨(G.lieCSubmodule hG).zero_mem, by simpa using hr⟩

variable [NeZero N] [NeZero R]

omit [NeZero N] in
/-- Cauchy's estimate for the two fields of the outer bond in `lem:chain-far`.
No size condition is imposed on their difference outside `Y`. -/
theorem HasOuterAverageChart.norm_sub_le (hG : G.LieInput) (hr : 0 < r)
    (h : HasOuterAverageChart G S.L r) (hm : 2 ≤ S.mT) (hY : D.OuterPatch hn b Y U r)
    (hA : D.InBlockDisc G Y r A) (hP : D.InBlockDisc G Y (r / 2) P)
    (hH : D.InBlockDisc G Y r H) (ht : 0 ≤ t)
    (hd : ∀ c ∈ bondsIn Y, D.spacingAt c.2 * ‖(A - P) c.1 c.2‖ ≤ t)
    (hdH : ∀ c ∈ bondsIn Y, D.spacingAt c.2 * ‖H c.1 c.2‖ ≤ t) :
    ‖(D.outerAverage hn b U.toConfig A H : Mat) - (D.outerAverage hn b U.toConfig P 0 : Mat)‖ ≤
      8 * (3 / r) * t := by
  let f := fun q : Form1 N S.size × Form1 N S.size ↦
    (D.outerAverage hn b U.toConfig q.1 q.2 : Mat)
  let l := fun z : ℂ ↦ (P + z • (A - P), z • H)
  have h₀ : D.InBlockDisc G Y (r / 2) 0 := zero_mem_blockDisc hG (half_pos hr).le
  have h₁ : r / 2 ≤ r := half_le_self hr.le
  have hC : 3 / r * r = 3 := div_mul_cancel₀ _ hr.ne'
  have hf : ‖f (l 1) - f (l 0)‖ ≤ 8 * (3 / r) * t := by
    refine norm_sub_le_on_gauge_line (f := f ∘ l) ht (by positivity) hr ?_ ?_ fun z hz ↦ ?_
    · simpa [f, l, hC] using (h rfl hm hY (hP.mono h₁) (h₀.mono h₁)).2.1
    · simpa [f, l, hC] using (h rfl hm hY hA hH).2.1
    have hH' : D.InBlockDisc G Y r (z • H) := by
      simpa using hH.line hG h₀ (by simpa using hdH) hz
    have ha := h rfl hm hY (hA.line hG hP hd hz) hH'
    have hl : AnalyticAt ℂ l z :=
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const)).prod
        (analyticAt_id.smul analyticAt_const)
    exact ⟨ha.2.2.comp_of_eq hl rfl, ha.2.1.trans_eq hC.symm⟩
  simpa [l, f] using hf

omit [NeZero R] in
private theorem norm_outer_gauge_sub {M B u v p q : GLN} {C : ℝ}
    (hB : ‖(B : Mat)‖ ≤ 3) (hu : ‖(u : Mat) - 1‖ ≤ 1 / 4) (hv : ‖(v : Mat) - 1‖ ≤ 1 / 4)
    (hp : ‖(p : Mat) - 1‖ ≤ 1 / 4) (ht : 0 ≤ t)
    (hx : ‖((u * p⁻¹ : GLN) : Mat) - 1‖ ≤ t) (hy : ‖((v * q⁻¹ : GLN) : Mat) - 1‖ ≤ t)
    (hM : ‖(M : Mat) - B‖ ≤ C * t) :
    ‖((u * M * v⁻¹ : GLN) : Mat) - ((p * B * q⁻¹ : GLN) : Mat)‖ ≤ (24 + 4 * C) * t := by
  have h₂ {a : GLN} (ha : ‖(a : Mat) - 1‖ ≤ 1 / 4) : ‖(a : Mat)‖ ≤ 2 :=
    (norm_le_one_add_of_norm_sub_one_le norm_one.le ha).trans (by norm_num)
  have hi := norm_inv_le_two (hv.trans (by norm_num))
  let W := p * B * v⁻¹
  have hw : ‖(W : Mat)‖ ≤ 12 := by
    unfold W
    rw [Units.val_mul, Units.val_mul]
    exact (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul (h₂ hp) hB (norm_nonneg _) zero_le_two)) hi (norm_nonneg _) (by norm_num)).trans
        (by norm_num))
  have e₁ : u * p⁻¹ * W = u * B * v⁻¹ := by unfold W; group
  have e₂ : W * (v * q⁻¹) = p * B * q⁻¹ := by unfold W; group
  have he : ((u * M * v⁻¹ : GLN) : Mat) - ((p * B * q⁻¹ : GLN) : Mat) =
      (((u * p⁻¹ : GLN) : Mat) - 1) * W + (u : Mat) * ((M : Mat) - B) * (v⁻¹ : GLN) -
        (W : Mat) * (((v * q⁻¹ : GLN) : Mat) - 1) := by
    rw [sub_mul, one_mul, mul_sub (W : Mat), mul_one, ← Units.val_mul, ← Units.val_mul, e₁, e₂]
    simp only [Units.val_mul]
    noncomm_ring
  have h₃ : ‖(u : Mat) * ((M : Mat) - B) * (v⁻¹ : GLN)‖ ≤ 2 * (C * t) * 2 :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul (h₂ hu) hM (norm_nonneg _) zero_le_two)) hi (norm_nonneg _)
        (mul_nonneg zero_le_two ((norm_nonneg _).trans hM)))
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul hx hw (norm_nonneg _) ht)) h₃))
    ((norm_mul_le _ _).trans (mul_le_mul hw hy (norm_nonneg _) (by norm_num)))).trans_eq ?_)
  ring

/-- Reinsert the endpoint gauges in the data of `def:chain-pair`. -/
private theorem outer_linkData_eq {w : Site S.size → GLN} {V : ComplexData N S}
    (hb : b ∉ D.layerBonds n hn) (hY : D.OuterPatch hn b Y U r)
    (hc : ∀ x ∈ S.bondCells hn b,
      D.MoveChartAt H (moveC U.toConfig ((S.spacing 0 : ℂ) • A)) x)
    (hw : ∀ x ∈ Y, ‖(w x : Mat) - 1‖ ≤ 1 / 4) :
    D.linkData V (AdF1 w H) ((moveC U.toConfig ((S.spacing 0 : ℂ) • A)).gauge w) n b.1 b.2 =
      w ((S.cells n hn).centre b.2) * D.outerAverage hn b U.toConfig A H *
        (w ((S.cells n hn).centre (b.2 + unit _ b.1)))⁻¹ := by
  rw [linkData_of_notMem hn hb, outerAverage_eq (w := w) hc]
  · group
  intro x hx z hz X
  have hp := D.mem_blockSites_blockPoint x
  have hz' : z ∈ D.blockSites (D.blockPoint x) := by
    have hh {j : ℕ} (hj : j ≤ S.k) (h : j = (D.blockPoint x).val.1)
        (h' : z ∈ (S.cells j hj).sites ((S.cells j hj).cubeOf x)) :
        z ∈ D.blockSites (D.blockPoint x) := by
      subst j
      rwa [CubeGrid.mem_sites.1 hp] at h'
    exact hh _ (sc_eq_of_mem_blockSites hp) hz
  exact (WalkFamilies.norm_Ad_le' _ _).trans (mul_le_mul_of_nonneg_right
    (Units.norm_mul_norm_inv_le_two norm_one.le _ (hw z (hY.blocks x hx hz'))) (norm_nonneg _))

/-- The constant for the logarithms of the outer data in `lem:chain-far`. Take `r` from
`exists_outerAverageChart`, so this depends only on the group and the scale factor. -/
def outerDataConst (r : ℝ) : ℝ := 12 * (24 + 4 * (8 * (3 / r)))

theorem outerDataConst_pos (hr : 0 < r) : 0 < outerDataConst r := by
  unfold outerDataConst
  positivity

/-- **The differences of the outer data** of `lem:chain-far`. The fields `H` and `A`
are in the common gauge, so the actual move has field `AdF1 w H`. The two logarithms
are taken against the same regular datum. Any bound on the sum in the Core supplies
the three component bounds below. -/
theorem HasOuterAverageChart.norm_bondRows_sub_le (hG : G.LieInput) (hr : 0 < r)
    (h : HasOuterAverageChart G S.L r) (hm : 2 ≤ S.mT) (hY : D.OuterPatch hn b Y U r)
    (hb : b ∉ D.layerBonds n hn) (hA : D.InBlockDisc G Y r A)
    (hP : D.InBlockDisc G Y (r / 2) P) (hH : D.InBlockDisc G Y r H)
    {w v : Site S.size → GLN} (hw : ∀ x ∈ Y, ‖(w x : Mat) - 1‖ ≤ 1 / 4)
    (hv : ∀ x ∈ Y, ‖(v x : Mat) - 1‖ ≤ 1 / 4)
    {V Vp : ComplexData N S} {B Bp V₀ : Config N (S.cellNum n)}
    (hB : B = D.linkData V (AdF1 w H) ((moveC U.toConfig ((S.spacing 0 : ℂ) • A)).gauge w) n)
    (hBp : Bp = D.linkData Vp 0 ((moveC U.toConfig ((S.spacing 0 : ℂ) • P)).gauge v) n)
    (hV : ‖((V₀ b.1 b.2)⁻¹ : GLN).val‖ ≤ 1)
    (h₁ : ‖((B b.1 b.2 * (V₀ b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 2)
    (h₂ : ‖((Bp b.1 b.2 * (V₀ b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 2)
    (ht : 0 ≤ t)
    (hd : ∀ c ∈ bondsIn Y, D.spacingAt c.2 * ‖(A - P) c.1 c.2‖ ≤ t)
    (hdH : ∀ c ∈ bondsIn Y, D.spacingAt c.2 * ‖H c.1 c.2‖ ≤ t)
    (hwv : ∀ x ∈ Y, ‖((w x * (v x)⁻¹ : GLN) : Mat) - 1‖ ≤ t) :
    ‖bondRows B V₀ b - bondRows Bp V₀ b‖ ≤ outerDataConst r * t := by
  have hM := h.norm_sub_le hG hr hm hY hA hP hH ht hd hdH
  have hL := hY.subset (S.centre_mem_bondCells_left hn b)
  have hR := hY.subset (S.centre_mem_bondCells_right hn b)
  have hp := h rfl hm hY (hP.mono (half_le_self hr.le)) (zero_mem_blockDisc hG hr.le)
  have e := outer_linkData_eq (V := Vp) hb hY hp.1 hv
  have hz : AdF1 v (0 : Form1 N S.size) = 0 := by
    funext μ x
    simp [AdF1, Ad]
  rw [hz, ← hBp] at e
  have he := outer_linkData_eq (V := V) hb hY (h rfl hm hY hA hH).1 hw
  rw [← hB] at he
  have hg := norm_outer_gauge_sub hp.2.1 (hw _ hL) (hw _ hR) (hv _ hL) ht
    (hwv _ hL) (hwv _ hR) hM
  rw [← he, ← e] at hg
  simp only [bondRows, WilsonLoop.layerRows, ← smul_sub, norm_smul, norm_neg,
    Complex.norm_I, one_mul]
  rw [outerDataConst, mul_assoc 12]
  refine (RelativeAverage.LogM_lip h₁ h₂).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Units.val_mul, Units.val_mul, ← sub_mul]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hV).trans hg)

end CoreLean.WilsonLoop.DomainSeq
