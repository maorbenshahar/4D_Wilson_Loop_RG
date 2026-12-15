import CoreLean.WilsonLoop.Core.AxialMinimiser
import CoreLean.WilsonLoop.Core.MeanChainsRegular
import CoreLean.WilsonLoop.Core.MeanTransport

/-!
# The axial gauge of the mean transports is a closed condition on small fields

The axial gauge of `def:axial-gauge` asks that the transports `M^n(F)_m(x_{n+1}, x_n)` of the
averages of a fine field `F` along the chains of the blocks of the determining set be trivial.
The mean transport of `def:group-mean`(ii) is continuous on the domain of the mean
(`Scales.continuousOn_meanTrans`), and the averages of a field with small plaquettes on a cell lie
in the domain of the averages and of the mean there (Core, `lem:average-domain`(i),
`prop:regular-averages`(ii), the proof of `lem:axial-smallness`).  So on the fields with small
plaquettes the steps of the chains are continuous, and the axial gauge is a closed condition.

## Main statements

* `CoreLean.WilsonLoop.TransportRule.continuousOn_mean_chainStep`: the step `n` of the chain of a
  site is continuous on the fields whose plaquettes on the cell of order `n + 1` of the site are
  those of a regular field with a constant `0 ≤ a ≤ c₂`.
* `CoreLean.WilsonLoop.DomainSeq.isClosed_setOf_isAxialGaugeOn`: for `W ⊇ Ω₁` and `0 ≤ ε ≤ c₂`,
  the pairs `(V, U)` with `U ∈ 𝔘_W(ε)` in the axial gauge of the mean transports form a closed
  set.

## Implementation notes

The averages of a field with the plaquettes `a (a₀/a_{n+1})² = (a/L²) (a₀/a_n)²` on the cell of
order `n + 1` lie in the domain of the mean of the radius `ϱ_m` for `a ≤ c₂`
(`Scales.meanDomain_fieldAverage_of_plaqDev_le`,
`sqrt_mul_le_meanRadiusOf_of_le_regAvgSmallConst`, `Core/MeanChainsRegular.lean`), so that no
smallness beyond the Core's `a ≤ c₂` is asked.

## References

* Core, `def:axial-gauge`, `def:transports`, `def:group-mean`, `lem:average-domain`(i),
  `prop:regular-averages`(ii), `lem:axial-smallness`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ}

/-! ### The steps of the chains of small fields -/

namespace Scales

variable {S : Scales} (hr : G.IsLogRadius r) (hG : G.LieInput)

/-- **The steps of the chains are continuous on small fields** (Core, `def:axial-gauge` with the
mean transports of `def:transports`): the step `n` of the chain of a site `x`, the mean transport
`M^n(F)_m(x_{n+1}, x_n)`, is a continuous function of the fine field `F` on the fields whose
plaquettes with corners in the cell of order `n + 1` of `x` are at most `a (a₀/a_{n+1})²`
(those of a regular field with the constant `a`, `def:regular-fields`(i)), for `0 ≤ a ≤ c₂`.
These are `(a/L²) (a₀/a_n)²`, and there `M^n(F)` lies in the domain of the averages
(`mem_fineAvgDomainOn_of_plaqDev_le_of_cells`), on which its values on the cell are continuous
(`continuousOn_fieldAverage_apply`), and in the domain of the mean of the radius `ϱ_m`
(`Scales.meanDomain_fieldAverage_of_plaqDev_le`), on which the rule is the mean transport, a
continuous function of the values on the block (`Scales.continuousOn_meanTrans`,
`Scales.meanTrans_congr`). -/
theorem _root_.CoreLean.WilsonLoop.TransportRule.continuousOn_mean_chainStep {n : ℕ}
    (hn : n + 1 ≤ S.k) (x : Site S.size) {a : ℝ} (ha : 0 ≤ a)
    (hc : a ≤ regAvgSmallConst G r S.L) :
    ContinuousOn (fun F : GField G S.size ↦ ((TransportRule.mean S hr hG).chainStep hr F n x : GLN))
      {F | ∀ y ν ρ, plaqCorners y ν ρ ⊆ (S.cells (n + 1) hn).sites ((S.cells (n + 1) hn).cubeOf x) →
        (plaqDev F (y, ν, ρ) : ℝ) ≤ a * (S.spacing 0 / S.spacing (n + 1)) ^ 2} := by
  classical
  set X := (S.cells (n + 1) hn).sites ((S.cells (n + 1) hn).cubeOf x)
  set z := (S.cells n (by omega)).cubeOf x
  have hdvd := S.cells_side_dvd_cells (by omega) hn n.le_succ
  have hρm := GaugeGroup.meanRadiusOf_le_inv_1024 r
  -- the block of order one of `z`, and the averages on it
  let InBlock : Fin 4 → Site (S.cellNum n) → Prop := fun μ w ↦
    CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) w =
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z ∧
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) (w + unit _ μ) =
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z
  let Φ : GField G S.size → Config N (S.cellNum n) := fun F μ w ↦
    if InBlock μ w then (fieldAverage S hr n (by omega) F).toConfig μ w else 1
  have hΦ (F : GField G S.size) :
      S.EqOnBlock hn z (fieldAverage S hr n (by omega) F).toConfig (Φ F) :=
    (S.eqOnBlock_iff hn).2 fun μ w hw hw' ↦ by simp only [Φ, InBlock, hw, hw', and_self, ite_true]
  have hcentre (w : Site (S.cellNum n))
      (hw : CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) w =
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) :
      (S.cells n (by omega)).centre w ∈ X := by
    have h := CubeGrid.centre_mem_sites_parent hdvd w
    rwa [hw, CubeGrid.parent_cubeOf hdvd] at h
  -- the domains
  set A := {F : GField G S.size | ∀ y ν ρ, plaqCorners y ν ρ ⊆ X →
    (plaqDev F (y, ν, ρ) : ℝ) ≤ a * (S.spacing 0 / S.spacing (n + 1)) ^ 2}
  -- the plaquettes `a (a₀/a_{n+1})² = (a/L²) (a₀/a_n)²`
  have hL2 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hL0 : (0 : ℝ) < (S.L : ℝ) ^ 2 := by linarith
  have ha' : 0 ≤ a / (S.L : ℝ) ^ 2 := by positivity
  have hc' : a / (S.L : ℝ) ^ 2 ≤ regAvgSmallConst G r S.L := (div_le_self ha hL2).trans hc
  have hsc : a * (S.spacing 0 / S.spacing (n + 1)) ^ 2 =
      a / (S.L : ℝ) ^ 2 * (S.spacing 0 / S.spacing (n + 1 - 1)) ^ 2 := by
    have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.L_pos.ne'
    rw [Nat.add_sub_cancel, ← S.spacing_zero_div_succ_sq_mul n]
    field_simp
  have hAdom : A ⊆ fineAvgDomainOn S hr X (n + 1) hn := fun F hF ↦
    mem_fineAvgDomainOn_of_plaqDev_le_of_cells S hr hn (CubeGrid.isUnion_sites _) ha' hc'
      fun y ν ρ h ↦ (hF y ν ρ h).trans_eq hsc
  have hAmean : ∀ F ∈ A, S.MeanDomain hn (GaugeGroup.meanRadiusOf r)
      (fieldAverage S hr n (by omega) F).toConfig z := fun F hF ↦ by
    refine S.meanDomain_fieldAverage_of_plaqDev_le hr hn (CubeGrid.isUnion_sites _) ha' hc'
      (fun y ν ρ h ↦ (hF y ν ρ h).trans_eq hsc)
      (sqrt_mul_le_meanRadiusOf_of_le_regAvgSmallConst hr.pos.le
        (S.three_le_L.trans' (by norm_num)) hc) (hρm.trans (by norm_num)) n.lt_succ_self ?_
    rw [CubeGrid.parent_cubeOf hdvd]
    exact CubeGrid.centre_mem_sites _
  -- on `A` the step is the mean transport of `Φ F`
  have heq : Set.EqOn (fun F ↦ S.meanTrans (by omega) (Φ F) z)
      (fun F ↦ ((TransportRule.mean S hr hG).chainStep hr F n x : GLN)) A := fun F hF ↦ by
    simp only
    rw [TransportRule.chainStep_of_lt _ _ hn,
      TransportRule.mean_transport_of_meanDomain hr hG hn (hAmean F hF)]
    exact (S.meanTrans_congr hn (hΦ F)).symm
  refine ContinuousOn.congr ?_ heq.symm
  refine (S.continuousOn_meanTrans hn hρm z).comp (s := A) ?_ fun F hF ↦
    (S.meanDomain_congr hn (hΦ F)).1 (hAmean F hF)
  refine continuousOn_pi.2 fun μ ↦ continuousOn_pi.2 fun w ↦ ?_
  by_cases hw : InBlock μ w
  · simp only [Φ, hw, ite_true, GField.toConfig]
    exact continuous_subtype_val.comp_continuousOn
      ((continuousOn_fieldAverage_apply S hr hn (CubeGrid.isUnion_sites _) n.le_succ μ w
        (hcentre w hw.1) (hcentre _ hw.2)).mono hAdom)
  · simp only [Φ, hw, ite_false]
    exact continuousOn_const

end Scales

/-! ### The axial gauge of small fields -/

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (hr : G.IsLogRadius r)
  (D : DomainSeq S e he R) (hG : G.LieInput)

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The plaquettes of a regular field in the cells of the chains are small**: for `W ⊇ Ω₁`,
`U ∈ 𝔘_W(ε)`, `ε ≥ 0`, continued off `W` by any background, and a fine site `x` with
`n < j(x)`, the plaquettes with corners in the cell of order `n + 1` of `x` are at most
`ε (a₀/a_{n+1})²`: the cell lies in `Ω_{n+1} ⊆ Ω₁ ⊆ W`, where `def:regular-fields`(i) bounds
them. -/
theorem plaqDev_extend_le_of_lt_sc {W : Finset (Site S.size)} (hW : D.Ω 1 ⊆ W) {ε : ℝ}
    (hε : 0 ≤ ε) {U : SupportField G W} (hU : U ∈ regularFields D W hG ε) (B : GField G S.size)
    {x : Site S.size} {n : ℕ} (hnx : n < D.toDomSeq.sc x) (hn : n + 1 ≤ S.k) (y : Site S.size)
    (ν ρ : Fin 4)
    (hy : plaqCorners y ν ρ ⊆ (S.cells (n + 1) hn).sites ((S.cells (n + 1) hn).cubeOf x)) :
    (plaqDev (U.extend B) (y, ν, ρ) : ℝ) ≤ ε * (S.spacing 0 / S.spacing (n + 1)) ^ 2 := by
  have hxΩ : x ∈ D.Ω (n + 1) := D.Ω_anti hnx (Finset.mem_sdiff.1 (D.mem_sdiff_sc x)).1
  have hXΩ : (S.cells (n + 1) hn).sites ((S.cells (n + 1) hn).cubeOf x) ⊆ D.Ω (n + 1) :=
    D.isUnion_cells hn x hxΩ
  have hXW := hXΩ.trans ((D.Ω_anti (by omega : 1 ≤ n + 1)).trans hW)
  exact plaqDev_extend_le_of_mem_regularFields D hG hε hU B hn
    (Finset.subset_inter (hy.trans hXW) (hy.trans hXΩ))

/-- **The axial gauge of the mean transports is a closed condition on small regular fields**
(Core, `def:axial-gauge`, `def:transports`, with `lem:average-domain`(i) and
`prop:regular-averages`(ii)): for `W ⊇ Ω₁` and `0 ≤ ε ≤ c₂`, the pairs `(V, U)` with
`U ∈ 𝔘_W(ε)` in the axial gauge of the mean transports (read on the continuation of `U` by the
datum `V₀`, `DomainSeq.IsAxialGaugeOn`) form a closed set.  On `𝔘_W(ε)`, a closed set, every
step of every chain is continuous (`TransportRule.continuousOn_mean_chainStep`,
`plaqDev_extend_le_of_lt_sc`). -/
theorem isClosed_setOf_isAxialGaugeOn {W : Finset (Site S.size)} (hW : D.Ω 1 ⊆ W) {ε : ℝ}
    (hε : 0 ≤ ε) (hc : ε ≤ regAvgSmallConst G r S.L) :
    IsClosed {p : Data G S × SupportField G W | p.2 ∈ regularFields D W hG ε ∧
      D.IsAxialGaugeOn W (TransportRule.mean S hr hG) hr p.1 p.2} := by
  set Z := {p : Data G S × SupportField G W | p.2 ∈ regularFields D W hG ε}
  have hZ : IsClosed Z := (isClosed_regularFields D W hG ε).preimage continuous_snd
  have hext : Continuous fun p : Data G S × SupportField G W ↦ p.2.extend p.1.background :=
    (Data.continuous_background.comp continuous_fst).supportFieldExtend continuous_snd
  have e : {p : Data G S × SupportField G W | p.2 ∈ regularFields D W hG ε ∧
      D.IsAxialGaugeOn W (TransportRule.mean S hr hG) hr p.1 p.2} =
      Z ∩ ⋂ (x : Site S.size) (n : ℕ) (_ : n < D.toDomSeq.sc x),
        {p | ((TransportRule.mean S hr hG).chainStep hr (p.2.extend p.1.background) n x : GLN) ∈
          ({1} : Set GLN)} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_singleton_iff, Z,
      IsAxialGaugeOn, isAxialGauge_iff, OneMemClass.coe_eq_one]
  rw [e]
  refine isClosed_inter_iInter_of_inter hZ fun x ↦ isClosed_inter_iInter_of_inter hZ fun n ↦
    isClosed_inter_iInter_of_inter hZ fun hnx ↦ ?_
  have hn : n + 1 ≤ S.k := D.lt_k_of_lt_sc hnx
  refine ((TransportRule.continuousOn_mean_chainStep hr hG hn x hε hc).comp
    hext.continuousOn fun p hp ↦ ?_).preimage_isClosed_of_isClosed hZ isClosed_singleton
  exact plaqDev_extend_le_of_lt_sc D hG hW hε hp p.1.background hnx hn

end DomainSeq

end WilsonLoop

end CoreLean
