import CoreLean.RetainedNestedDirichlet
import CoreLean.RetainedSupportInner
import CoreLean.WilsonLoop.Core.AveragedPlaquettes
import CoreLean.WilsonLoop.Core.DataActionPureGauge
import CoreLean.WilsonLoop.Core.FreeDataPoincare
import CoreLean.WilsonLoop.Core.FreeDataRegion
import CoreLean.WilsonLoop.Core.MinimalSequenceBridge
import CoreLean.WilsonLoop.Core.MinimalSequenceDepth
import CoreLean.WilsonLoop.Core.StepRegionDistance

/-!
# The Hessian of the free data at a pure gauge

## Main statements

* `CubeSystem.IsFreeDataRegion.bondsIn_siteNbhd_subset_layerBonds` puts all four bonds
  of each relevant plaquette in the last layer.
* `Scales.sum_circG_le_of_eqOn` compares the circulations using only those bonds.
* `DomainSeq.sum_circG_le_dataActionBracket` bounds their sum by the bracket.
* `CubeSystem.IsFreeDataRegion.free_hessian_pure_gauge` gives the lower bound
  `(4 ℓ⁴)⁻¹ ‖δ‖₂²` for `ℓ = 100 M` on any wide domain with the Landau inverses.
* `MinimiserConstants.free_hessian_pure_gauge_inner` applies this to the inner domain
  of the support `Z` with the numbers of `thm:landau-operators` and `thm:minimiser`.

## Implementation notes

The average on the complete torus need only agree with the variation near the box.
An exterior plaquette contributes zero to the energy of the variation and a
nonnegative quantity to that of the average.

## References

Core, `lem:free-hessian` (the pure gauge), `prop:free-data`, `def:minimal-sequence`,
`lem:averaged-plaquettes`, `lem:box-gauges`(iii).
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks RetainedUnit GaugeGroup RelativeAverage

variable {N : ℕ} {G : GaugeGroup N} {n : ℕ}

/-- **The bonds of the plaquettes incident to the box are in layer `n`** (Core
`lem:free-hessian`, `def:minimal-sequence`). The one-step neighbourhood costs `a_n`
of the margin `M a_n`. The depth estimate costs at most `20 M_c a_n`, covered since
`M ≥ L² M_c` and `L ≥ 28` (`def:walk-cubes`). -/
theorem CubeSystem.IsFreeDataRegion.bondsIn_siteNbhd_subset_layerBonds
    {C : CubeSystem} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)}
    (h : C.IsFreeDataRegion n hn Z Λ) (P : CubeTestParams C G)
    (hL : 28 ≤ C.L) (hMc : P.eMc ≤ C.eM₂) (hM₁ : P.M₁ ≤ C.L ^ P.eMc) :
    bondsIn (siteNbhd ((C.cells n hn).pointsIn Λ) 1) ⊆ (P.freeSeq n hn Z).layerBonds n hn := by
  have hsize : 21 * C.L ^ P.eMc ≤ C.M := calc
    _ ≤ C.L ^ 2 * C.L ^ P.eMc := Nat.mul_le_mul_right _ (by nlinarith)
    _ = C.L ^ (P.eMc + 2) := by ring
    _ ≤ C.M := Nat.pow_le_pow_right C.L_pos
      ((Nat.add_le_add_right hMc 2).trans C.eM₂_add_two_le)
  have hdepth : minimalDepth C.toScales P.eMc P.M₁ n + C.L ^ n ≤ C.M * C.L ^ n := by
    have hpos := pow_pos C.L_pos P.eMc
    refine (Nat.add_le_add_right (minimalDepth_le_twenty_mul hM₁ n) _).trans ?_
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hnear : siteNbhd Λ (C.L ^ n) ⊆ (P.freeSeq n hn Z).Ω n :=
    subset_minimalSeq_Ω_of_distGE le_rfl
      ((h.distGE.mono hdepth Subset.rfl Subset.rfl).siteNbhd.symm)
  intro b hb
  obtain ⟨y, hy, hby⟩ := mem_siteNbhd.mp (mem_bondsIn.mp hb).1
  refine ((P.freeSeq n hn Z).mem_layerBonds).mpr ⟨Or.inl (hnear ?_), ?_, ?_⟩
  · refine mem_siteNbhd.mpr ⟨_, CubeGrid.mem_pointsIn.mp hy, ?_⟩
    exact (Scales.dinf_centre_cells hn b.2 y).le.trans
      (mul_le_of_le_one_right (Nat.zero_le _) hby)
  · simp
  · simp

/-- The circulation only reads the four bonds of the plaquette (Core
`lem:averaged-plaquettes`, `lem:free-hessian`). -/
theorem EqOnBondsIn.circG_eq [NeZero n] {E : Type*} [NormedAddCommGroup E]
    {A B : Fin 4 → Site n → E} {X : Finset (Site n)} (h : EqOnBondsIn X A B)
    {x : Site n} {μ ν : Fin 4} (hp : plaqCorners x μ ν ⊆ X) :
    circG A μ ν x = circG B μ ν x := by
  obtain ⟨hx, hμ, hν, hμν⟩ := plaqCorners_subset_iff.mp hp
  have hνμ : x + unit n ν + unit n μ ∈ X := by rwa [add_right_comm]
  rw [circG, circG, h (μ, x) (mem_bondsIn.mpr ⟨hx, hμ⟩),
    h (ν, x) (mem_bondsIn.mpr ⟨hx, hν⟩),
    h (ν, x + unit _ μ) (mem_bondsIn.mpr ⟨hμ, hμν⟩),
    h (μ, x + unit _ ν) (mem_bondsIn.mpr ⟨hν, hνμ⟩)]

namespace Scales

variable {S : Scales} {hn : n ≤ S.k} {Λ : Finset (Site S.size)}
  {E : Type*} [NormedAddCommGroup E]

/-- **Local comparison of the plaquette sums** (Core `lem:free-hessian`). A variation
`B` supported on bonds meeting `Λ` has energy at most that of any field `A` agreeing
with it on the bonds of the one-step neighbourhood. The right hand side uses the
order of summation in `lem:averaged-plaquettes`. -/
theorem sum_circG_le_of_eqOn {B A : Fin 4 × Site (S.cellNum n) → E}
    (hs : ∀ b, B b ≠ 0 → b ∈ S.bondsMeeting n hn Λ)
    (heq : ∀ b ∈ bondsIn (siteNbhd ((S.cells n hn).pointsIn Λ) 1), A b = B b) :
    (∑ p ∈ plaquettesIn (univ : Finset (Site (S.cellNum n))),
      ‖circG (Function.curry B) p.2.1 p.2.2 p.1‖ ^ 2) ≤
      ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then
        ∑ x, ‖bondCurvature A μ ν x‖ ^ 2 else 0 := by
  let X : Finset (Site (S.cellNum n)) := (S.cells n hn).pointsIn Λ
  have hlocal (x : Site (S.cellNum n)) (μ ν : Fin 4) (hlt : μ < ν) :
      ‖circG (Function.curry B) μ ν x‖ ^ 2 ≤ ‖bondCurvature A μ ν x‖ ^ 2 := by
    rw [bondCurvature_eq_circG]
    by_cases h : ∃ y ∈ X, y ∈ plaqCorners x μ ν
    · obtain ⟨y, hy, hp⟩ := h
      have he : EqOnBondsIn (siteNbhd X 1) (Function.curry A) (Function.curry B) := heq
      rw [he.circG_eq (x := x) (μ := μ) (ν := ν) fun z hz ↦ mem_siteNbhd.mpr
        ⟨y, hy, dinf_le_iff.mpr <| Cubes.near_iff.mp <| DomainSeq.touch_of_mem_plaqCornerSites
          (hj := hn) hlt.ne (DomainSeq.centre_mem_plaqCornerSites_of_mem hn hz)
            (DomainSeq.centre_mem_plaqCornerSites_of_mem hn hp)⟩]
    · have hz (b : Fin 4 × Site (S.cellNum n)) (hb : b ∈ bondsIn (plaqCorners x μ ν)) :
          B b = 0 := by
        by_contra hne
        rcases mem_bondsMeeting.mp (hs b hne) with h₁ | h₂
        · exact h ⟨_, CubeGrid.mem_pointsIn.mpr h₁, (mem_bondsIn.mp hb).1⟩
        · exact h ⟨_, CubeGrid.mem_pointsIn.mpr h₂, (mem_bondsIn.mp hb).2⟩
      have he : EqOnBondsIn (plaqCorners x μ ν) (Function.curry B) 0 := hz
      rw [he.circG_eq Subset.rfl]
      simp [circG]
  simp only [plaquettesIn, sum_filter, subset_univ, and_true, Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_le_sum fun μ _ ↦ ?_
  rw [sum_comm]
  refine sum_le_sum fun ν _ ↦ ?_
  split_ifs with h
  · exact sum_le_sum fun x _ ↦ hlocal x μ ν h
  · simp

end Scales

open Lattices SequenceIndex BlockFormDirichlet WalkLocal

variable [NeZero N] {hG : G.LieInput}

/-- **Plaquette lower bound at the identity** (Core `lem:free-hessian`). For a positive
layer of any sequence, it suffices that the bonds of the one-step neighbourhood be
bonds of this layer. Width retains every positive layer in the Dirichlet problem. -/
theorem DomainSeq.sum_circG_le_dataActionBracket
    {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)
    {hn : n ≤ S.k} {Λ : Finset (Site S.size)} (h1 : 1 ≤ n) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hnear : bondsIn (siteNbhd ((S.cells n hn).pointsIn Λ) 1) ⊆ D.layerBonds n hn)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hw : D.toSeqDom.IsWide ΩD)
    (hT : TrivLandau hG D.toSeqDom ΩD) {δ : Fin 4 × Site (S.cellNum n) → LieSpace hG}
    (hs : ∀ b, δ b ≠ 0 → b ∈ S.bondsMeeting n hn Λ) :
    (∑ p ∈ plaquettesIn (univ : Finset (Site (S.cellNum n))),
      ‖circG (Function.curry δ) p.2.1 p.2.2 p.1‖ ^ 2) ≤
        (D.dataActionBracket hG ΩD oneC 0 n δ).re := by
  have hr (c : LBond D.toSeqDom) (hc : c.scale = n) :
      c ∈ retainedLayerBonds D.toSeqDom ΩD :=
    retained_of_scale_pos D.toSeqDom ΩD hRM
      (retained_nested_wide_margin (S := D.toSeqDom) ΩD hw) c (hc.symm ▸ h1)
  obtain ⟨A, hA, henergy⟩ := D.exists_levelAverage_eq_of_trivLandau hG hn hT δ
    (fun c hc ↦ D.layerConstraint_eq_zero hG δ fun h ↦ hc (hr c h))
  refine le_trans ?_ ((Scales.sum_norm_bondCurvature_levelAverage_sq_le_pair2 hG S
    (hn.trans (Nat.le_add_left _ _)) A).trans henergy)
  exact Scales.sum_circG_le_of_eqOn hs fun b hb ↦ hA b (hnear hb) (hr _ rfl)

namespace CubeSystem.IsFreeDataRegion

variable {C : CubeSystem} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)}
  {ΩD : Set (Tor (ellT C.L C.mT))}

/-- **The pure gauge bound of Core `lem:free-hessian`**. The hypotheses on the
Dirichlet operators are the width of the inner domain and the conclusion
`TrivLandau` of `thm:landau-operators` at the trivial pair. The gauge is arbitrary.
The norm is the unweighted sum on the bonds, with `δ` extended by zero. -/
theorem free_hessian_pure_gauge [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (h : C.IsFreeDataRegion n hn Z Λ) (P : CubeTestParams C G)
    (hL : 28 ≤ C.L) (hMc : P.eMc ≤ C.eM₂) (hM₁ : P.M₁ ≤ C.L ^ P.eMc)
    (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc) (h1 : 1 ≤ n)
    (hw : (P.freeSeq n hn Z).toSeqDom.IsWide ΩD)
    (hT : TrivLandau P.hG (P.freeSeq n hn Z).toSeqDom ΩD)
    {u : Site (SequenceAverages.N0 (P.freeSeq n hn Z).toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, u x ∈ G.carrier)
    {δ : Fin 4 × Site (C.cellNum n) → LieSpace P.hG}
    (hs : ∀ b, δ b ≠ 0 → b ∈ C.bondsMeeting n hn Λ)
    (hg : ∀ b ∈ C.entryBonds n hn Λ, δ b = 0) :
    (4 * (100 * (C.M : ℝ)) ^ 4)⁻¹ * ∑ b, ‖δ b‖ ^ 2 ≤
      ((P.freeSeq n hn Z).dataActionBracket P.hG ΩD (oneC.gauge u) 0 n δ).re := by
  let D := P.freeSeq n hn Z
  have hm : 2 ≤ C.mT := by have := C.eM_le_mT; have := C.eM₂_add_two_le; omega
  let w (b : Fin 4 × Site (C.cellNum n)) := LieSpace.adIsometry P.hG
    (hu ((C.levelEmbedding n (hn.trans (Nat.le_add_left _ _)) b.2).cast D.size_eq_N0))
  let δ' (b) := (w b).symm (δ b)
  have hδ (b) : ‖δ' b‖ = ‖δ b‖ := (w b).symm.norm_map _
  have hs' (b) (hb : δ' b ≠ 0) := hs b fun h0 ↦ hb (by simp [δ', h0])
  have hg' (b) (hb : b ∈ C.entryBonds n hn Λ) : δ' b = 0 := by simp [δ', hg b hb]
  have hrot := D.dataActionBracket_gauge_oneC (ΩD := ΩD) P.hG hm hn hu δ'
  have hinv : (fun b ↦ w b (δ' b)) = δ := funext fun b ↦ (w b).apply_symm_apply _
  change D.dataActionBracket P.hG ΩD (oneC.gauge u) 0 n (fun b ↦ w b (δ' b)) = _ at hrot
  rw [hinv] at hrot
  rw [hrot, inv_mul_le_iff₀ (by have : 0 < C.M := pow_pos C.L_pos _; positivity)]
  obtain ⟨x₀, v, hv, hvM, hbox⟩ := h.exists_pointsIn_eq_box_le
  have h₂ : 2 ≤ 100 * C.M := by have : 0 < C.M := pow_pos C.L_pos _; omega
  have hp := C.toScales.entry_poincare_of_pointsIn_eq_box hbox
    (hv 0) (hv 1) (hvM 0) (hvM 1) h₂ hs' hg'
  simp only [hδ, Nat.cast_mul, Nat.cast_ofNat, ← curvatureEnergyOn_univ,
    curvatureEnergyOn_eq_sum_circG] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left
    (D.sum_circG_le_dataActionBracket h1 hRM
      (h.bondsIn_siteNbhd_subset_layerBonds P hL hMc hM₁) hw hT hs') (by positivity))

end CubeSystem.IsFreeDataRegion

open RetainedVariational

/-- At block size `L^m` the inner domain is already a union of cells of the walk grid
(Core `def:support`, `thm:landau-operators`). -/
private theorem gridDirichlet_inner (S : SeqDom) (m R₁ : ℕ) (hm : m ≤ S.mM)
    (W : Set (Tor (ellT S.L S.mT))) :
    let T := retainedBaseReblock S m hm (retained_base_cells hm)
    ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R),
      WalkBridge.GridDirichlet T hM hR (retainedSupportInner S m R₁ W) := by
  intro T hM hR
  have hR' : 12 * T.L ≤ (retainedBaseReblock T T.mM le_rfl (retained_base_cells le_rfl)).R := by
    change 12 * T.L ≤ T.R * T.L ^ (T.mM - T.mM)
    simpa using hR
  refine gridDirichlet_reblock T T.mM le_rfl _ (Or.inr ?_) hM hR'
  have he : ((T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k 0 =
      (S.L : ℝ) ^ m * SequenceAverages.a0 S := by
    simp [T, retainedBaseReblock, sp, SequenceAverages.a0]
  rw [he]
  exact retained_support_inner_grid S m R₁ W

/-- **The pure gauge bound on the inner domain of `Z`** (Core `lem:free-hessian`).
Choose the numbers of `thm:landau-operators` first, then those of `thm:minimiser` as in
its proof, then `M_c` as in `eq:layer-condition`. The collar of the minimal sequence
gives width, and the Landau theorem at block size `M₁` gives the inverses. -/
theorem MinimiserConstants.free_hessian_pure_gauge_inner
    [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {L M₀ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ} (hL : 28 ≤ L)
    (hT : RetainedLandauOperatorsLargeTorusTheorem hG L M₀ R₁ ϱb ā₀ cPair c₄ cRS cDiv)
    {r : ℝ} (hr : G.IsLogRadius r) (K : MinimiserConstants G r L) (hM : M₀ ≤ K.M₁)
    (hR : L * (20 + 5 * R₁) + 6 ≤ K.R₂) (hϱ : ϱb ≤ ((K.R₂ * K.M₁ : ℕ) : ℝ))
    {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {C : CubeSystem} (hCL : C.L = L)
    (heMc : eMc ≤ C.mT) (hM₂ : eMc ≤ C.eM₂) {hn : n ≤ C.k} (h1 : 1 ≤ n)
    {Z Λ : Finset (Site C.size)} (h : C.IsFreeDataRegion n hn Z Λ)
    {u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier)
    {δ : Fin 4 × Site (C.cellNum n) → LieSpace hG}
    (hs : ∀ b, δ b ≠ 0 → b ∈ C.bondsMeeting n hn Λ)
    (hg : ∀ b ∈ C.entryBonds n hn Λ, δ b = 0) :
    let D := (K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z
    let ΩD := retainedSupportInner D.toSeqDom K.eM₁ R₁ (C.toScales.toTorus Z)
    (4 * (100 * (C.M : ℝ)) ^ 4)⁻¹ * ∑ b, ‖δ b‖ ^ 2 ≤
      (D.dataActionBracket hG ΩD (oneC.gauge (fun x ↦ u (x.cast D.size_eq_N0.symm))) 0 n δ).re := by
  subst L
  intro D ΩD
  have hk : K.R₂ * K.M₁ ≤ C.L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ C.L_pos)).trans hMc
  have hM₁ : K.M₁ ≤ C.L ^ eMc := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hk
  have hZ := h.isUnion.of_dvd (C.pi_side_dvd_r hn)
  have hj : eMc + 1 ≤ C.mT + C.k := by omega
  have hfit : C.eM + n ≤ C.mT + C.k := Nat.add_le_add C.eM_le_mT hn
  have hgrid : (C.grid (eMc + 1) hj).IsUnion Z :=
    hZ.of_dvd (Scales.grid_side_dvd hj hfit (by have := C.eM₂_add_two_le; omega))
  have hW := retainedSupportWideCollar_minimalSeq (S := C.toScales) eMc K.eM₁ Z heMc n hn
    le_rfl hj hgrid hMc
  have hw : D.toSeqDom.IsWide ΩD := retained_support_inner_wide D.toSeqDom K.eM₁ R₁ K.R₂
    (by have := K.two_le_eM₁; omega) hR _ hW
  refine h.free_hessian_pure_gauge (K.cubeTestParams hr hG C eMc heMc) hL hM₂ hM₁
    (K.two_mul_L_le_of_mul_le hk) h1 hw ?_ (fun x ↦ hu (x.cast D.size_eq_N0.symm)) hs hg
  have hR₁ : R₁ ≤ K.R₂ := by
    have := Nat.le_mul_of_pos_left (20 + 5 * R₁) C.L_pos
    omega
  have hsep : K.R₂ * K.M₁ ≤ 27 * C.L ^ eMc := hk.trans (by omega)
  have hm := K.eM₁_le_of_mul_le hk
  exact trivial_landau_reblock hG hT D.toSeqDom K.eM₁ hm rfl hM
    ((Nat.mul_le_mul_right _ hR₁).trans hsep) (hϱ.trans (Nat.cast_le.mpr hsep))
    (K.ten_mul_lt_of_mul_le hk heMc) ΩD hw (gridDirichlet_inner D.toSeqDom K.eM₁ R₁ hm _)

end CoreLean.WilsonLoop
