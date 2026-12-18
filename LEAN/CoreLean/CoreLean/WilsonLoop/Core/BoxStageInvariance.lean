import CoreLean.WilsonLoop.Core.OperationLocality
import CoreLean.WilsonLoop.Core.StageInvariance

/-!
# The factor of the box is invariant under the groups of the stages

`lem:stage-invariance`(iii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) asserts that
the factor `χ_{n,Λ} χ' χ_{h,1/2}` of the box of a small and old component `X` is invariant under
the groups `𝒢_j`, `h ≤ j < n`, of the stages.  This file proves it for `χ' χ_{h,1/2}`, for every
`j < n`, by locality: the transformation `ũ` of `u ∈ 𝒢_j` fixes the data on every bond which the
factor reads (`Label.IsSmallOld.boxReadBonds`, `Core/OperationLocality.lean`).

* **The bonds of `𝐁₀`** are bonds of the layers of the last sequence `{Ω''_i}`.  A bond of the layer
  `i ≤ j` has no end in `Ω''_{i+1} ⊃ Ω''_{j+1}`, which contains the support of `ũ`
  (`Label.IsSmallOld.stageBlockGauge_centre_eq_one_of_mem_layerBonds`).
* **The bonds of `T^r_0`** of a scale `i < n` lie within `Z''_{i+1}`
  (`Label.IsSmallOld.boxTree_subset_bondsWithin_reducedRegion`), and those of a scale `i ≤ j` lie
  within `Z''_{j+1} ⊂ X`, which does not meet `Ω''_{j+1}`: `ũ` is `id` there
  (`Label.IsSmallOld.stageBlockGauge_eq_one_of_mem_reducedRegion`).
* **The bonds of the scales `≤ h` within `W_h^{∼2}`** lie within `W_h^{∼3} = Z''_{h+1} ⊂ Z''_{j+1}`
  (`Label.IsSmallOld.stageBlockGauge_eq_one_of_mem_oldNbhd`).
* **The bonds of the scales `> j`**, the field `V_n` among them, are not moved: `ũ` is `id` at the
  centres of the cells of `T^{(i)}`, `i > j`.

So the gauge of `def:box-fluctuation`(iv) is not changed (it reads the data on `T^r_0` only), and
neither are `χ'` and `χ_{h,1/2}`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.boxTree_subset_bondsWithin_reducedRegion`: the bonds of
  `T^r_0` of a scale `i < n` lie within `Z''_{i+1}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageBlockGauge_eq_one_of_mem_reducedRegion`,
  `.stageBlockGauge_eq_one_of_mem_oldNbhd`: `ũ` is `id` on `Z''_{j+1}` and on `W_h^{∼3}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.eqOn_stageGaugeTransform_boxReadBonds`: `𝒢_j` fixes the
  data on the bonds read by `χ' χ_{h,1/2}`, for every `j < n`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.boxFluctuationFactor_stageGaugeTransform`:
  `χ' χ_{h,1/2}` is invariant under `𝒢_j`, as a function of `V^{(N)}`.

## Implementation notes

* **No case distinction at `n₀`.**  For `n₀ < j < n` the set `𝖯'_j` meets `X \ Ω_j` (deviation
  ledger, tentative `source` entry on `lem:stage-invariance`), and `ũ` moves data in the box `Λ_X`.
  It moves none which the factor reads: the argument above holds for every `j < n` alike.
* **No uniqueness of the gauge of the tree.**  The invariance needs neither that `Λ_X` does not wrap
  around the torus nor the hypotheses of `thm:minimiser` on the sequence localised to `Y_h`: the
  data on `T^r_0` are fixed, so the gauge of (iv), unique or not, is the same transformation, and
  the minimiser `U_{h,1/2}` is a function of data which do not change.
* **The Core's argument** for (iii) ("formed from the plaquettes of the configurations and from the
  regularity of the data, which are invariant by (i)") speaks of the configurations of the cascade.
  For `χ' χ_{h,1/2}` the argument here is simpler and different: the factor reads nothing that
  `𝒢_j` moves.

## References

* Core, `lem:stage-invariance`(iii), `def:box-fluctuation`(i)–(v) and the remark after it,
  `def:reduced-regions`, `lem:reduced-regions`(iii), `def:successive-sequences`,
  `lem:preparatory-geometry`(iii), (iv).
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The bonds of `T^r_0` below the scale `n` -/

/-- **`P_{n-i} = Z''_{i+1}`** for `h ≤ i < n` (Core, `def:box-fluctuation`): the shell of the scale
`i` lies in `Z''_{i+1}`. -/
theorem boxShell_sub_eq_reducedRegion {P : OperationParams} (X : Finset (C.pi n ℓ.ord_le).Idx)
    {i : ℕ} (hhi : P.oldOrder n ≤ i) (hin : i < n) :
    ℓ.boxShell P X (n - i) = ℓ.reducedRegion P X (i + 1) := by
  rw [boxShell_of_pos_of_le ℓ X (by omega) (by unfold OperationParams.oldOrder at hhi; omega)]
  congr 1
  omega

namespace IsSmallOld

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
include hX

/-- **The bonds of `T^r_0` of a scale `i < n` lie within `Z''_{i+1}`** (Core,
`def:box-fluctuation`(iii) and the remark after it): for `q = n - i ≥ 1`, the bonds of the tree of
`(P_q, P_{q+1})` join points of `P_q = Z''_{i+1}`, and the bond `e_{q+1}`, which has an end in
`P_{q+1} = Z''_i`, has its other end in `P_q`, by the margin `27 M a_i` between `Z''_i` and the
complement of `Z''_{i+1}` (`lem:reduced-regions`(iii)). -/
theorem boxTree_subset_bondsWithin_reducedRegion (hL : 28 ≤ C.L) (R : SignedPerm (Fin 4)) {i : ℕ}
    (hi : i ≤ C.k) (hin : i < n) :
    ℓ.boxTree P X R i hi ⊆ C.bondsWithin i hi (ℓ.reducedRegion P X (i + 1)) := by
  intro b hb
  by_cases hih : P.oldOrder n ≤ i ∧ i ≤ n
  swap
  · simp [boxTree_eq_empty_of_not hih] at hb
  set h := (LatticeSymm.ofSignedPerm R : LatticeSymm (C.cellNum i))
  rcases (mem_boxTree hih.1 hih.2).1 hb with hT | ⟨rfl, -⟩ | ⟨hhi, hR⟩
  · have key : ∀ y ∈ bondEnds b, (C.cells i hi).centre y ∈ ℓ.reducedRegion P X (i + 1) := by
      intro y hy
      have hy' : h.site y ∈ bondEnds (h.imageBond b) := by
        rw [h.bondEnds_imageBond]
        exact Sym2.mem_map.2 ⟨y, hy, rfl⟩
      have hP : h.site y ∈ ℓ.boxPointsImage P X R i hi (n - i) := by
        rcases Sym2.mem_iff.1 hy' with e | e <;> rw [e]
        · exact (mem_sdiff.1 (fst_mem_of_mem_shellTree hT)).1
        · exact (mem_sdiff.1 (add_unit_mem_of_mem_shellTree hT)).1
      rw [← boxShell_sub_eq_reducedRegion X hih.1 hin]
      exact mem_boxPoints.1 (h.site_mem_image_site.1 hP)
    exact Scales.mem_bondsWithin.2 ⟨key _ (Sym2.mem_mk_left _ _), key _ (Sym2.mem_mk_right _ _)⟩
  · exact absurd hin (lt_irrefl _)
  · obtain ⟨y', hy', hyQ⟩ := exists_mem_bondEnds_of_mem_axialRoot hR
    obtain ⟨y, hy, hyP⟩ := h.exists_mem_bondEnds_of_mem_image hy' hyQ
    have hshell : ℓ.boxShell P X (n - i + 1) = ℓ.reducedRegion P X i := by
      have := boxShell_sub_eq_reducedRegion (ℓ := ℓ) (P := P) X (i := i - 1) (by omega) (by omega)
      rwa [show n - (i - 1) = n - i + 1 by omega, Nat.sub_add_cancel (by omega : 1 ≤ i)] at this
    have hM : 0 < C.M := pow_pos C.L_pos C.eM
    refine Scales.bondsMeeting_subset_bondsWithin hi (hX.reducedRegion_subset_succ hhi.le)
      (hX.distGE_reducedRegion_succ hL hhi hin)
      (Nat.le_add_right_of_le (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) hM)))
      (Scales.mem_bondsMeeting_of_mem_bondEnds hy ?_)
    rw [← hshell]
    exact mem_boxPoints.1 hyP

end IsSmallOld

/-! ### Where `ũ` is `id` -/

namespace IsSmallOld

variable {G : GaugeGroup N} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X)
include hX

/-- **`ũ` is `id` on `Z''_{j+1}`** (Core, `lem:stage-invariance`, `lem:preparatory-geometry`(iii)):
`Z''_{j+1} ⊂ X` does not meet `Ω''_{j+1}`, off which `ũ` is `id`
(`stageBlockGauge_eq_one_of_notMem`); for `j < h`, `ũ = id`. -/
theorem stageBlockGauge_eq_one_of_mem_reducedRegion {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier) {x : Site C.size}
    (hx : x ∈ ℓ.reducedRegion P.toOperationParams X (j + 1)) :
    ℓ.stageBlockGauge P.toOperationParams X j hj u x = 1 := by
  rcases lt_or_ge j (P.oldOrder n) with hjh | hjh
  · exact stageBlockGauge_eq_one_of_lt_oldOrder hjh u x
  refine stageBlockGauge_eq_one_of_notMem hX u fun h ↦ ?_
  rw [reducedΩ_of_oldOrder_lt (by omega)] at h
  rcases mem_union.1 h with h | h
  · exact (mem_sdiff.1 h).2 (hX.reducedRegion_subset_unionSites _ hx)
  · exact (mem_sdiff.1 h).2 hx

/-- **`ũ` is `id` on `W_h^{∼3}`**, for every `j < n` (Core, `lem:stage-invariance`,
`def:box-fluctuation`(v)): `W_h^{∼3} = Z''_{h+1} ⊂ Z''_{j+1}` for `h ≤ j`
(`stageBlockGauge_eq_one_of_mem_reducedRegion`). -/
theorem stageBlockGauge_eq_one_of_mem_oldNbhd {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier) {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3) :
    ℓ.stageBlockGauge P.toOperationParams X j hj u x = 1 := by
  rcases lt_or_ge j (P.oldOrder n) with hjh | hjh
  · exact stageBlockGauge_eq_one_of_lt_oldOrder hjh u x
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  refine hX.stageBlockGauge_eq_one_of_mem_reducedRegion u
    (hX.reducedRegion_mono (Nat.le_succ _) (by omega : P.oldOrder n + 1 ≤ j + 1) ?_)
  rwa [reducedRegion_of_le_baseOrder (by omega) (by omega) (by omega), Nat.succ_sub_one]

/-! ### The factor of the box -/

/-- **`𝒢_j` fixes the data on the bonds `B_Λ` read by the factor `χ' χ_{h,1/2}` of the box**, for
every `j < n` (Core, `lem:stage-invariance`(iii)): `ũ` is `id` at both ends of the bonds of `B_Λ`
of the scales `i ≤ j`, which are bonds of the layers of the last sequence (`𝐁₀`), bonds within
`Z''_{i+1} ⊂ Z''_{j+1}` (`T^r_0`) or bonds within `W_h^{∼2}`, and at the centres of the cells of the
scales `i > j`. -/
theorem eqOn_stageGaugeTransform_boxReadBonds (hL : 28 ≤ C.L) (R : SignedPerm (Fin 4)) {j : ℕ}
    {hj : j < n} (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier)
    (W : Data G C.toScales) :
    Set.EqOn (ℓ.stageGaugeTransform P.toOperationParams X j hj u W).toBond W.toBond
      (hX.boxReadBonds hL R) := by
  refine Data.eqOn_gauge_of_forall W fun b hb hi ↦ ?_
  rcases lt_or_ge j b.1 with hji | hij
  · exact ⟨stageBlockGauge_centre_of_lt u hji hi _, stageBlockGauge_centre_of_lt u hji hi _⟩
  rcases hb with ((hb | ⟨_, hb⟩) | hb) | ⟨_, hb⟩
  · exact absurd (show b.1 = n from hb) (by omega)
  · have hjl : j < P.oldOrder n + P.depth := by
      have := hX.isActive.depth_lt
      unfold OperationParams.oldOrder
      omega
    exact hX.stageBlockGauge_centre_eq_one_of_mem_layerBonds hL hjl u hi hij
      ((hX.mem_boxBonds hL).1 hb).1
  · obtain ⟨_, -, h₁, h₂⟩ := Scales.mem_bondsUpTo.1 hb
    exact ⟨hX.stageBlockGauge_eq_one_of_mem_oldNbhd u (oldNbhd_mono (by norm_num) h₁),
      hX.stageBlockGauge_eq_one_of_mem_oldNbhd u (oldNbhd_mono (by norm_num) h₂)⟩
  · have hhi : P.oldOrder n ≤ b.1 := by
      by_contra h'
      simp [boxTree_eq_empty_of_not fun h'' ↦ h' h''.1] at hb
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1
      (hX.boxTree_subset_bondsWithin_reducedRegion hL R hi (by omega) hb)
    have hsub := hX.reducedRegion_mono (Nat.le_succ_of_le hhi) (Nat.succ_le_succ hij)
    exact ⟨hX.stageBlockGauge_eq_one_of_mem_reducedRegion u (hsub h₁),
      hX.stageBlockGauge_eq_one_of_mem_reducedRegion u (hsub h₂)⟩

variable [CompactSpace G.carrier]

/-- **`χ' χ_{h,1/2}` is invariant under `𝒢_j`, as a function of `V^{(N)}`**, for every `j < n`
(Core, `lem:stage-invariance`(iii)): it reads the data on `B_Λ` only
(`dependsOnBonds_boxFluctuationFactor_boxReadBonds`), which `𝒢_j` fixes
(`eqOn_stageGaugeTransform_boxReadBonds`).  No hypothesis that `Λ_X` does not wrap around the torus
and no hypothesis of `thm:minimiser` is needed. -/
theorem boxFluctuationFactor_stageGaugeTransform (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : SignedPerm (Fin 4)) (s : ℝ) {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier) (W : Data G C.toScales) :
    hX.boxFluctuationFactor hL 𝔫 R s (ℓ.stageGaugeTransform P.toOperationParams X j hj u W) =
      hX.boxFluctuationFactor hL 𝔫 R s W :=
  hX.dependsOnBonds_boxFluctuationFactor_boxReadBonds hL 𝔫 R s
    (hX.eqOn_stageGaugeTransform_boxReadBonds hL R u W)

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
