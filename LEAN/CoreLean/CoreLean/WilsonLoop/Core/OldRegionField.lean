module

public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.BoxDensityCovariance
public import CoreLean.WilsonLoop.Core.MinimiserComparison
public import CoreLean.WilsonLoop.Core.OldRegionAction
public import CoreLean.WilsonLoop.Core.OperationLocality
public import CoreLean.WilsonLoop.Core.PlaquetteComparison
public import CoreLean.WilsonLoop.Core.SequenceSiteDistanceLayers
public import CoreLean.WilsonLoop.Core.SmallerSupportExistence
public import CoreLean.WilsonLoop.Core.StageInvariance
public import CoreLean.WilsonLoop.Core.StepWordExpansion

/-!
# The configurations of a term in the old region — `lem:old-region-configuration`

In the old region `W_h` of a small and old component of a label, every critical configuration `U`
of a larger sequence of domains whose averages are those of the data `D_h` near `W_h` is, up to a
gauge transformation, `e^{ia₀𝓗''}U_{h,1/2}`, where `U_{h,1/2}` is the minimal configuration for
`D_h` on `Y_h = W_h^{∼3}` (`Label.boxHalfMinimiser`) and `𝓗''` decays across the layers of `W_h`
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:old-region-configuration`,
`eq:old-region-field`).

The averages of `U` on the layers of the sequence `𝒮` localised to `Y_h` are `e^{iB}D_h` with
`B = 0` near `W_h`.  By `prop:comparison` with the sequence `𝒮` on both sides, `U` is on `Y_h` a
gauge transform of the move of `U_{h,1/2}` for `B`, and the form of the move is of the size
`e^{-δ₂d'/2}‖B‖`, `d'` the weighted distance to the bonds with `B ≠ 0`.  From a site of `W_h` in the
layer `j`, a path to these bonds crosses the layers `j < i < h`, and then the layer of cubes of
`𝗋_{h+1}` between `W_h` and `(W_h^{∼1})ᶜ`.

## Main statements

* `Label.IsSmallOld.sc_boxHalfSeq_of_mem_oldLayer`: the scales of `𝒮` in `W_h` are those of the
  label.
* `Label.IsSmallOld.rowDistGE_boxHalfSeq`: the distance `d'` from `W_h`.
* `Label.IsSmallOld.plaqDev_le_of_mem_oldLayer`: the plaquettes in `W_h` of a field of `𝔘_{Y_h}(α)`.
* `Label.IsSmallOld.weightedAction_eq_of_restrict_eq`: `eq:old-region-action` for a field of this
  form.
* `MinimiserConstants.IsMinimalOrbit.exists_oldRegionField`: **`eq:old-region-field`**.

## Implementation notes

* The constants.  The Core has `‖B‖ ≤ 4 C_d L² B₃ a_⋆` and
  `ω_o = 64 B₆ c₁(½, δ₂) C_d L² B₃ a_⋆ e^{-½δ₂(LMR_{h+1}-2)}`.  Here `‖B‖ ≤ β` for any `β` below a
  threshold, and `ω_o = C β e^{-δ LMR_{h+1}}` with numbers `C`, `δ` which depend on the group and
  `L` only (those of `prop:comparison`, `δ = ½δ₂`).
* The bonds.  `B = 0` is asked at the bonds of the layers whose first end lies in `W_h^{∼1}`; the
  Core has it at the bonds with an end in `W_h^{∼1}`.
* The plaquettes.  A plaquette based in the layer `j` of `W_h` may have a corner outside `Ω_j`, in
  `Ω_{j-1}`, where `def:regular-fields` bounds it by `B₃ a_⋆ (a₀/a_{j-1})²`; so the constant of the
  plaquettes is `L² B₃ a_⋆`.

## References

* Core, `lem:old-region-configuration`, `eq:old-region-field`, `def:box-fluctuation`(v),
  `prop:comparison`, `eq:comparison`, `lem:distance`(ii), `lem:two-minimisers`(i).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open _root_.CoreLean.GaugeGroup CubeGrid

/-- **The decay across the layers** (Core, the proof of `lem:old-region-configuration`:
"`e^{-½δ₂·27M_c} ≤ L^{-16}`"): `e^{-κ(h-j-1)} ≤ λ_j` if `κ ≥ 16 log L`. -/
theorem exp_neg_mul_le_oldLayerDecay {L : ℕ} (hL : 1 ≤ L) {κ : ℝ} (hκ : 16 * Real.log L ≤ κ)
    (h j : ℕ) : Real.exp (-(κ * ((h - j - 1 : ℕ) : ℝ))) ≤ oldLayerDecay L h j := by
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have hle : ((h - j - 2 : ℕ) : ℝ) ≤ ((h - j - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : h - j - 2 ≤ h - j - 1)
  have hκ₀ : 0 ≤ κ := (mul_nonneg (by norm_num) hlog).trans hκ
  rw [oldLayerDecay, ← Real.exp_log (pow_pos hL₀ (16 * (h - j - 2))), ← Real.exp_neg, Real.log_pow,
    Real.exp_le_exp, neg_le_neg_iff]
  push_cast
  calc 16 * ((h - j - 2 : ℕ) : ℝ) * Real.log L = 16 * Real.log L * ((h - j - 2 : ℕ) : ℝ) := by ring
    _ ≤ κ * ((h - j - 1 : ℕ) : ℝ) := by gcongr

/-! ### The sequence of the box in the old region -/

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}

variable (ℓ P X 𝔫) in
/-- The domains of the sequence of the box above the order `h` are empty. -/
theorem boxHalfSeq_Ω_succ_oldOrder : (ℓ.boxHalfSeq P X 𝔫).Ω (P.oldOrder n + 1) = ∅ :=
  DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self _)

include hX

namespace IsSmallOld

/-- **A site next to `W_h` lies in `W_h^{∼1}`**: a layer of cubes of `𝗋_{h+1}` is between `W_h` and
the complement of `W_h^{∼1}`. -/
theorem mem_oldNbhd_succ_of_dinf_le_one {k : ℕ} {x y : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) k) (hxy : Blocks.dinf x y ≤ 1) :
    y ∈ ℓ.oldNbhd X (P.oldOrder n) (k + 1) := by
  by_contra hy
  have h := distGE_oldNbhd hX.oldOrder_lt k 1 x hx y (mem_compl.2 hy)
  have := Nat.one_le_iff_ne_zero.1 ((Nat.one_le_pow (P.oldOrder n + 1) _ C.L_pos).trans
    (C.pow_le_M_mul_R_mul_pow (P.oldOrder n + 1)))
  omega

include hL

/-- **The scales of the sequence of the box in `W_h` are those of the label** (Core, the proof of
`lem:old-region-configuration`: "the layers of `𝒮` in `W_h` are those of the label"). -/
theorem sc_boxHalfSeq_of_mem_oldLayer {j : ℕ} (hj : j ≤ P.oldOrder n) {x : Site C.size}
    (hx : x ∈ ℓ.oldLayer P.toOperationParams X j) :
    (ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x = j := by
  obtain ⟨hxW, hxj, hxj'⟩ := mem_oldLayer.1 hx
  refine ((ℓ.boxHalfSeq P X 𝔫).mem_sdiff_iff_eq_sc.1 (mem_sdiff.2 ⟨?_, fun h ↦
    hxj' (DomainSeq.localisedSeq_Ω_subset _ h)⟩)).symm
  obtain _ | j := j
  · rw [DomainSeq.Ω_zero]
    exact mem_univ x
  · exact hX.mem_boxHalfSeq_Ω_succ hL hj (oldNbhd_mono (by norm_num) hxW) hxj

/-- **The centre of the block of a site of `W_h`** lies in the same layer of `W_h`, a union of cubes
of `𝗋_{h+1}`. -/
theorem bc_boxHalfSeq_mem_oldNbhd {j : ℕ} (hj : j ≤ P.oldOrder n) {x : Site C.size}
    (hx : x ∈ ℓ.oldLayer P.toOperationParams X j) :
    SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq x ∈ ℓ.oldNbhd X (P.oldOrder n) 0 ∧
      SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq x ∉
        (ℓ.boxHalfSeq P X 𝔫).Ω (j + 1) := by
  have hsc := hX.sc_boxHalfSeq_of_mem_oldLayer hL (𝔫 := 𝔫) hj hx
  have hhk : P.oldOrder n + 1 ≤ C.k := hX.oldOrder_lt.trans_le ℓ.ord_le
  rw [DomainSeq.bc_toDomSeq_eq_centre_cubeOf]
  constructor
  · refine (((isUnion_oldNbhd hX.oldOrder_lt 0).of_dvd ((C.cells_side_dvd_r _).trans
      (C.r_side_dvd_r_of_le ?_ hhk))).mem_iff_centre x).1 (mem_oldLayer.1 hx).1
    omega
  · have h := (ℓ.boxHalfSeq P X 𝔫).mem_sdiff_sc ((C.cells ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x)
      ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc_le x)).centre ((C.cells _ _).cubeOf x))
    rw [(DomainSeq.sc_centre_cubeOf le_rfl).trans hsc] at h
    exact (mem_sdiff.1 h).2

/-- **The sites next to `W_h` lie in the last domain of the sequence of the box**: they lie in
`W_h^{∼1}`, and `X ∖ Ω_h ⊆ W_h`. -/
theorem mem_boxHalfSeq_Ω_oldOrder {x y : Site C.size} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 0)
    (hy : y ∉ ℓ.oldNbhd X (P.oldOrder n) 0) (hxy : Blocks.dinf x y ≤ 1) :
    y ∈ (ℓ.boxHalfSeq P X 𝔫).Ω (P.oldOrder n) := by
  have hy₁ := hX.mem_oldNbhd_succ_of_dinf_le_one hx hxy
  have hyΩ : y ∈ ℓ.Ω (P.oldOrder n) := by
    by_contra h
    exact hy (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2
      ⟨hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num) hy₁, h⟩))
  have h₁ := hX.isActive.one_le_oldOrder
  obtain ⟨m, hm⟩ : ∃ m, P.oldOrder n = m + 1 := ⟨P.oldOrder n - 1, by omega⟩
  have h := hX.mem_boxHalfSeq_Ω_succ hL (𝔫 := 𝔫) (j := m) (by omega)
    (oldNbhd_mono (by norm_num) hy₁) (hm ▸ hyΩ)
  rwa [← hm] at h

/-- **The distance `d'` from the old region to the bonds of `B`** (Core, the proof of
`lem:old-region-configuration`): if `B = 0` at the bonds of the layers with the first end in
`W_h^{∼1}`, the weighted distance of the sequence of the box from the centre of the block of a site
of `W_h` in the layer `j` to the bonds with `B ≠ 0` is at least
`L M R_{h+1} + (1 - L⁻¹) 27 M_c (h - j - 1)`. -/
theorem rowDistGE_boxHalfSeq {E : Type*} [Zero E]
    {B : (i : ℕ) → Fin 4 × Site (C.cellNum i) → E}
    (hB : ∀ i (hi : i ≤ C.k), ∀ b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds i hi,
      (C.cells i hi).centre b.2 ∈ ℓ.oldNbhd X (P.oldOrder n) 1 → B i b = 0)
    {j : ℕ} (hj : j ≤ P.oldOrder n) {x : Site C.size}
    (hx : x ∈ ℓ.oldLayer P.toOperationParams X j) :
    (ℓ.boxHalfSeq P X 𝔫).RowDistGE B (C.L * C.M * C.R (P.oldOrder n + 1) +
        (1 - (C.L : ℝ)⁻¹) * (((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) *
          ((P.oldOrder n - j - 1 : ℕ) : ℝ)))
      (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq x) := by
  intro i hi b hb hBb
  obtain ⟨hyW, hyj⟩ := hX.bc_boxHalfSeq_mem_oldNbhd hL (𝔫 := 𝔫) hj hx
  have hb₁ : (C.cells i hi).centre b.2 ∉ ℓ.oldNbhd X (P.oldOrder n) 1 := fun h ↦
    hBb (hB i hi b hb h)
  have hLpos : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hdist := distGE_oldNbhd hX.oldOrder_lt 0 1 _ hyW _ (mem_compl.2 hb₁)
  refine le_trans ?_ ((ℓ.boxHalfSeq P X 𝔫).dinf_div_pow_add_le_siteDist
    (hX.oldOrder_lt.le.trans ℓ.ord_le) (ℓ.boxHalfSeq_Ω_succ_oldOrder P X 𝔫)
    (fun u hu v hv ↦ hX.mem_boxHalfSeq_Ω_oldOrder hL hu hv) hyW
    (fun h ↦ hb₁ (oldNbhd_mono (Nat.zero_le 1) h)) hyj)
  gcongr
  rw [le_div_iff₀ (by positivity)]
  have h : C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ≤ Blocks.dinf
      (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq x) ((C.cells i hi).centre b.2) := by
    omega
  calc (C.L : ℝ) * C.M * C.R (P.oldOrder n + 1) * (C.L : ℝ) ^ P.oldOrder n
      = ((C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) : ℕ) : ℝ) := by
        push_cast
        ring
    _ ≤ _ := by exact_mod_cast h

/-- **The plaquettes in `W_h` of a field of `𝔘_{Y_h}(α)`** (Core, the proof of
`lem:old-region-configuration`): a plaquette based in the layer `j` of `W_h` has its corners in
`Y_h ∩ Ω_{j-1}` (`eq:separation`), so it is at most `α (a₀/a_{j-1})² = L² α (a₀/a_j)²`. -/
theorem plaqDev_le_of_mem_oldLayer [NeZero N] {hG : G.LieInput} {α : ℝ} (hα : 0 ≤ α)
    {U : SupportField G (ℓ.oldNbhd X (P.oldOrder n) 3)}
    (hU : U ∈ regularFields (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3) hG α)
    {j : ℕ} (hj : j ≤ P.oldOrder n) {x : Site C.size}
    (hx : x ∈ ℓ.oldLayer P.toOperationParams X j) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (plaqDev (U.extend 1) (x, μ, ν) : ℝ) ≤
      (C.L : ℝ) ^ 2 * α * (C.spacing 0 / C.spacing j) ^ 2 := by
  have hjk : j ≤ C.k := hj.trans (hX.oldOrder_lt.le.trans ℓ.ord_le)
  have hxW := (mem_oldLayer.1 hx).1
  have hnear : ∀ z ∈ plaqCorners x μ ν, Blocks.dinf x z ≤ 1 := fun z hz ↦ by
    obtain ⟨y, hy, hzy⟩ := mem_siteNbhd.1 (plaqCorners_subset_siteNbhd hμν (mem_singleton_self x)
      (mem_plaqCorners_self x μ ν) hz)
    rwa [mem_singleton.1 hy, Blocks.dinf_comm] at hzy
  have hcorner : ∀ z ∈ plaqCorners x μ ν, z ∈ ℓ.oldNbhd X (P.oldOrder n) 3 := fun z hz ↦
    oldNbhd_mono (by norm_num) (hX.mem_oldNbhd_succ_of_dinf_le_one hxW (hnear z hz))
  have hL₁ : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  obtain _ | i := j
  · refine (plaqDev_extend_le_of_mem_regularFields _ hG hα hU 1 hjk fun z hz ↦
      mem_inter.2 ⟨hcorner z hz, ?_⟩).trans ?_
    · rw [DomainSeq.Ω_zero]
      exact mem_univ z
    · gcongr
      exact le_mul_of_one_le_left hα hL₁
  · refine (plaqDev_extend_le_of_mem_regularFields _ hG hα hU 1 (j := i) (by omega) fun z hz ↦
      mem_inter.2 ⟨hcorner z hz, ?_⟩).trans_eq ?_
    · -- the separation of `Ω_{i+1}` from the complement of `Ω_i`
      obtain rfl | hi := Nat.eq_zero_or_pos i
      · rw [DomainSeq.Ω_zero]
        exact mem_univ z
      have hxΩ : x ∈ (ℓ.boxHalfSeq P X 𝔫).Ω (i + 1) :=
        hX.mem_boxHalfSeq_Ω_succ hL hj (oldNbhd_mono (by norm_num) hxW) (mem_oldLayer.1 hx).2.1
      by_contra hz'
      have h := (ℓ.boxHalfSeq P X 𝔫).sep i hi hjk z (mem_compl.2 hz') x hxΩ
      have := hnear z hz
      rw [Blocks.dinf_comm] at this
      omega
    · rw [← C.spacing_zero_div_succ_sq_mul i]
      ring

omit hL in
/-- **The weighted action in the old region of a field with the form of `eq:old-region-field`**
(Core, the proof of `lem:old-region-configuration`, "The action"): the action with a weight on `W_h`
reads the field on the bonds in `Y_h` only.  So where `U = (e^{ia₀𝓗}V)^w` on `Y_h`, the bounds of
`eq:old-region-action` for `(e^{ia₀𝓗}V)^w` (`IsSmallOld.norm_weightedAction_sub_le` and its cases)
hold for `U`. -/
theorem weightedAction_eq_of_restrict_eq [NeZero N] {U V : GField G C.size} {H : Form1 N C.size}
    {hH : ∀ μ x, H μ x ∈ G.lie} {w : Site C.size → G.carrier}
    (hU : SupportField.restrict (ℓ.oldNbhd X (P.oldOrder n) 3) U =
      SupportField.restrict (ℓ.oldNbhd X (P.oldOrder n) 3) (V.spacingMove hH w))
    (φ : Site C.size → ℝ) :
    weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator φ) U.toConfig =
      weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator φ)
        ((expMul (C.spacing 0 : ℂ) H V.toConfig).gauge fun x ↦ (w x : (Matrix _ _ ℂ)ˣ)) := by
  have h : EqOnBondsIn (ℓ.oldNbhd X (P.oldOrder n) 3) U.toConfig (V.spacingMove hH w).toConfig :=
    eqOnBondsIn_toConfig_iff.2 fun b hb ↦ congrFun hU ⟨b, hb⟩
  refine (plaquetteAction_congr_of_eqOnBondsIn (fun p hp ↦ Set.indicator_of_notMem (fun hx ↦
    hp fun z hz ↦ ?_) φ) h).trans ?_
  · -- the corners are at most two bonds away from the base point
    have hd := fun (y : Site C.size) (μ : Fin 4) ↦ Blocks.dinf_comm y _ ▸ dinf_add_unit y μ
    have h₁ := fun μ ↦ hX.mem_oldNbhd_succ_of_dinf_le_one (mem_coe.1 hx) (hd p.1 μ)
    simp only [plaqCorners, mem_insert, mem_singleton] at hz
    obtain rfl | rfl | rfl | rfl := hz
    · exact oldNbhd_mono (by norm_num) (mem_coe.1 hx)
    · exact oldNbhd_mono (by norm_num) (h₁ _)
    · exact oldNbhd_mono (by norm_num) (h₁ _)
    · exact oldNbhd_mono (by norm_num) (hX.mem_oldNbhd_succ_of_dinf_le_one (h₁ _) (hd _ _))
  · rw [← GField.toConfig_move_smul V hH]
    rfl

end IsSmallOld

end Label

/-! ### The comparison -/

/-- Data which agree on the layers agree after the multiplication with `e^{iB}`. -/
theorem Data.EqOnLayers.expMul {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {S : Scales}
    {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W : Finset (Site S.size)}
    {V V' : Data G S} (h : V.EqOnLayers D W V') (hG : G.LieInput)
    (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    (Data.expMul hG B V).EqOnLayers D W (Data.expMul hG B V') :=
  ⟨fun j hj b hb h₁ h₂ ↦ by
    rw [Data.expMul_apply, Data.expMul_apply, h.layer j hj b hb h₁ h₂]⟩

namespace MinimiserConstants

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **`eq:old-region-field`** (Core, `lem:old-region-configuration`).  For a compact connected group
and numbers `K` at which `thm:minimiser` holds there are numbers `a₀, a, ρ, δ > 0` and `C ≥ 0`, and
a bound `eMc₀` of the exponent of the block size `M_c`, with the following property.

Let `X` be a small and old component of a label, `h` its order, `Y_h = W_h^{∼3}`, `𝒮` the sequence
of the label localised to `Y_h`, and let the data `D_h` be regular on `Y_h` with the constant
`a_⋆ ≤ a`, so that `U_{h,1/2}` is defined.  Let `U` be a critical configuration of the class
`𝔘(a₀)` of a sequence of domains which contain those of `𝒮`, on a set `W₁ ⊇ Y_h`, whose averages at
the bonds of the layers of `𝒮` are `e^{iB}D_h`, where `‖B‖ ≤ β ≤ ρ`, and `B = 0` at the bonds with
the first end in `W_h^{∼1}`.  Then on `Y_h`

`U = (e^{ia₀𝓗''}U_{h,1/2})^{w''}`,

and in the layer `j ≤ h` of `W_h` one has
`a_j‖𝓗''‖ + a_j²‖∇𝓗''‖ ≤ λ_j ω_o`, `λ_j = L^{-16 max{h-j-2, 0}}`, `ω_o = C β e^{-δ L M R_{h+1}}`,
and `|U_{h,1/2}(∂p) - 1| ≤ L² B₃ a_⋆ (a₀/a_j)²` (`Label.HasOldRegionBounds`). -/
theorem IsMinimalOrbit.exists_oldRegionField [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ (a₀ a ρ C δ : ℝ) (eMc₀ : ℕ), 0 < a₀ ∧ 0 < a ∧ a ≤ K.a₁v ∧ 0 < ρ ∧ 0 ≤ C ∧ 0 < δ ∧
      ∀ ⦃T : CubeSystem⦄ ⦃n : ℕ⦄ ⦃ℓ : Label T n⦄ ⦃P : ROperationParams⦄
        ⦃X : Finset (T.pi n ℓ.ord_le).Idx⦄ ⦃𝔫 : StageNumbers T G⦄ ⦃eMc : ℕ⦄,
        eMc₀ ≤ eMc → 𝔫.MinimiserSetting K hr hG eMc → 28 ≤ T.L →
        ℓ.IsSmallOld P.toOperationParams X → P.aStar ≤ a →
        ∀ ⦃V : Data G T.toScales⦄, ℓ.IsBoxHalfRegular P X 𝔫 V →
        ∀ ⦃e : ℕ⦄ ⦃he : e ≤ T.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq T.toScales e he R⦄
          ⦃W₁ : Finset (Site T.size)⦄ ⦃V₁ : Data G T.toScales⦄ ⦃U : SupportField G W₁⦄,
          2 * T.L ≤ R * T.L ^ e → (∀ j, (ℓ.boxHalfSeq P X 𝔫).Ω j ⊆ D.Ω j) → D.HasCollar W₁ →
          ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ W₁ → IsCritical hr D W₁ hG a₀ V₁ U →
        ∀ ⦃B : (j : ℕ) → Fin 4 × Site (T.cellNum j) → LieSpace hG⦄ ⦃β : ℝ⦄,
          (∀ j b, ‖LieSpace.val (B j b)‖ ≤ β) → β ≤ ρ →
          (∀ j (hj : j ≤ T.k), ∀ b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds j hj,
            (T.cells j hj).centre b.2 ∈ ℓ.oldNbhd X (P.oldOrder n) 1 → B j b = 0) →
          (Data.averages hr (U.extend 1)).EqOnLayers (ℓ.boxHalfSeq P X 𝔫)
            (ℓ.oldNbhd X (P.oldOrder n) 3) (Data.expMul hG B (ℓ.boxHalfData P X V)) →
          ∃ (H : Form1 N T.size) (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site T.size → G.carrier),
            SupportField.restrict (ℓ.oldNbhd X (P.oldOrder n) 3) (U.extend 1) =
              SupportField.restrict (ℓ.oldNbhd X (P.oldOrder n) 3)
                (((ℓ.boxHalfMinimiser P X 𝔫 V).extend 1).spacingMove hH w) ∧
            ℓ.HasOldRegionBounds P.toOperationParams X
              ((ℓ.boxHalfMinimiser P X 𝔫 V).extend 1).toConfig H ((L : ℝ) ^ 2 * (K.B₃ * P.aStar))
              (C * β * Real.exp (-(δ * (L * T.M * T.R (P.oldOrder n + 1))))) := by
  have hL := K.one_lt_L
  have hL₁ : (1 : ℝ) < L := by exact_mod_cast hL
  have hB₃ := K.B₃_pos
  obtain ⟨Q, C, hC, hcomp⟩ :=
    (K.hasRestrictionComparison hG hr).exists_isComparisonMove_and_mem_orbit
      (by have := K.twentyOne_mul_le_R₂; omega)
  have hδ := half_pos Q.δ₂_pos
  -- the class `𝔘(t)`
  obtain ⟨t, ht, ht₁, ht₂, ht₃⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ Q.a₀ ∧
      (L : ℝ) ^ 2 * t ≤ regAvgSmallConst G r L ∧ 2 * ((L : ℝ) ^ 2 * t) ≤ Q.εMax := by
    have hc₂ := regAvgSmallConst_pos G hr.pos (zero_lt_one.trans hL)
    have hL₂ : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
    refine ⟨min Q.a₀ (min (regAvgSmallConst G r L / L ^ 2) (Q.εMax / (2 * L ^ 2))),
      lt_min Q.a₀_pos (lt_min (by positivity) (div_pos Q.εMax_pos (by positivity))),
      min_le_left _ _, ?_, ?_⟩
    · rw [← le_div_iff₀' hL₂]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [← mul_assoc, ← le_div_iff₀' (by positivity)]
      exact (min_le_right _ _).trans (min_le_right _ _)
  -- the block size
  have hθ : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL₁)
  obtain ⟨eMc₀, heMc₀⟩ : ∃ m : ℕ, max Q.ϱ (16 * Real.log L / (Q.δ₂ / 2 * (1 - (L : ℝ)⁻¹))) ≤
      (27 * L ^ m : ℕ) := by
    obtain ⟨m, hm⟩ := exists_nat_ge (max Q.ϱ (16 * Real.log L / (Q.δ₂ / 2 * (1 - (L : ℝ)⁻¹))))
    refine ⟨m, hm.trans ?_⟩
    exact_mod_cast (Nat.lt_pow_self hL).le.trans (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨t, min K.a₁v (t / K.B₃), Q.ρ, C, Q.δ₂ / 2, eMc₀, ht,
    lt_min K.a₁v_pos (div_pos ht hB₃), min_le_left _ _, Q.ρ_pos, hC, hδ, ?_⟩
  intro T n ℓ P X 𝔫 eMc heMc hS hTL hX haS V hV e he R _ D W₁ V₁ U hRM hΩ hcol hYW hU B β hBn hβ hB₀
    hBeq
  -- the tests have the numbers of `K`
  obtain rfl : T.L = L := hS.L_eq
  obtain rfl : 𝔫.cubeTest.r = r := hS.r_eq
  obtain rfl : 𝔫.cubeTest.eMc = eMc := hS.eMc_eq
  have hpow : ((27 * T.L ^ eMc₀ : ℕ) : ℝ) ≤ ((27 * T.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_right T.L_pos heMc)
  replace heMc₀ := heMc₀.trans hpow
  set S := ℓ.boxHalfSeq P X 𝔫 with hSdef
  set U₀ := ℓ.boxHalfMinimiser P X 𝔫 V with hU₀
  have hfit : K.Fits S := hS.fits le_rfl (by norm_num) S
  have hmin := hS.boxHalfMinimal hX
  have haS₀ := P.aStar_pos.le
  have haS₁ : P.aStar ≤ K.a₁v := haS.trans (min_le_left _ _)
  have hBa : K.B₃ * P.aStar ≤ t := by
    rw [← le_div_iff₀' hB₃]
    exact haS.trans (min_le_right _ _)
  have hBa₀ : 0 ≤ K.B₃ * P.aStar := by positivity
  have hLt : ∀ {s : ℝ}, s ≤ t → (T.L : ℝ) ^ 2 * s ≤ (T.L : ℝ) ^ 2 * t := fun h ↦ by gcongr
  -- the configuration `U_{h,1/2}`
  have hU₀eq : U₀ = axialMinimiser hr S (ℓ.oldNbhd X (P.oldOrder n) 3) hG 𝔫.𝔱 K.a₀v K.a₁v
      (ℓ.boxHalfData P X V) := by
    have h := congrFun (hmin.measurableAxialMinimiser_eq 𝔫.𝔱) (ℓ.boxHalfData P X V)
    rw [hS.a₀v_eq, hS.a₁v_eq] at h
    rw [hU₀, Label.boxHalfMinimiser, hS.a₀v_eq, hS.a₁v_eq]
    exact h
  have hX₁ : IsComparisonSetting hG hr S (ℓ.oldNbhd X (P.oldOrder n) 3) S
      (ℓ.oldNbhd X (P.oldOrder n) 3) (ℓ.boxHalfData P X V) U₀ Q
      (2 * ((T.L : ℝ) ^ 2 * (K.B₃ * P.aStar))) := by
    rw [hU₀eq]
    exact hK.isComparisonSetting_axialMinimiser hfit hfit (hS.boxHalfSupport hX)
      (hS.boxHalfSupport hX) (fun _ ↦ Subset.rfl) Subset.rfl 𝔫.𝔱 haS₀ haS₁ (hBa.trans ht₁)
      ((hLt hBa).trans ht₂) ((mul_le_mul_of_nonneg_left (hLt hBa) zero_le_two).trans ht₃) hV.1
  -- the configuration `U`
  have hcolY : S.HasCollar (ℓ.oldNbhd X (P.oldOrder n) 3) :=
    (hS.boxHalfSupport hX).hasCollar hfit.two_le_R₂_mul
  have hX₂ : IsComparisonSetting hG hr D W₁ S (ℓ.oldNbhd X (P.oldOrder n) 3) V₁ U Q
      (2 * ((T.L : ℝ) ^ 2 * t)) :=
    { two_mul_L_le := hRM
      Ω_subset := hΩ
      hasCollar := hcol
      W_subset := hYW
      isCritical := hU.mono ht₁
      ε_nonneg := by positivity
      ε_le_εMax := ht₃
      isRegularData := isRegularData_averages_extend_of_mem_regularFields hr S hfit.two_mul_L_le
        hcolY D hΩ hYW hG ht.le ht₂ hU.mem_constraintSet.1 1 }
  -- the averages of `U_{h,1/2}` on the layers are the data `D_h`
  have hlay : S.ContainsLayerBlocks (ℓ.oldNbhd X (P.oldOrder n) 3) := hmin.containsLayerBlocks
  have hU₀avg : (Data.averages hr (U₀.extend 1)).EqOnLayers S (ℓ.oldNbhd X (P.oldOrder n) 3)
      (ℓ.boxHalfData P X V) :=
    (hlay.averages_extend_eqOnLayers hr Subset.rfl U₀ 1 (ℓ.boxHalfData P X V).background).trans
      ⟨fun j hj b hb h₁ h₂ ↦ by
        rw [Data.averages_apply_of_le hr _ hj]
        exact hX₁.isCritical.mem_constraintSet.2 j hj b hb h₁ h₂⟩
  obtain ⟨H, hH, w, hmove, horb⟩ := hcomp S hfit hS.eM₁_le (hS.boxHalfSupport hX)
    ((le_max_left _ _).trans heMc₀) hX₁ hX₂ (fun j b ↦ (hBn j b).trans hβ)
    (hBeq.trans (hU₀avg.symm.expMul hG B))
  obtain ⟨u, -, hu⟩ := DomainSeq.mem_orbit_detGauges_iff.1 horb
  refine ⟨H, hH, GaugeTransform.coeHom u * w, ?_, ?_, ?_⟩
  · rw [← GField.gauge_spacingMove, SupportField.restrict_gauge]
    exact hu
  · intro j hj x hx μ ν hμν
    refine hX.plaqDev_le_of_mem_oldLayer hTL (𝔫 := 𝔫) hBa₀ (hG := hG) ?_ hj hx hμν
    rw [hU₀eq]
    exact (hK.minimiserHyp hfit (hS.boxHalfSupport hX)).axialMinimiser_mem_regularFields 𝔫.𝔱
      haS₀ haS₁ hV.1
  · intro j hj x hx μ ν
    have hsc := hX.sc_boxHalfSeq_of_mem_oldLayer hTL (𝔫 := 𝔫) hj hx
    have hsize := hmove.size_le_of_rowDistGE (hX.rowDistGE_boxHalfSeq hTL hB₀ hj hx) hBn
    rw [hsc] at hsize
    have hβ₀ : 0 ≤ β := (norm_nonneg _).trans (hBn 0 (0, 0))
    have hκ : 16 * Real.log T.L ≤ Q.δ₂ / 2 * (1 - (T.L : ℝ)⁻¹) *
        ((27 * T.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by
      rw [← div_le_iff₀' (by positivity)]
      exact (le_max_right _ _).trans heMc₀
    have hdecay := exp_neg_mul_le_oldLayerDecay T.L_pos hκ (P.oldOrder n) j
    refine (mul_norm_add_sq_mul_norm_Dfw_le_comparisonFieldSize (U₀.extend 1) H
      (T.spacing_pos j).le x μ ν).trans (hsize.trans ?_)
    rw [show -(Q.δ₂ / 2 * (T.L * T.M * T.R (P.oldOrder n + 1) + (1 - (T.L : ℝ)⁻¹) *
        (((27 * T.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) * ((P.oldOrder n - j - 1 : ℕ) : ℝ)))) =
      -(Q.δ₂ / 2 * (T.L * T.M * T.R (P.oldOrder n + 1))) + -(Q.δ₂ / 2 * (1 - (T.L : ℝ)⁻¹) *
        ((27 * T.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) * ((P.oldOrder n - j - 1 : ℕ) : ℝ)) by ring,
      Real.exp_add]
    calc C * (Real.exp (-(Q.δ₂ / 2 * (T.L * T.M * T.R (P.oldOrder n + 1)))) *
          Real.exp (-(Q.δ₂ / 2 * (1 - (T.L : ℝ)⁻¹) *
            ((27 * T.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) * ((P.oldOrder n - j - 1 : ℕ) : ℝ)))) * β
        ≤ C * (Real.exp (-(Q.δ₂ / 2 * (T.L * T.M * T.R (P.oldOrder n + 1)))) *
          oldLayerDecay T.L (P.oldOrder n) j) * β := by gcongr
      _ = _ := by ring

end MinimiserConstants

end WilsonLoop

end CoreLean
