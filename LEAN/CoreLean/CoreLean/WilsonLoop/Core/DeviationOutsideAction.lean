module

public import CoreLean.WilsonLoop.Core.BlockWeightedAction
public import CoreLean.WilsonLoop.Core.BoxFreeBonds
public import CoreLean.WilsonLoop.Core.DeviationLower

/-!
# The plaquettes outside the neighbourhood of a failed deviation test

The last step of the proof of Core `lem:deviation-test-action`
(`Continuum Limit Drafts/BALABAN_CORE.tex`, "The plaquettes outside `N`") compares the actions of
the configuration `U` of the lemma and of the minimal configuration `Ũ` of the sequence `𝒮` of the
cube on the plaquettes based outside the neighbourhood `N` of the bonds `𝖻(𝒪)`:
`|A(1 - χ_N, U) - A(1 - χ_N, Ũ)| ≤ C₄ N_𝒪 e^{-½δ₂ r_𝖰} b_⋆²`.  By `prop:action-fluctuation`,
`U` is a gauge transform of `e^{ia₀𝓗}Ũ`; by `thm:background-field`(iv), integrated along the
segment from `0` to the coordinates `B'` one bond of `𝖻(𝒪)` at a time,
`a_j ‖𝓗‖ + a_j² ‖∇_Ũ 𝓗‖ ≤ h(y) = B₆ b_⋆ ∑_{c' ∈ 𝖻(𝒪)} e^{-δ₂ d(y, c'_-)}` on the cell `Δ(y)`;
`lem:weighted-action` on each cell outside `N` and `eq:summation` give the bound.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.mem_deviationNbhd_iff`: a site lies in `N` if and only if its
  block centre for `Σ_1 ⊃ ⋯ ⊃ Σ_n` is within the weighted distance `ρ` of the first end of a bond
  of `B`; `N` is a union of blocks.
* `CoreLean.WilsonLoop.HistoryTests.exists_deviationBackground_move`: `prop:action-fluctuation`
  and `thm:background-field`(iv) in the setting of the lemma (`sorry`).
* `CoreLean.WilsonLoop.HistoryTests.DeviationTestSetting.hs_plaq_deviationBackground_le`: the
  plaquettes of `Ũ` based in a cell of the layer `j`, `thm:minimiser`(i).
* `CoreLean.WilsonLoop.HistoryTests.exists_abs_regionAction_compl_sub_le_of_δ₂_le`: the bound of
  the plaquettes outside `N`, for the rates `δ₂` of `lem:localised-background` at most the rate of
  `thm:background-field`(iv).

## Implementation notes

* **The rate.**  The Core has one rate `δ₂`, that of `thm:background-field`, which
  `lem:localised-background` uses too.  Here the rate of the statement is the field `Q.δ₂` of the
  numbers of `lem:localised-background` (`LocalisedBackgroundConstants`), which are existential and
  may be lowered (`IsLocalisedBackgroundConstants.withδ₂`) but are not tied to the rate of
  `thm:background-field`(iv).  The bound decays like the derivative of the background field, so it
  is proved for `Q.δ₂` at most that rate, as `lem:old-tests` does (`OldTestsConstants.δ₂`).
* **The distance.**  `h(y)` is read with the weighted distance of `Σ_1 ⊃ ⋯ ⊃ Σ_n`, with which `N`
  is defined (`DomainSeq.deviationNbhd`); the Core's `thm:background-field`(iv) has that of the
  sequence `𝒮` of the base `Ũ`, in which `𝒪` is a domain of the order `n + 1`.  The two agree up
  to the crossing of `𝒪`, which the sum over all the bonds of `𝖻(𝒪)` absorbs into the constant.
* **The plaquettes.**  A plaquette based in a cell of the layer `j` has its corners in `Σ_{j-1}`,
  not always in `Σ_j`, so that `thm:minimiser`(i) bounds it by `L² B₃ ε'' (a₀/a_j)²`; the constant
  `C₄` carries the factor `L²` in its first term.

## References

* Core, the proof of `lem:deviation-test-action` ("The plaquettes outside `N`"),
  `prop:action-fluctuation`, `thm:background-field`(iv), `lem:weighted-action`, `eq:summation`,
  `thm:minimiser`(i).
-/

@[expose] public section

open Finset CoreLean.SmallFieldBlocks
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The action of the plaquettes based in a set is a weighted action**: `A(w χ_X, U)` with the
weight `w` on the sites of `X` and `0` off `X`. -/
theorem regionAction_plaquettesBasedIn_eq {n : ℕ} [NeZero n] (X : Finset (Site n))
    (w : Site n → ℝ) (U : Config N n) :
    regionAction w (plaquettesBasedIn X) U =
      (weightedAction ((X : Set (Site n)).indicator w) U).re := by
  classical
  rw [← regionAction_plaquettesIn_univ]
  unfold regionAction
  congr 2
  funext p
  by_cases hp : p ∈ plaquettesIn univ
  · by_cases hx : p.1 ∈ X
    · simp [plaquettesBasedIn, hp, hx]
    · simp [plaquettesBasedIn, hp, hx]
  · simp [plaquettesBasedIn, hp]

/-! ### Counting the cubes near a cube -/

section Count

open Cubes

variable {m : ℕ} [NeZero m]

/-- **At most `2k + 1` residues lie at the circular distance at most `k` from a residue.** -/
theorem card_filter_cd_sub_le (c : ZMod m) (k : ℕ) :
    #(univ.filter fun t : ZMod m ↦ Blocks.cd (t - c) ≤ k) ≤ 2 * k + 1 := by
  classical
  have hinj : Set.InjOn (fun t : ZMod m ↦ (t - c).valMinAbs)
      (univ.filter fun t : ZMod m ↦ Blocks.cd (t - c) ≤ k : Finset (ZMod m)) := by
    intro t _ t' _ h
    have := congrArg (fun z : ℤ ↦ (z : ZMod m)) h
    simp only [ZMod.coe_valMinAbs] at this
    exact sub_left_injective this
  have hmaps : ∀ t ∈ (univ.filter fun t : ZMod m ↦ Blocks.cd (t - c) ≤ k),
      (t - c).valMinAbs ∈ Icc (-(k : ℤ)) k := fun t ht ↦ by
    have h := (mem_filter.1 ht).2
    unfold Blocks.cd at h
    rw [mem_Icc]
    omega
  refine (card_le_card_of_injOn _ hmaps hinj).trans ?_
  rw [Int.card_Icc]
  omega

/-- **The enlargement `X^{∼k}` has at most `(2k + 1)⁴ #X` cubes**, the sharp form of
`card_enlargeIter_le`. -/
theorem card_enlargeIter_le_two_mul_add_one (k : ℕ) (X : Finset (Fin 4 → ZMod m)) :
    #(enlargeIter k X) ≤ (2 * k + 1) ^ 4 * #X := by
  classical
  have h1 : enlargeIter k X ⊆ X.biUnion fun c ↦
      Fintype.piFinset fun μ ↦ univ.filter fun t ↦ Blocks.cd (t - c μ) ≤ k := fun c' hc' ↦ by
    obtain ⟨c, hc, h⟩ := mem_enlargeIter.1 hc'
    exact mem_biUnion.2 ⟨c, hc, Fintype.mem_piFinset.2 fun μ ↦
      mem_filter.2 ⟨mem_univ _, near_iff'.1 h μ⟩⟩
  refine (card_le_card h1).trans
    ((card_biUnion_le_card_mul _ _ _ fun c _ ↦ ?_).trans_eq (mul_comm _ _))
  rw [Fintype.card_piFinset]
  exact (prod_le_prod fun μ _ ↦ card_filter_cd_sub_le (c μ) k).trans_eq (by simp)

end Count

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- **The neighbourhood `N` is a union of blocks** (Core, `lem:deviation-test-action`): a site lies
in `N` if and only if the centre of its block for `Σ_1 ⊃ ⋯ ⊃ Σ_n` (`D.truncate n`) is within the
weighted distance `ρ` of the first end of a bond of `B`.  The cell `Δ(y)` of a point `y` of the
layer `j` of `Σ_1 ⊃ ⋯ ⊃ Σ_n` is its block, and `y` its block centre. -/
theorem mem_deviationNbhd_iff {n : ℕ} (hn : n ≤ S.k) {B : Finset (Fin 4 × Site (S.cellNum n))}
    {ρ : ℝ} {x : Site S.size} :
    x ∈ D.deviationNbhd n hn B ρ ↔ ∃ b ∈ B, (D.truncate n).siteDist
      (bc (D.truncate n).toDomSeq x) ((S.cells n hn).centre b.2) < ρ := by
  set D' := D.truncate n
  have hsc : D'.toDomSeq.sc x ≤ n := by
    by_contra h
    have := (mem_sdiff.1 (D'.mem_sdiff_sc x)).1
    rw [D.truncate_Ω_of_lt (not_le.1 h)] at this
    exact absurd this (notMem_empty _)
  -- the layer of `x` is its scale, and the centre of its cell there its block centre
  have hlayer : ∀ j (hj : j ≤ n),
      ((S.cells j (hj.trans hn)).centre ((S.cells j (hj.trans hn)).cubeOf x) ∈ D.Ω j ∧
        (j < n → (S.cells j (hj.trans hn)).centre ((S.cells j (hj.trans hn)).cubeOf x) ∉
          D.Ω (j + 1))) ↔ j = D'.toDomSeq.sc x := fun j hj ↦ by
    rw [← (D.isUnion_cells (hj.trans hn)).mem_iff_centre x,
      ← (D.isUnion_cells_succ (hj.trans hn)).mem_iff_centre x, ← D'.mem_sdiff_iff_eq_sc,
      mem_sdiff, D.truncate_Ω_of_le hj]
    rcases hj.lt_or_eq with hj' | rfl
    · rw [D.truncate_Ω_of_le hj']
      exact and_congr_right fun _ ↦ ⟨fun h ↦ h hj', fun h _ ↦ h⟩
    · rw [D.truncate_Ω_of_lt (Nat.lt_succ_self _)]
      simp
  have hbc : bc D'.toDomSeq x = (S.cells _ (hsc.trans hn)).centre
      ((S.cells _ (hsc.trans hn)).cubeOf x) := D'.bc_toDomSeq_eq_centre_cubeOf x
  constructor
  · rintro hx
    obtain ⟨j, hj, h₁, h₂, b, hb, hd⟩ := (mem_filter.1 hx).2
    obtain rfl := (hlayer j hj).1 ⟨h₁, h₂⟩
    exact ⟨b, hb, hbc ▸ hd⟩
  · rintro ⟨b, hb, hd⟩
    obtain ⟨h₁, h₂⟩ := (hlayer _ hsc).2 rfl
    exact mem_filter.2 ⟨mem_univ _, _, hsc, h₁, h₂, b, hb, hbc ▸ hd⟩

omit [NeZero R] in
/-- **A centre of a cell of `T^{(n)}` in `Σ_n` is a point of `𝐁` of `Σ_1 ⊃ ⋯ ⊃ Σ_n`**: its block
is its cell. -/
theorem centre_mem_detB_truncate {n : ℕ} (hn : n ≤ S.k) {y : Site (S.cellNum n)}
    (hy : (S.cells n hn).centre y ∈ D.Ω n) :
    (S.cells n hn).centre y ∈ detB (D.truncate n).toDomSeq := by
  set D' := D.truncate n
  have hsc : n = D'.toDomSeq.sc ((S.cells n hn).centre y) := by
    rw [← D'.mem_sdiff_iff_eq_sc, D.truncate_Ω_of_le le_rfl,
      D.truncate_Ω_of_lt (Nat.lt_succ_self _), sdiff_empty]
    exact hy
  rw [mem_detB_iff_bc_eq, D'.bc_toDomSeq_eq_centre_cubeOf]
  have : ∀ (j : ℕ) (hj : j ≤ S.k), j = n →
      (S.cells j hj).centre ((S.cells j hj).cubeOf ((S.cells n hn).centre y)) =
        (S.cells n hn).centre y := by
    rintro j hj rfl
    exact congrArg (S.cells j hn).centre (CubeGrid.cubeOf_centre (g := S.cells j hn) y)
  exact this _ _ hsc.symm

end DomainSeq

namespace HistoryTests

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {Q : LocalisedBackgroundConstants} {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx}
  {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)}
  {D : DomainSeq C.toScales C.eM C.eM_le_mT 27} {V' : Data G C.toScales}
  {U' : SupportField G (univ : Finset (Site C.size))}
  {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27}

namespace DeviationTestSetting

variable (hS : H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U')
include hS

/-- **The first ends of the bonds of `𝖻(𝒪)` are points of `𝐁` of `Σ_1 ⊃ ⋯ ⊃ Σ_n`**: they lie in
`H ⊆ Σ_n` (`bondsMeeting_deviationDomain_subset_bondsWithin`). -/
theorem centre_mem_detB_truncate {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsMeeting n hk.le (deviationDomain hk c)) :
    (C.cells n hk.le).centre b.2 ∈ detB (D.truncate n).toDomSeq :=
  D.centre_mem_detB_truncate hk.le (hS.hull_subset n le_rfl
    (Scales.mem_bondsWithin.1 (bondsMeeting_deviationDomain_subset_bondsWithin hS.eight_le_R hb)).1)

/-- **The bonds of `𝖻(𝒪)`** (Core, the proof of `lem:deviation-test-action`, "The place of
`𝒪`"): `𝒪` lies in a cube of the side `3 M R_{n+1} a_{n+1}`, which contains at most
`2 (3 L M R_{n+1})⁴` points of `T^{(n)}`, each the end of at most eight positive bonds, so that
`𝖻(𝒪)` has at most `N_𝒪 = 16 (3 L M R_{n+1})⁴` bonds. -/
theorem card_bondsMeeting_deviationDomain_le :
    #(C.bondsMeeting n hk.le (deviationDomain hk c)) ≤ deviationBondCount L C.M (C.R (n + 1)) := by
  set P := CubeGrid.parent (C.s (n + 1) hk) (C.r (n + 1) hk) c
  have hE : #(Cubes.enlarge {P}) ≤ 81 := by
    simpa using card_enlargeIter_le_two_mul_add_one 1 ({P} : Finset _)
  have hdvd : (C.cells n hk.le).side ∣ (C.r (n + 1) hk).side :=
    (C.cells_side_dvd_pi_succ hk).trans (C.pi_side_dvd_r hk)
  have hside : (C.r (n + 1) hk).side / (C.cells n hk.le).side = C.L * C.M * C.R (n + 1) := by
    rw [C.r_side, Scales.cells_side, pow_succ]
    exact Nat.div_eq_of_eq_mul_left (pow_pos C.L_pos n) (by ring)
  have hpts : #((C.cells n hk.le).pointsIn (deviationDomain hk c)) ≤
      81 * (C.L * C.M * C.R (n + 1)) ^ 4 := by
    refine (card_le_card <| CubeGrid.pointsIn_mono <|
      deviationDomain_subset_unionSites_enlarge hk c).trans ?_
    rw [CubeGrid.card_pointsIn_unionSites hdvd, hside]
    exact Nat.mul_le_mul_right _ hE
  refine (Scales.card_bondsMeeting_le hk.le _).trans ?_
  rw [deviationBondCount, ← hS.fits.L_eq]
  calc 8 * #((C.cells n hk.le).pointsIn (deviationDomain hk c))
      ≤ 8 * (81 * (C.L * C.M * C.R (n + 1)) ^ 4) := Nat.mul_le_mul_left _ hpts
    _ ≤ 16 * (3 * C.L * C.M * C.R (n + 1)) ^ 4 := by ring_nf; omega

/-- **The plaquettes of `Ũ` in the cells of the layers** (Core, the proof of
`lem:deviation-test-action`, "The sequence of the cube": "by `thm:minimiser`(i) the plaquettes of
`Ũ` are at most `B₃ ε'' (a₀/a_j)²` in the layer `j` of `𝒮`"): a plaquette based at a site `x` of
the layer `j` of `Σ_1 ⊃ ⋯ ⊃ Σ_n` has its corners in `Σ_{j-1}` (the separation of the domains),
a domain of `𝒮`, so that it is at most `L² B₃ ε'' (a₀/a_j)²`. -/
theorem hs_plaq_deviationBackground_le (ha : DeviationExplicitConstants K Q a)
    (h𝒮 : IsDeviationSeq K D 𝒮 c) (x : Site C.size) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    hs (((plaq (H.deviationBackground hr hG K 𝒮 (U'.extend V'.background)).toConfig μ ν x :
        GLN) : Mat) - 1) ≤
      (L : ℝ) ^ 2 * (K.B₃ * deviationEps L K.B₃ a) *
        (C.spacing 0 / C.spacing ((D.truncate n).toDomSeq.sc x)) ^ 2 := by
  set D' := D.truncate n
  set j := D'.toDomSeq.sc x
  have hα : 0 ≤ K.B₃ * deviationEps L K.B₃ a :=
    mul_nonneg K.B₃_pos.le (deviationEps_nonneg K.B₃_pos.le ha.pos.le)
  have hxj := (mem_sdiff.1 (D'.mem_sdiff_sc x)).1
  have hjn : j ≤ n := by
    by_contra h
    rw [D.truncate_Ω_of_lt (not_le.1 h)] at hxj
    exact absurd hxj (notMem_empty _)
  rw [D.truncate_Ω_of_le hjn] at hxj
  have hsp := (hS.isStepSetting ha h𝒮).hasSmallPlaquettes_stepBackgroundField hS.L_le_pow_eMc
    K.B₃_pos.le ha.deviationEps_le_a₁v H.𝔱 (i := j - 1) ((Nat.sub_le _ _).trans (hjn.trans hk.le))
  -- the corners of the plaquette lie in `Σ_{j-1}`, a domain of `𝒮`
  have hcorners : plaqCorners x μ ν ⊆ 𝒮.Ω (j - 1) := by
    rw [h𝒮.Ω_eq _ ((Nat.sub_le _ _).trans hjn)]
    rcases Nat.lt_or_ge j 2 with hj | hj
    · rw [show j - 1 = 0 by omega, D.Ω_zero]
      exact subset_univ _
    intro z hz
    by_contra hzΩ
    have hzx : Blocks.dinf z x ≤ 1 := Blocks.dinf_le_iff.2 <| Cubes.near_iff.1 <|
      touch_of_corners hμν (by simpa [plaqCorners] using hz)
        (by simp)
    have := D.sep (j - 1) (by omega) (by have := hk; omega) z (mem_compl.2 hzΩ) x
      (by rwa [show j - 1 + 1 = j by omega])
    omega
  have h₁ := hsp.plaqDev_le hcorners
  rw [coe_plaqDev] at h₁
  refine h₁.trans ?_
  have hL : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast K.L_pos)
  rcases Nat.eq_zero_or_pos j with hj | hj
  · rw [hj, Nat.zero_sub]
    calc _ = 1 * (K.B₃ * deviationEps L K.B₃ a * (C.spacing 0 / C.spacing 0) ^ 2) := by ring
      _ ≤ (L : ℝ) ^ 2 * (K.B₃ * deviationEps L K.B₃ a * (C.spacing 0 / C.spacing 0) ^ 2) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
      _ = _ := by ring
  · obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [hi, Nat.add_sub_cancel, ← C.spacing_zero_div_succ_sq_mul i, hS.fits.L_eq]
    exact le_of_eq (by ring)

end DeviationTestSetting

variable (hr : G.IsLogRadius r) (hG : G.LieInput)

/-- **The configuration `U` is a gauge transform of a move of `Ũ`, with the bounds of
`thm:background-field`(iv)** (Core, the proof of `lem:deviation-test-action`, "The plaquettes
outside `N`"): there are numbers `B₆ ≥ 0` and `δ > 0`, depending on `L` and `G` only, and for the
numbers `K`, `Q` an upper bound `b₀ > 0` on `b_⋆`, such that in the setting of the lemma, if
`‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2` on `𝖻(𝒪)` (`exists_bondsDeviation_le`), then
`U = (e^{ia₀𝓗}Ũ)^u` for a form `𝓗` and a gauge transformation `u`, and at a site `x` of the block
of the point `y` of the layer `j` of `Σ_1 ⊃ ⋯ ⊃ Σ_n`,
`a_j ‖𝓗(x)‖ + a_j² ‖(∇_Ũ 𝓗)(x)‖ ≤ h(y) = B₆ b_⋆ ∑_{c' ∈ 𝖻(𝒪)} e^{-δ d(y, c'_-)}`.

The Core: by `prop:action-fluctuation`, `U` and `e^{ia₀𝓗(𝔟)}Ũ` are minimal configurations of the
same data, `𝓗(𝔟)` the field of `thm:background-field` at the base `Ũ` with the constraint field
`𝔟 = a_n⁻¹ B'` on `𝖻(𝒪)`, `B'(b)` the logarithm of `V_n(b) V^{(n)}(b)⁻¹`, `‖B'‖_∞ ≤ b_⋆`; they lie
in one orbit of the gauge transformations (`thm:minimiser`(ii)).  The bound is
`thm:background-field`(iv) integrated along the segment from `0` to `B'`, one bond of `𝖻(𝒪)` at a
time.  The weighted distance is that of `Σ_1 ⊃ ⋯ ⊃ Σ_n`, not that of `𝒮` (see the module
docstring). -/
theorem exists_deviationBackground_move :
    ∃ B₆ ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (K : MinimiserConstants G r L)
      (Q : LocalisedBackgroundConstants), ∃ b₀ > (0 : ℝ),
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
      {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
      {Vn : GField G (C.cellNum n)} {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
      {V' : Data G C.toScales} {U' : SupportField G (univ : Finset (Site C.size))}
      {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27},
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' → IsDeviationSeq K D 𝒮 c →
      DeviationExplicitConstants K Q a → deviationBStar N L K.B₃ a ≤ b₀ →
      bondsDeviation (C.bondsMeeting n hk.le (deviationDomain hk c)) Vn
          (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        ENNReal.ofReal (deviationBStar N L K.B₃ a / 2) →
      ∃ (𝓗 : Form1 N C.size) (u : Site C.size → GLN),
        (U'.extend V'.background).toConfig = (expMul (C.spacing 0 : ℂ) 𝓗
          (H.deviationBackground hr hG K 𝒮 (U'.extend V'.background)).toConfig).gauge u ∧
        ∀ x μ ν, C.spacing ((D.truncate n).toDomSeq.sc x) * ‖𝓗 μ x‖ +
          C.spacing ((D.truncate n).toDomSeq.sc x) ^ 2 * ‖Dfw (C.spacing 0 : ℂ)
            (H.deviationBackground hr hG K 𝒮 (U'.extend V'.background)).toConfig ν (𝓗 μ) x‖ ≤
          B₆ * deviationBStar N L K.B₃ a *
            ∑ b ∈ C.bondsMeeting n hk.le (deviationDomain hk c), Real.exp (-(δ *
              (D.truncate n).siteDist (bc (D.truncate n).toDomSeq x)
                ((C.cells n hk.le).centre b.2))) := by
  sorry

/-- **The plaquettes outside `N`** (Core, the proof of `lem:deviation-test-action`), for the rates
`Q.δ₂` at most the rate `δ` of `thm:background-field`(iv) (`exists_deviationBackground_move`):
there are numbers `C₄ ≥ 0`, `360 B₆ c₁(½, δ₂)(√N L² B₃ + 80 B₆ c₁(½, δ₂))`, and `b_outer > 0` such
that, in the setting of the lemma with the conditions of `eq:deviation-a-star`, if
`‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2` on `𝖻(𝒪)`, then for every radius `ρ`, with the neighbourhood
`N` of the radius `ρ`, `|A(1 - χ_N, U) - A(1 - χ_N, Ũ)| ≤ C₄ N_𝒪 e^{-½ δ₂ ρ} b_⋆²`.

The proof is the Core's: `U` is a gauge transform of `e^{ia₀𝓗}Ũ`
(`exists_deviationBackground_move`), the actions are gauge invariant, the complement of `N` is the
union of the blocks `Δ(y)` with `d(y, c'_-) ≥ ρ` for all `c' ∈ 𝖻(𝒪)` (`mem_deviationNbhd_iff`), on
which `lem:weighted-action` applies (`norm_weightedAction_expMul_sub_le_blocks`) with
`h(y) ≤ 4 B₆ c₁(½, δ₂) b_⋆` (`sum_exp_neg_siteDist_centre_le`), and `eq:summation`
(`sum_sum_exp_neg_siteDist_le`) sums `h` over these blocks. -/
theorem exists_abs_regionAction_compl_sub_le_of_δ₂_le :
    ∃ δ > (0 : ℝ), ∀ (K : MinimiserConstants G r L) (Q : LocalisedBackgroundConstants),
      Q.δ₂ ≤ δ → ∃ C₄, 0 ≤ C₄ ∧ ∃ bOuter > 0,
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
      {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
      {Vn : GField G (C.cellNum n)} {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
      {V' : Data G C.toScales} {U' : SupportField G (univ : Finset (Site C.size))}
      {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27},
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' → IsDeviationSeq K D 𝒮 c →
      DeviationExplicitConstants K Q a → deviationBStar N L K.B₃ a ≤ bOuter →
      bondsDeviation (C.bondsMeeting n hk.le (deviationDomain hk c)) Vn
          (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        ENNReal.ofReal (deviationBStar N L K.B₃ a / 2) →
      ∀ ρ : ℝ,
        |regionAction 1 (plaquettesBasedIn
            (D.deviationNbhd n hk.le (C.bondsMeeting n hk.le (deviationDomain hk c)) ρ)ᶜ)
            (U'.extend V'.background).toConfig -
          regionAction 1 (plaquettesBasedIn
            (D.deviationNbhd n hk.le (C.bondsMeeting n hk.le (deviationDomain hk c)) ρ)ᶜ)
            (H.deviationBackground hr hG K 𝒮 (U'.extend V'.background)).toConfig| ≤
          C₄ * deviationBondCount L C.M (C.R (n + 1)) * Real.exp (-(Q.δ₂ / 2 * ρ)) *
            deviationBStar N L K.B₃ a ^ 2 := by
  obtain ⟨B₆, hB₆, δ, hδ, hmove⟩ := exists_deviationBackground_move (L := L) hr hG
  refine ⟨δ, hδ, fun K Q hQδ ↦ ?_⟩
  obtain ⟨b₀, hb₀, hmv⟩ := hmove K Q
  set c₁ := summationC1 L (1 / 2) Q.δ₂
  have hc₁ : 0 ≤ c₁ := summationC1_nonneg _ _ _
  have hB₃ := K.B₃_pos
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast K.L_pos
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  refine ⟨360 * B₆ * c₁ * (Real.sqrt N * (L : ℝ) ^ 2 * K.B₃ + 80 * B₆ * c₁), by positivity,
    min b₀ (min (1 / (4096 * B₆ * c₁ + 1)) (1 / (512 * Real.sqrt N * (L : ℝ) ^ 2 * K.B₃))),
    lt_min hb₀ (lt_min (by positivity) (by positivity)),
    fun {C H eMc n ℓ hk a P Q' c Vn D V' U' 𝒮} hS h𝒮 ha hb hcl ρ ↦ ?_⟩
  obtain ⟨𝓗, u, hU, hbd⟩ := hmv hS h𝒮 ha (hb.trans (min_le_left _ _)) hcl
  set D' := D.truncate n
  set B := C.bondsMeeting n hk.le (deviationDomain hk c)
  set bS := deviationBStar N L K.B₃ a
  set ε'' := deviationEps L K.B₃ a
  set Ũ := H.deviationBackground hr hG K 𝒮 (U'.extend V'.background)
  set z : Fin 4 × Site (C.cellNum n) → Site C.size := fun b ↦ (C.cells n hk.le).centre b.2
  set Y := (detB D'.toDomSeq).filter fun y ↦ ∀ b ∈ B, ρ ≤ D'.siteDist y (z b)
  set h : Site C.size → ℝ := fun y ↦ B₆ * bS * ∑ b ∈ B, Real.exp (-(δ * D'.siteDist y (z b)))
  have hL : C.L = L := hS.fits.L_eq
  have hbS : 0 ≤ bS := ha.bStar_nonneg
  have hεb : ε'' ≤ bS := deviationEps_le_deviationBStar K.L_pos K.one_le_B₃ ha.pos.le
  have hε : 0 ≤ ε'' := deviationEps_nonneg hB₃.le ha.pos.le
  have hb₁ : bS ≤ 1 / (4096 * B₆ * c₁ + 1) := hb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hb₂ : bS ≤ 1 / (512 * Real.sqrt N * (L : ℝ) ^ 2 * K.B₃) :=
    hb.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hR : summationR1 C.L (1 / 2) Q.δ₂ ≤ ((27 : ℕ) : ℝ) * (C.L : ℝ) ^ C.eM := by
    have := hS.summationR1_le
    rw [CubeSystem.M] at this
    push_cast at this ⊢
    exact this
  have hz : ∀ b ∈ B, z b ∈ detB D'.toDomSeq := fun b hb ↦ hS.centre_mem_detB_truncate hb
  -- `h(y) ≤ 4 B₆ c₁(½, δ₂) b_⋆`
  have hexp : ∀ y, ∑ b ∈ B, Real.exp (-(δ * D'.siteDist y (z b))) ≤
      ∑ b ∈ B, Real.exp (-(Q.δ₂ * D'.siteDist y (z b))) := fun y ↦
    sum_le_sum fun b _ ↦ Real.exp_le_exp.2 (by nlinarith [D'.siteDist_nonneg y (z b)])
  have hhy : ∀ y ∈ detB D'.toDomSeq, h y ≤ B₆ * bS * (4 * c₁) := fun y hy ↦ by
    have h₁ := D'.sum_exp_neg_siteDist_centre_le Q.δ₂_pos hR hk.le hz hy
    rw [hL] at h₁
    exact mul_le_mul_of_nonneg_left ((hexp y).trans h₁) (by positivity)
  have hh : ∀ y, 0 ≤ h y := fun y ↦ by positivity
  -- the complement of `N` is the union of the blocks of `Y`
  have hXc : (D.deviationNbhd n hk.le B ρ)ᶜ = univ.filter fun x ↦ bc D'.toDomSeq x ∈ Y := by
    ext x
    simp only [mem_compl, mem_filter, mem_univ, true_and, Y, D.mem_deviationNbhd_iff, not_exists,
      not_and, not_lt]
    exact ⟨fun h' ↦ ⟨mem_image_of_mem _ (mem_univ _), h'⟩, fun h' ↦ h'.2⟩
  -- `lem:weighted-action` on the blocks of `Y`
  have hα : 0 ≤ (L : ℝ) ^ 2 * (K.B₃ * ε'') := by positivity
  have hsm : Real.sqrt N * ((L : ℝ) ^ 2 * (K.B₃ * ε'')) ≤ 1 / 512 := by
    rw [le_div_iff₀ (by positivity)] at hb₂
    nlinarith [mul_le_mul_of_nonneg_left hεb (by positivity :
      (0 : ℝ) ≤ Real.sqrt N * (L : ℝ) ^ 2 * K.B₃)]
  have hhs : ∀ y ∈ Y, 2 * h y ≤ 1 / 512 := fun y hy ↦ by
    have h₁ := hhy y (mem_filter.1 hy).1
    rw [le_div_iff₀ (by positivity)] at hb₁
    nlinarith [mul_nonneg hB₆ hc₁, mul_nonneg (mul_nonneg hB₆ hc₁) hbS]
  have key := D'.norm_weightedAction_expMul_sub_le_blocks Ũ.isGField_toConfig (filter_subset _ _)
    hα hsm (fun y _ ↦ hh y) hhs (fun x _ μ ν hμν ↦ hS.hs_plaq_deviationBackground_le ha h𝒮 x hμν)
    (fun x _ μ ν ↦ hbd x μ ν)
  -- the sum of `h` over the blocks of `Y`
  have hsum : ∑ y ∈ Y, h y ≤ B₆ * bS * (#B * c₁ * Real.exp (-(Q.δ₂ / 2 * ρ))) := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_sum fun y _ ↦ hexp y).trans ?_
    have := D'.sum_sum_exp_neg_siteDist_le (Y := Y) (ρ := ρ) Q.δ₂_pos hR (filter_subset _ _) B z
      hz fun y hy ↦ (mem_filter.1 hy).2
    rwa [hL] at this
  have hcard : (#B : ℝ) ≤ deviationBondCount L C.M (C.R (n + 1)) := by
    exact_mod_cast hS.card_bondsMeeting_deviationDomain_le
  have hE := (Real.exp_pos (-(Q.δ₂ / 2 * ρ))).le
  rw [hXc, regionAction_plaquettesBasedIn_eq, regionAction_plaquettesBasedIn_eq, hU,
    weightedAction_gauge, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (key.trans ?_)
  calc 360 * ∑ y ∈ Y, h y * (Real.sqrt N * ((L : ℝ) ^ 2 * (K.B₃ * ε'')) + 20 * h y)
      ≤ 360 * ∑ y ∈ Y, h y * ((Real.sqrt N * (L : ℝ) ^ 2 * K.B₃ + 80 * B₆ * c₁) * bS) := by
        gcongr with y hy
        have h₁ := hhy y (mem_filter.1 hy).1
        have : Real.sqrt N * ((L : ℝ) ^ 2 * (K.B₃ * ε'')) ≤
            Real.sqrt N * (L : ℝ) ^ 2 * K.B₃ * bS := by
          have := mul_le_mul_of_nonneg_left hεb (by positivity :
            (0 : ℝ) ≤ Real.sqrt N * (L : ℝ) ^ 2 * K.B₃)
          linarith
        nlinarith
    _ = 360 * (Real.sqrt N * (L : ℝ) ^ 2 * K.B₃ + 80 * B₆ * c₁) * bS * ∑ y ∈ Y, h y := by
        rw [← sum_mul, mul_comm (∑ y ∈ Y, h y)]
        ring
    _ ≤ 360 * (Real.sqrt N * (L : ℝ) ^ 2 * K.B₃ + 80 * B₆ * c₁) * bS *
          (B₆ * bS * (#B * c₁ * Real.exp (-(Q.δ₂ / 2 * ρ)))) := by gcongr
    _ ≤ 360 * (Real.sqrt N * (L : ℝ) ^ 2 * K.B₃ + 80 * B₆ * c₁) * bS *
          (B₆ * bS * (deviationBondCount L C.M (C.R (n + 1)) * c₁ *
            Real.exp (-(Q.δ₂ / 2 * ρ)))) := by gcongr
    _ = _ := by ring

end HistoryTests

end WilsonLoop

end CoreLean
